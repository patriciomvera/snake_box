import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s33709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 8707691961886615994416) (lf 57349)) (node (lf 31339370061861) (lf 1144021520621748288) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441873584) (lf 9150485882748046737466) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906676933) (lf 6789167508031340363788) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454789) (lf 3424597) (lf 9003083092232709718120) (lf 92918464454789)) (node (lf 11879637135) (lf 1008898685172187176) (lf 11879637135) (lf 11879637135)) (node (lf 15906513093) (lf 116008006680590) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023324234301610) (lf 130852890460196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 83572547674136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150404799263056248856) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 1071972721602969648) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846315699) (lf 134153170223166) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 878294296917508126) (lf 10671579283) (lf 10671579283)) (node (lf 102816351084699) (lf 7822239234749645635624) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 9002749773083725561864) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 8707800041680603316260) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1153055656837546032) (lf 1597587)) (node (lf 101716168335497) (lf 954876383787122766) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111478853765) (lf 9150512907644345892928) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 8781478918390379118604) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731369614) (lf 954865385248292922) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929432590) (lf 14966833214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 97867943788586) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268876933) (lf 102265521307706) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 7822320290746845429784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 114354779979836) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 134156257230956) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613777367054) (lf 1116999920575774750) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 8855337967672552390696) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 792708305234821128) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 828753594928267302) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 8707908139066776682552) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 1144037463741677664) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 8855392028460266979400) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 6272631653468280750094) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1216014781350232070) (lf 3441009) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 132503030800529) (lf 1117002668415320136) (lf 132503030800529) (lf 132503030800529)) (node (lf 14027448465) (lf 122606552842276) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695761) (lf 114361021104176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282175639) (lf 123158389719136) (lf 12282175639) (lf 12282175639)) (node (lf 11511308765289750265880) (lf 7379454321087469649950) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288969) (lf 1062977069569114216) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 7674611236765148987428) (lf 16577781943) (lf 16577781943))) (node (node (lf 2751766533) (lf 864791194952532022) (lf 2751766533) (lf 2751766533)) (node (lf 140200686117023) (lf 9371783759039157452854) (lf 140200686117023) (lf 140200686117023)) (node (lf 106994141370981130044981282) (lf 1153025967338799112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358969537) (lf 7010555475006696325162) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 1062977062656868412) (lf 11208351879)) (node (lf 7315218445) (lf 756691608480841758) (lf 7315218445) (lf 7315218445)) (node (lf 128107132035209) (lf 1004393985495842824) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 738671706776043540) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79724190736521) (lf 3375485) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 7084261376612771282968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 140752454991910) (lf 696403) (lf 696403)) (node (lf 141303419347153) (lf 127555697705016) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094446217) (lf 878307490654584856) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 7600923336363444011038) (lf 106115288604825) (lf 106115288604825)) (node (lf 9150593986187708924056) (lf 90169080578056) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141303956185273) (lf 7674674287159932289060) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 127004935774343) (lf 927848738104918074) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738222010417) (lf 8855392018564662329398) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 129751768203276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 1062942977796046890) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3424537) (lf 936845484885508144) (lf 548883)) (node (lf 57728185999397) (lf 954873083104755784) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 8265096210403906191418) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 8707628891700623392780) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 3359063) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040468623) (lf 837769595913191478) (lf 16040468623) (lf 16040468623)) (node (lf 129756332376260) (lf 1062965520469164052) (lf 129756332376260) (lf 129756332376260)) (node (lf 925805) (lf 96768163708966) (lf 925805) (lf 925805))) (node (node (lf 1243006692703223812) (lf 86871082557470) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930791) (lf 7600896311467144855576) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 116010422599730) (lf 729159) (lf 729159)) (node (lf 8121131093) (lf 129755526299716) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550627467) (lf 864780749256523806) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078618) (lf 9371765736944066543656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 747672308961034248) (lf 6510321749) (lf 6510321749)) (node (lf 1144052310303654074) (lf 1153049058962374692) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 855785088431390776) (lf 2483101701)) (node (lf 128104984289445) (lf 1144027568137027662) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670170696942895236) (lf 9150539929242110165056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 1098955282677465100) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 4362477609) (lf 1144016569598197818) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297806) (lf 15571083368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 107763548586026) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295408773) (lf 105564056191040) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 7822347312344609701912) (lf 1515577) (lf 1515577)) (node (lf 1827015) (lf 129756532932668) (lf 1827015) (lf 1827015)) (node (lf 7986896951) (lf 6272640672762163413028) (lf 7986896951) (lf 7986896951))) (node (node (lf 999903581552459918) (lf 878304193193394216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705591) (lf 8855392010868080934952) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 1153018270757289992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358985919) (lf 855775192826740774) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 882809985133166652) (lf 13221798021)) (node (lf 15772115115) (lf 711652313672171544) (lf 15772115115) (lf 15772115115)) (node (lf 57729796874249) (lf 9371954905720602493000) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 8707628892800135020558) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365063) (lf 3178869) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289668611578869858322) (lf 1117005966950203470) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178595473) (lf 1071979317867429924) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992464) (lf 134152230699056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282224791) (lf 136350381768824) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 6863008537417445982238) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 1099008065611399276) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466164312) (lf 1153014974101405732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15369281669) (lf 927848737836482614) (lf 15369281669) (lf 15369281669)) (node (lf 12819325087) (lf 8265006136212335362102) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 9003056017858387312648) (lf 1876163) (lf 1876163)) (node (lf 141303956250849) (lf 8781442906086034505770) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 1071986461069115452) (lf 7305658333200028598407)) (node (lf 4094042125) (lf 900806796556959774) (lf 4094042125) (lf 4094042125)) (node (lf 8560262138234951729288) (lf 1062965519663857672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 1098959680723976212) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559501) (lf 3506557) (lf 114910844559501) (lf 114910844559501)) (node (lf 12013838485) (lf 6715371531134182948888) (lf 12013838485) (lf 12013838485)) (node (lf 1990867) (lf 1004417077522071594) (lf 1990867) (lf 1990867)) (node (lf 141303419314353) (lf 17181376568) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878684850667668) (lf 954852741401444376) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9150449853405433495704) (lf 7600959365160463040542) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 761883) (lf 114358336749576) (lf 761883) (lf 761883)) (node (lf 9445854497302812360888) (lf 855774093315112996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8486322021408760414342) (lf 1080971125435793466) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702576) (lf 9372026953419035902006) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1153025969620500522) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1098975073886765104) (lf 1204357)) (node (lf 57728185999369) (lf 1008916280780783688) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 9371954898024021098554) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8707655913298387664908) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 3391835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819193999) (lf 954863186225037366) (lf 12819193999) (lf 12819193999)) (node (lf 129756332327052) (lf 14161362986) (lf 129756332327052) (lf 129756332327052)) (node (lf 1957999) (lf 104464745218086) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678253408260) (lf 92369916657704) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 93696104730989123407855654) (lf 9371783742546483036184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778263) (lf 116010825252920) (lf 778263) (lf 778263)) (node (lf 16443662549) (lf 130855843250256) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261708) (lf 900806791725080606) (lf 1261708) (lf 1261708)) (node (lf 4362575931) (lf 8855274917277769089064) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 1153012773199069192) (lf 778319) (lf 778319)) (node (lf 1711434936395595868) (lf 6494019617145101828134) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 1062950674377441336) (lf 2483200005)) (node (lf 101716705222793) (lf 1117009268907638868) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794375) (lf 9150666030031676768320) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 90169483231246) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9731940491) (lf 3211625) (lf 9731940491) (lf 9731940491)) (node (lf 1369155863667154984) (lf 1008911879311720512) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750412361) (lf 16376389748) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 130853293113386) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 109964250185800) (lf 2080579607) (lf 2080579607)) (node (lf 31339772715033) (lf 9371900836136794882072) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 17180549180) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 8560036937906308562980) (lf 16712130803) (lf 16712130803))) (node (node (lf 319523) (lf 900827139132686376) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 9371954888128416448552) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668568) (lf 8707691939896383438856) (lf 140752589668568) (lf 140752589668568)) (node (lf 140204578824383) (lf 8707718977986822127654) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 1071961172301299772) (lf 2617319431)) (node (lf 4094042155) (lf 864774701003046936) (lf 4094042155) (lf 4094042155)) (node (lf 110514274869385) (lf 8855446074954330406990) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 8707718964792682594318) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892722831) (lf 3408249) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319406406267060242) (lf 1144030863249358932) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16175079633) (lf 950356289538883622) (lf 16175079633) (lf 16175079633)) (node (lf 13577312604388730732592) (lf 104465550524466) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 31337759285257) (lf 139647641436227) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 8264961087021922041886) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885013) (lf 140753864646772) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543862660726840) (lf 7674638258362913259556) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10847144904496058220550) (lf 1080963977066709046) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114325175) (lf 7600959378354602573878) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547)) (node (lf 1157564758855909600) (lf 7674674290458467172394) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 79791760605869319544422404) (lf 3539273) (lf 8707800055974254477374) (lf 79791760605869319544422404)) (node (lf 7315365925) (lf 1116979578671136798) (lf 7315365925) (lf 7315365925)) (node (lf 1695947) (lf 950356287794053132) (lf 1695947) (lf 1695947)) (node (lf 16846266603) (lf 96768029491236) (lf 16846266603) (lf 16846266603))) (node (node (lf 936845489248239752) (lf 3408255) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16443187365) (lf 7822176175558769311768) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632900) (lf 950357389721616432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014896) (lf 15570108476) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 9150485867354883948574) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 6125057697579801018376) (lf 1007643) (lf 1007643)) (node (lf 9445854496202495295672) (lf 1062939679261163556) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 22542605918217) (lf 900825489529700416) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 8265006138411358617658) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 8707601870102859120652) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 1153049059365027882) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1153029268558086192) (lf 1335431)) (node (lf 128104447402149) (lf 1144024264971190307) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115941660810297348) (lf 8855337980866691924032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 7231952416195958210572) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 16040386703) (lf 1144014370574942262) (lf 16040386703) (lf 16040386703)) (node (lf 61028197556239) (lf 14966734898) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584177088541573222) (lf 130853024677926) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408787) (lf 100066498052150) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 8855301930079440338968) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 1071979319209607224) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 130857453863016) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636696870927) (lf 954870333990141982) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 9371810772940340330536) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 8560054936911655288840) (lf 1827023) (lf 1827023)) (node (lf 1711431637323710524) (lf 1153014974235623462) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 8707746009480191049784) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 1080987063388209219) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 8855365006862502707272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 114358739402766) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 12953460881) (lf 927851484065415240) (lf 12953460881) (lf 12953460881)) (node (lf 1513271052884099144) (lf 1004396186398179364) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 62129856946225) (lf 101166881374256) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691241495) (lf 116559172468820) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023593) (lf 9372026936926361485336) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 1062972120357503038) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 6494019616045590200356) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368227) (lf 1008913530189774888) (lf 1368227) (lf 1368227)) (node (lf 106115691372703) (lf 7379535399074901999670) (lf 106115691372703) (lf 106115691372703)) (node (lf 876647) (lf 1044909887320457224) (lf 876647) (lf 876647)) (node (lf 9445881518900173848766) (lf 8781695105466144456742) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1044949469739221052) (lf 10134560903)) (node (lf 2885984269) (lf 1008889889079164952) (lf 2885984269) (lf 2885984269)) (node (lf 119310502109321) (lf 9150666047623862812768) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 9932603412) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124955783) (lf 3506553) (lf 113810124955783) (lf 113810124955783)) (node (lf 12550824083) (lf 1117024658647875696) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 1044957720237375526) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074417) (lf 12348522552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84628054252196339615170568) (lf 878294296514854936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16711688377) (lf 7379535385880762466334) (lf 16711688377) (lf 16711688377)) (node (lf 15101272217) (lf 6051171642093026263048) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456441) (lf 9002803831672416895012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11342766215) (lf 864793393975787578) (lf 11342766215) (lf 11342766215)) (node (lf 1581121) (lf 9150485880549023481910) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 101164465455116) (lf 1925283) (lf 1925283)) (node (lf 9482770504547611443392) (lf 1153022671085568042) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 92919001325703) (lf 3490127) (lf 1153051260133146692) (lf 92919001325703)) (node (lf 12819243179) (lf 864783497096069160) (lf 12819243179) (lf 12819243179)) (node (lf 14027415693) (lf 1098994316951322636) (lf 14027415693) (lf 14027415693)) (node (lf 16040943819) (lf 107763145932836) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 134152768077988) (lf 7379517368183718068248) (lf 134152768077988) (lf 134152768077988)) (node (lf 119311307415701) (lf 1004407182319927344) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818463007429755056) (lf 2097212) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302683) (lf 1143997876691820568) (lf 1302683) (lf 1302683)) (node (lf 105015911276715) (lf 6863008542915004121128) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 738665109706276872) (lf 1826971) (lf 1826971)) (node (lf 1007723) (lf 8707718976887310499876) (lf 1007723) (lf 1007723))) (node (node (lf 57727649128487) (lf 1080969474624847936) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231119024) (lf 7600959380553625829434) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 6789149493632830849036) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 801737494722134064) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 1153022671488221232) (lf 90119)) (node (lf 26940786647049) (lf 927851485340483656) (lf 26940786647049) (lf 26940786647049)) (node (lf 1597507) (lf 9371846811632964010042) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 765688906493804556) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001325701) (lf 3473749) (lf 1153055660595642472) (lf 92919001325701)) (node (lf 16040468647) (lf 1080956279210246184) (lf 16040468647) (lf 16040468647)) (node (lf 14027366541) (lf 122605076447246) (lf 14027366541) (lf 14027366541)) (node (lf 1941613) (lf 134151425392676) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 89620399390744) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 9371765728147973521432) (lf 34638441930803) (lf 34638441930803)) (node (lf 9002984002601856041108) (lf 1098994319367241776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 17181425726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 819744752982736926) (lf 10671579275) (lf 10671579275)) (node (lf 138001260109995) (lf 8264961092519480180776) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 1153011673687425032) (lf 1663131) (lf 1663131)) (node (lf 17114816699) (lf 1153035864822644772) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8707691962986127622194) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 1008919579315667022) (lf 128105521160359) (lf 128105521160359)) (node (lf 15369674949) (lf 9371873836529263165504) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 936825693676208140) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176731336846) (lf 1008908580776837178) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644899552838074382) (lf 13154017348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 101166478721066) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108257235077) (lf 102264245608506) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 8265042148516679974936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 127550328823868) (lf 1728711) (lf 1728711)) (node (lf 8121147495) (lf 17181802604) (lf 8121147495) (lf 8121147495))) (node (node (lf 86441664369572064459407374) (lf 1144021518340046878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 9371846801737359360040) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 7010555456314998652936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 8560118003799113007142) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 1153049060304551992) (lf 13221601413)) (node (lf 1400875) (lf 1117024662070427760) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 9371900862525073948744) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 738668408241160206) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87420906365067) (lf 3457393) (lf 87420906365067) (lf 87420906365067)) (node (lf 132504104607889) (lf 1144024266179592264) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858284177) (lf 1004407181514620964) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695729) (lf 127555160834096) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546515) (lf 131952335257712) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 8855193846986918133790) (lf 12953526455) (lf 12953526455)) (node (lf 8120967257) (lf 1071984269629177960) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 8560054952304818077732) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10773348921001831055364) (lf 878307492667850806) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819325111) (lf 7379562420672666271798) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (node (lf 141304358904033) (lf 7674638261661448142890) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 1071984262045827132) (lf 13355835527)) (node (lf 4094042149) (lf 819742003264143390) (lf 4094042149) (lf 4094042149)) (node (lf 8560262142083443769540) (lf 116007604027400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 1153011674492731412) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114908697059469) (lf 3391869) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416606373) (lf 7379409281792660979736) (lf 12416606373) (lf 12416606373)) (node (lf 680003) (lf 1004399485335765034) (lf 680003) (lf 680003)) (node (lf 141303419347121) (lf 129754720993336) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119307280490633) (lf 900809545872900120) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184553) (lf 7822284265248361283614) (lf 136902151184553) (lf 136902151184553)) (node (lf 778333) (lf 93467615510536) (lf 778333) (lf 778333)) (node (lf 141303956054201) (lf 8560118002699601379364) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282290311) (lf 954865381221548067) (lf 12282290311) (lf 12282290311)) (node (lf 11806208975238779568176) (lf 8855446061760190873654) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 17181016076) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 1071950177185005610) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 1044931877553012784) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 954873077803057219) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 8855392020763685584954) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 1153014972490792972) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819194023) (lf 864791193677463606) (lf 12819194023) (lf 12819194023)) (node (lf 114362766885004) (lf 14161313828) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175177963) (lf 97867675353126) (lf 16175177963) (lf 16175177963))) (node (node (lf 1243039678253408274) (lf 89620802043934) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 65425170178103) (lf 7822257240352062128152) (lf 65425170178103) (lf 65425170178103)) (node (lf 974937) (lf 1044932977064828978) (lf 974937) (lf 974937)) (node (lf 7852564565) (lf 17181474884) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094669) (lf 878307491057238046) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998013082) (lf 7084387486198430908456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794717) (lf 8560036922513145774088) (lf 794717) (lf 794717)) (node (lf 8255348845) (lf 8781713118765142343716) (lf 8255348845) (lf 8255348845)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 882806686598266936) (lf 4630585349)) (node (lf 101716168319113) (lf 1008922875703066708) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 9371900858127027437632) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 140746884087820) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 900825488254632000) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 15839420524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 114360618450986) (lf 17114718443) (lf 17114718443))) (node (node (lf 1745045) (lf 105562780491840) (lf 1745045) (lf 1745045)) (node (lf 35737953558569) (lf 8265096191712208519192) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 130856044576828) (lf 2023647) (lf 2023647)) (node (lf 8523800679) (lf 6494001601647080685604) (lf 8523800679) (lf 8523800679))) (node (node (lf 999903581552427150) (lf 864783498371137576) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705567) (lf 9150539916047970631720) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 828737102253850632) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358953199) (lf 936839987327369254) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 936853181466918972) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 756688309945958424) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485877828) (lf 9150666034429723279432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 1153022669206519822) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956871) (lf 3277173) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357227327522) (lf 1008922874427998292) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101206729) (lf 1098994318561935396) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992432) (lf 17181311024) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159239) (lf 136349106503747) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 7084369466302363254814) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901657) (lf 140753327775852) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164280) (lf 6789194542823244169252) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1026913085091496068) (lf 954870335600754742) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17114325179) (lf 8855301946572114755638) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 1153049057083326472) (lf 1876131) (lf 1876131)) (node (lf 141303956250817) (lf 1153018273038991402) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1122313) (lf 3375433) (lf 140753326932028) (lf 1122313)) (node (lf 7315365937) (lf 954849992085504030) (lf 7315365937) (lf 7315365937)) (node (lf 8560262142083443769480) (lf 1071979315988381704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 1153051256911921172) (lf 7315742763) (lf 7315742763))) (node (node (lf 792713258540826760) (lf 3539325) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443138213) (lf 6862945483724127797272) (lf 16443138213) (lf 16443138213)) (node (lf 1728659) (lf 1062965521945559082) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 12751192124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822186296669536392) (lf 954870333587488792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1531963) (lf 7822320294045380313118) (lf 1531963) (lf 1531963)) (node (lf 679963) (lf 127552476479496) (lf 679963) (lf 679963)) (node (lf 9445854497302812229816) (lf 882795691481989156) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 1441187619047669808) (lf 7379562422871689527354) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 738667308729532428) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1153029268155433002) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 140749300006960) (lf 1597573)) (node (lf 97318121824421) (lf 1080973874818842696) (lf 97318121824421) (lf 97318121824421)) (node (lf 55531042054213) (lf 7600959383852160712768) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927719) (lf 9002803818478277361676) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793297612932) (lf 3440987) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583339) (lf 1008906381753581622) (lf 16040583339) (lf 16040583339)) (node (lf 1695823) (lf 14966669354) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 114360350015526) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268876947) (lf 92368640958504) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 7379562404179991855128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 1044951124375568440) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 134154378182736) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10335977612) (lf 900827138461597726) (lf 10335977612) (lf 10335977612)) (node (lf 4362575931) (lf 9371783751342576058408) (lf 4362575931) (lf 4362575931)) (node (lf 1040479) (lf 6494019600652427411464) (lf 1040479) (lf 1040479)) (node (lf 1711434936395595836) (lf 765703200144965670) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 1098979471933276216) (lf 4630683653)) (node (lf 128105521225897) (lf 1144030866671910996) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490512007) (lf 9372026958916594040896) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 96766553096206) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155211) (lf 3309929) (lf 1155211) (lf 1155211)) (node (lf 12953460905) (lf 1080969473349779520) (lf 12953460905) (lf 12953460905)) (node (lf 62127843434569) (lf 2097375) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 134151828045866) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 113260637585486) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 8855446045267516456984) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 17181597756) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 8707610890496253411364) (lf 17114800375) (lf 17114800375))) (node (node (lf 352291) (lf 927833893154439208) (lf 352291) (lf 352291)) (node (lf 106115691405471) (lf 9150666016837537234984) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 1153022668803866632) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445881521099734106334) (lf 8560226090190170095654) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 140750239547452) (lf 2617368583)) (node (lf 3288686605) (lf 900803498022076440) (lf 3288686605) (lf 3288686605)) (node (lf 114912455614601) (lf 8855446078252865290324) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 1153051256509267982) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671480971) (lf 3424633) (lf 10671480971) (lf 10671480971)) (node (lf 12550856883) (lf 1080987065535823968) (lf 12550856883) (lf 12550856883)) (node (lf 15101206673) (lf 1004399485067329574) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107241) (lf 127555295051826) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 139651064135806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297241) (lf 8855256897381701435422) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368537) (lf 140753864745076) (lf 14564368537) (lf 14564368537)) (node (lf 13872496542763149099064) (lf 8560081973902582349860) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811120682653817520134) (lf 1080971125167358006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 7822320307239519846454) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 91268860657676) (lf 1892515) (lf 1892515)) (node (lf 1157564758855909568) (lf 8560118005998136262698) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 84122371432583) (lf 3359055) (lf 8781713133058793504830) (lf 84122371432583)) (node (lf 7315169293) (lf 1144001176435408926) (lf 7315169293) (lf 7315169293)) (node (lf 1925323) (lf 950360685840629772) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 101166076067876) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 16443187349) (lf 9150341748868272947224) (lf 16443187349) (lf 16443187349)) (node (lf 102762089264516544363790356) (lf 950360688256548912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 15838576700) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080595987) (lf 1080953530968047640) (lf 2080595987) (lf 2080595987)) (node (lf 34638576115755) (lf 9371846796239801221150) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 6272631650169745866760) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 1071946878650122276) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 900827140743299136) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744817) (lf 8855301948771138011194) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 9002749775282748817420) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 8781713122063677227050) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1153035865627951152) (lf 1597575)) (node (lf 101716705222823) (lf 1144024267454660680) (lf 101716705222823) (lf 101716705222823)) (node (lf 11953940565910645915652) (lf 9150485886046581620800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 7674674273965792755724) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 3408225) (lf 5033287691) (lf 5033287691)) (node (lf 16040583311) (lf 864793392700719162) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465414) (lf 14966784056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 134151559610406) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268876933) (lf 100065222352950) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 9150449835259330035736) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 140752455139384) (lf 1827033) (lf 1827033)) (node (lf 1117027414004498644) (lf 134155988795496) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10551960965571011592206) (lf 1008913529518686238) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 7600959370658021179432) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 8707628889501600137224) (lf 2089183) (lf 2089183)) (node (lf 2089087) (lf 792724797909237798) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3227955) (lf 1153029269094957112) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 1080987068958376032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 9150512912042392404040) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 129751902421006) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 16174817457) (lf 954873081829687368) (lf 16174817457) (lf 16174817457)) (node (lf 14027448521) (lf 950356289404665892) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 11811651632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893331) (lf 116561319952468) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 6715371534432717832222) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 140752455188542) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 6789167521225479897124) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 1080971124227833896) (lf 1400995) (lf 1400995)) (node (lf 140200686117047) (lf 7822257256844736544822) (lf 140200686117047) (lf 140200686117047)) (node (lf 942183) (lf 1062924286098374664) (lf 942183) (lf 942183)) (node (lf 9408965512754617893054) (lf 1153051258119880742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 1062963868517138492) (lf 11208302727)) (node (lf 7315218469) (lf 1080947483117223960) (lf 7315218469) (lf 7315218469)) (node (lf 128106595131529) (lf 9372026976508780085344) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 127553281785876) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13892706439) (lf 3539321) (lf 13892706439) (lf 13892706439)) (node (lf 16308986035) (lf 1144046256412147824) (lf 16308986035) (lf 16308986035)) (node (lf 132505178546321) (lf 1062965521677123622) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363505) (lf 104465953177656) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330573028832560988168) (lf 878301993096364056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416524441) (lf 7600896314765679738910) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 6124958618387998687240) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 1153018272636338212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15503532199) (lf 878307492936286266) (lf 15503532199) (lf 15503532199)) (node (lf 35738356260921) (lf 9371846809433940754486) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 9395732492) (lf 1990851) (lf 1990851)) (node (lf 1157561459784024256) (lf 855777391849996330) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 110511187370119) (lf 3244369) (lf 8781695128555888640080) (lf 110511187370119)) (node (lf 11879669903) (lf 900812294115098664) (lf 11879669903) (lf 11879669903)) (node (lf 15906463941) (lf 140751649472524) (lf 15906463941) (lf 15906463941)) (node (lf 16040943787) (lf 114360215797796) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 13087408163) (lf 12013707411) (lf 12013707411)) (node (lf 134152768077972) (lf 7822239225953552613400) (lf 134152768077972) (lf 134152768077972)) (node (lf 134704470204565) (lf 950373882396278832) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 114361960628286) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269907) (lf 1143997876692082712) (lf 1269907) (lf 1269907)) (node (lf 138001528610995) (lf 7084369471799921393704) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 8560027915313891016712) (lf 1728715) (lf 1728715)) (node (lf 1007675) (lf 1153025969217847332) (lf 1007675) (lf 1007675))) (node (node (lf 31338833174537) (lf 1080971125838446656) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 7822320309438543102010) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 8707610877302113878028) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 1153019372953288752) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548871) (lf 3375385) (lf 855780690384879664) (lf 548871)) (node (lf 57727649128485) (lf 927851487487967304) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 7822347331036307374138) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 7674611223571009454092) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 3490133) (lf 1153055660864077932) (lf 92919001391241)) (node (lf 12819243151) (lf 1116985076229275688) (lf 12819243151) (lf 12819243151)) (node (lf 15906513037) (lf 14966489108) (lf 15906513037) (lf 15906513037)) (node (lf 7584194667) (lf 17181212708) (lf 7584194667) (lf 7584194667))) (node (node (lf 46730922074131) (lf 83572547936280) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772796967) (lf 7084387477402337886232) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 140751649767472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 114362363281476) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 878301993499017246) (lf 12550660251) (lf 12550660251)) (node (lf 855786745484361882) (lf 8855256902879259574312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056347) (lf 6272640657369000624136) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 8707908128071660404772) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1098976173398392882) (lf 1089541)) (node (lf 101716705222821) (lf 1080977173353726030) (lf 101716705222821) (lf 101716705222821)) (node (lf 14295801989) (lf 8265096213702441074752) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 1044912086343712780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 3539297) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176328683662) (lf 1080966174814896186) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297862) (lf 14966882372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 11408998442) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295441557) (lf 107214867136570) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 9150485864056349065240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023635) (lf 127557509644348) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 17181818990) (lf 8121147447) (lf 8121147447))) (node (node (lf 999886538786652302) (lf 819747502097350696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956063) (lf 9150512894450206359592) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 8560081958509419560968) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884494345342271550) (lf 8707691956389057855526) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 1153051259327840312) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 1144046259834699888) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535120437257) (lf 8855446071655795523656) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 8707601871202370748430) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956875) (lf 3482023) (lf 9731956875) (lf 9731956875)) (node (lf 1080969475564830864) (lf 954876380364570702) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132506252353743) (lf 1044957720103157796) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 129754184122416) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 131951059927107) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 9150341752166807830558) (lf 12416639145) (lf 12416639145)) (node (lf 6510288921) (lf 140753059438696) (lf 6510288921) (lf 6510288921)) (node (lf 2039929) (lf 8707628904894762926116) (lf 2039929) (lf 2039929))) (node (node (lf 11342749829) (lf 900819991971561526) (lf 11342749829) (lf 11342749829)) (node (lf 105015911309471) (lf 7600923349557583544374) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 8707908112678497615880) (lf 1925349) (lf 1925349)) (node (lf 141304358904001) (lf 8560081977201117233194) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1099005860212703292) (lf 11208417415)) (node (lf 3288637453) (lf 837756401773658142) (lf 3288637453) (lf 3288637453)) (node (lf 7969930299079227113608) (lf 122604673794056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 792714902304587796) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97316510998665) (lf 3416479) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416606357) (lf 8855148807692109463576) (lf 12416606357) (lf 12416606357)) (node (lf 1745107) (lf 122606955495466) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 130854232637496) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 828746454143238280) (lf 900827138058944536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 8855301933377975222302) (lf 136902151184537) (lf 136902151184537)) (node (lf 761931) (lf 96766150443016) (lf 761931) (lf 761931)) (node (lf 136904835801273) (lf 8707691955289546227748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15503646887) (lf 954870335869190202) (lf 15503646887) (lf 15503646887)) (node (lf 11806208975238779568176) (lf 9371954895824997842998) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 6272631652368769122316) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 140748897353770) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 1062946276330930224) (lf 1106053)) (node (lf 57728186064937) (lf 954873085252239432) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630403) (lf 9371900854828492554298) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 6789194529629104635916) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11476983951) (lf 900819990696493110) (lf 11476983951) (lf 11476983951)) (node (lf 129756332376204) (lf 14966620196) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177957) (lf 101166210285606) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981044251920580612) (lf 86871082819614) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307680295) (lf 8264979098121896673304) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 1062965522482430002) (lf 729111) (lf 729111)) (node (lf 13724918087124272316500) (lf 127557308317776) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10335977612) (lf 900806791724818462) (lf 10335977612) (lf 10335977612)) (node (lf 1126002723126591642) (lf 7379535391378320605224) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761941) (lf 8707610875103090622472) (lf 761941) (lf 761941)) (node (lf 8255348797) (lf 1153051257985663012) (lf 8255348797) (lf 8255348797)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 936849882932019256) (lf 1409392645)) (node (lf 128105521160357) (lf 1008922877850550356) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912860231) (lf 8855446067257749012544) (lf 6912860231) (lf 6912860231)) (node (lf 62129453998121) (lf 8707908114877520871436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 7583834161) (lf 927847086018904128) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092016033906830) (lf 15839518828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 127554758180906) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408773) (lf 107215269789760) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 8855392002071987912728) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 134154579509308) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 6789149506826970382372) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140077751713934) (lf 878307491728326696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 9371900844932887904296) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214564909264) (lf 7231952413996934955016) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358953151) (lf 1044926379994873894) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1044939574134423612) (lf 1105927)) (node (lf 1053944578863022218) (lf 819738704729260056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135164195684672269221896) (lf 9372026963314640552008) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 1062927584633257998) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920813158002606098) (lf 1080980468466057300) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16174948553) (lf 140751649669156) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 101167015591986) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6715326495144419672198) (lf 136352529252472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184567) (lf 7379517371482252951582) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 140753327874156) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466033208) (lf 792723698397610020) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10846928731713944436742) (lf 1008906383028650038) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200551866527) (lf 9150449851752004452406) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 1153051256106614792) (lf 1925351) (lf 1925351)) (node (lf 141303956119745) (lf 828755793951522858) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 140753461166140) (lf 40134926082057)) (node (lf 7315267597) (lf 1008893187614048286) (lf 7315267597) (lf 7315267597)) (node (lf 8560262142083443753096) (lf 140752454746120) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 91270471270436) (lf 7449960491) (lf 7449960491))) (node (node (lf 936828446616682632) (lf 3359103) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443138197) (lf 7084306412609045069848) (lf 16443138197) (lf 16443138197)) (node (lf 1744981) (lf 1071979318270083114) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 13153894460) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 972878684850667656) (lf 1008889885857439768) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638710399027) (lf 8265042151815214858270) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007691) (lf 129751499767816) (lf 1007691) (lf 1007691)) (node (lf 9187586568371679461560) (lf 936838887815741476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26940786663461) (lf 1144016570873266234) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187618913452080) (lf 7600923351756606799930) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8707800044979138199594) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 8707718983484380266544) (lf 1138823)) (node (lf 101716168335525) (lf 1117002669690388552) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734143692805) (lf 7822320312737077985344) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798631) (lf 1153018271025725452) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379454317793767399558) (lf 3490139) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040419471) (lf 1080963975791640630) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 14161412144) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 127554489745446) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876947) (lf 107213659177000) (lf 10268876947) (lf 10268876947)) (node (lf 93696104703966975552176150) (lf 7822284261949826400280) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974871) (lf 1062965522885083192) (lf 974871) (lf 974871)) (node (lf 16712114405) (lf 17181573200) (lf 16712114405) (lf 16712114405))) (node (node (lf 1212556) (lf 927831144039825438) (lf 1212556) (lf 1212556)) (node (lf 499771) (lf 7822284270745919422504) (lf 499771) (lf 499771)) (node (lf 778271) (lf 6789167505832317108232) (lf 778271) (lf 778271)) (node (lf 1711434936395464764) (lf 8560054953404329705510) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 140749836877880) (lf 4630814725)) (node (lf 128104984289417) (lf 1080987063388209187) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 7822347338732888768584) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 101164599672846) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940485) (lf 3342697) (lf 9731940485) (lf 9731940485)) (node (lf 11879653521) (lf 1116998270368809024) (lf 11879653521) (lf 11879653521)) (node (lf 62128917192783) (lf 1004393987374891044) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 17181261866) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080563219) (lf 113259361976387) (lf 2080563219) (lf 2080563219)) (node (lf 66524279136281) (lf 9371954879332323426328) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 17181696060) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130791) (lf 8781397866791225835556) (lf 16712130791) (lf 16712130791))) (node (node (lf 417827) (lf 927848736896958504) (lf 417827) (lf 417827)) (node (lf 140200686117051) (lf 9372062974519473537064) (lf 140200686117051) (lf 140200686117051)) (node (lf 1153045214564909264) (lf 855758700152324104) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445881521099733975230) (lf 8707800042780114944038) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 1044942872669356092) (lf 4764852231)) (node (lf 7315267627) (lf 927825095786348568) (lf 7315267627) (lf 7315267627)) (node (lf 128107132035269) (lf 9150593983432754987092) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 93468420816916) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124955787) (lf 3449251) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388627) (lf 1117015862554853472) (lf 12282388627) (lf 12282388627)) (node (lf 16174948497) (lf 116009617293350) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363565) (lf 129754318340146) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573011789929414664) (lf 878288798956634136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526441) (lf 9371765731446508404766) (lf 12953526441) (lf 12953526441)) (node (lf 15101272265) (lf 6051162634893771505672) (lf 15101272265) (lf 15101272265)) (node (lf 141303956300009) (lf 8707655926492527198244) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10847144912192639614982) (lf 1116999922186387510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325151) (lf 8265042165009354391606) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 93467883945996) (lf 1990891) (lf 1990891)) (node (lf 1157564758855778496) (lf 8707691958588081111082) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 92918464454791) (lf 3440975) (lf 1153051259730493502) (lf 92918464454791)) (node (lf 7315365901) (lf 819747500822282280) (lf 7315365901) (lf 7315365901)) (node (lf 1663115) (lf 116007872462860) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 11006345252) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 16443023509) (lf 6863008534118911098904) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 116010288382000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107209818288) (lf 15972810812) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2080595979) (lf 1080971123154092056) (lf 2080595979) (lf 2080595979)) (node (lf 94905178124558541550665754) (lf 8855446048566051340318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827019) (lf 6493992579054663139336) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 1098968476816998436) (lf 1040507) (lf 1040507))) (node (node (lf 31339370061863) (lf 927848738507571264) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197695665) (lf 9150449853951027707962) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 1153011673955860492) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 1153051258388316202) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 1153051258790969392) (lf 1335435)) (node (lf 97318121824393) (lf 1144024264971190339) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295834821) (lf 9371846814931498893376) (lf 14295834821) (lf 14295834821)) (node (lf 15638257831) (lf 8560117989505461846028) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176731369638) (lf 900822189719748666) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100948774286038799349235726) (lf 1728572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 17181229094) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253525) (lf 107214598701110) (lf 1253525) (lf 1253525)) (node (lf 7010591510958326464662) (lf 9371810764144247308312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 104459175182396) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 17181769832) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 1080953531370700830) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 7822320299542938452008) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 8781415865796572561416) (lf 1826975) (lf 1826975)) (node (lf 69826975227967) (lf 8560081975002093977638) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 8707800052675719594040) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 1117015865977405536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 9371873840927309676616) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 130851414065166) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43432789794827) (lf 3375473) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686353) (lf 1008916277358231624) (lf 16174686353) (lf 16174686353)) (node (lf 15101206735) (lf 1004399484933111844) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913457) (lf 104465416306736) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671562903) (lf 123156242235488) (lf 10671562903) (lf 10671562903)) (node (lf 66524279021593) (lf 6862945487022662680606) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 1062965524495695952) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 765702100633337892) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 837769597188259894) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 8264979114614571089974) (lf 12953575583) (lf 12953575583)) (node (lf 876611) (lf 140746615652360) (lf 876611) (lf 876611)) (node (lf 141304358969585) (lf 6789194546121779052586) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 1071971067906097212) (lf 13355786375)) (node (lf 4093992973) (lf 1116976280136253464) (lf 4093992973) (lf 4093992973)) (node (lf 128107668971721) (lf 14966390792) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063144) (lf 129752305074196) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892837519) (lf 3187075) (lf 13892837519) (lf 13892837519)) (node (lf 16308920467) (lf 1144050654458658936) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353681) (lf 1071979318001647654) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347177) (lf 107764488110136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832560971784) (lf 837759151089598488) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16711622825) (lf 9371783745845017919518) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 6272532570977943535624) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283609) (lf 828752495416639524) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 100616656707719) (lf 900822190994817082) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356260913) (lf 8265069186607118663734) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 104463000387596) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 936842186350624810) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261111943) (lf 3375445) (lf 1153051260938453072) (lf 110512261111943)) (node (lf 16040468651) (lf 927833891879370792) (lf 16040468651) (lf 16040468651)) (node (lf 13624713357) (lf 14966439950) (lf 13624713357) (lf 13624713357)) (node (lf 16846250155) (lf 127554355527716) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 10939924547) (lf 12013723795) (lf 12013723795)) (node (lf 134152365310100) (lf 8264961083723387158552) (lf 134152365310100) (lf 134152365310100)) (node (lf 1098997070630109380) (lf 1044957720908464176) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332147) (lf 129755123646526) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269899) (lf 1144021517937393688) (lf 1269899) (lf 1269899)) (node (lf 105015911211163) (lf 7379517376979811090472) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 8707601867903835865096) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 1153029267752779812) (lf 8523833403) (lf 8523833403))) (node (node (lf 57728185999399) (lf 1116998271643877440) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441922736) (lf 8265042167208377647162) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241445) (lf 1153012773467504652) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 828759092486406192) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548875) (lf 3408153) (lf 882802288551755824) (lf 548875)) (node (lf 31338833158153) (lf 954873077803057187) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 9371873833230728282170) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 8560054939110678544396) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3539285) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040583345) (lf 1144006673993547816) (lf 16040583345) (lf 16040583345)) (node (lf 15906414733) (lf 116008409333780) (lf 15906414733) (lf 15906414733)) (node (lf 893035) (lf 93469628776486) (lf 893035) (lf 893035))) (node (node (lf 46730922074117) (lf 107212585435160) (lf 46730922074117) (lf 46730922074117)) (node (lf 65424767508531) (lf 7379535382582227583000) (lf 65424767508531) (lf 65424767508531)) (node (lf 778329) (lf 140752455073840) (lf 778329) (lf 778329)) (node (lf 7852679253) (lf 127556503011396) (lf 7852679253) (lf 7852679253))) (node (node (lf 12550627475) (lf 878304192522305566) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 9150404808059149271080) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021966727823514) (lf 6494001586253917896712) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16846250171) (lf 8781695104366632828964) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 8707908135768241799218) (lf 1409359877)) (node (lf 97318121808009) (lf 1117005970372755534) (lf 97318121808009) (lf 97318121808009)) (node (lf 15369543813) (lf 8855392024062220468288) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1062926485121630220) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 1116994971833925690) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 14966980688) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 104465013653546) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220741) (lf 105562780467235) (lf 1220741) (lf 1220741)) (node (lf 9076653868811560468630) (lf 9371846792941266337816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 127558314950716) (lf 1728663) (lf 1728663)) (node (lf 8523800691) (lf 17181868148) (lf 8523800691) (lf 8523800691))) (node (node (lf 999903581552459926) (lf 878301994170105896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576148511) (lf 8265096200508301541416) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348688) (lf 8707655911099364409352) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 1153022670817132582) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 1153052358839484472) (lf 13221666949)) (node (lf 12550758539) (lf 1144050657881211000) (lf 12550758539) (lf 12550758539)) (node (lf 57729259970569) (lf 9150593976835685220424) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 765690006005432334) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113809185431691) (lf 3506545) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 1080977169931173966) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 1062965521542905892) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 130853695766576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546503) (lf 131954482741360) (lf 10671546503) (lf 10671546503)) (node (lf 12416639129) (lf 9371702681051725103134) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 1071986467847127148) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 8781415881189735350308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15369314469) (lf 900827140072210486) (lf 15369314469) (lf 15369314469)) (node (lf 140200551866551) (lf 7822284278442500816950) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 8781695088973470040072) (lf 1990885) (lf 1990885)) (node (lf 141304358772929) (lf 8707655929791062081578) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 140753058463804) (lf 13356032135)) (node (lf 7315267621) (lf 864777999537930270) (lf 7315267621) (lf 7315267621)) (node (lf 8560226109437932765320) (lf 1044957718224109576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 882786895388966932) (lf 1925227) (lf 1925227))) (node (node (lf 114908697043081) (lf 3441021) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443187379) (lf 9371657641756916432920) (lf 16443187379) (lf 16443187379)) (node (lf 1728707) (lf 1004407181917274154) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 134152767569976) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972861642219094152) (lf 927848735823216664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136901614182553) (lf 9371810767442782191646) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007709) (lf 9127297032) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812360920) (lf 1153022670682914852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15503515783) (lf 1008913531397734458) (lf 15503515783) (lf 15503515783)) (node (lf 1441187619047702584) (lf 9150666024534118629430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 6493992581253686394892) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 8707718980185845383210) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1071953475719888944) (lf 1138821)) (node (lf 57727649128457) (lf 1008916278633300040) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 8855446063959214129210) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 792710504258076684) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 3359067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040419495) (lf 927841588460765238) (lf 16040419495) (lf 16040419495)) (node (lf 129755929673868) (lf 14966636582) (lf 129755929673868) (lf 129755929673868)) (node (lf 131957302051044) (lf 11140562982) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1243039678052057092) (lf 107212988088350) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93694038668630720082395158) (lf 8855274908481676066840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679959) (lf 101160640282680) (lf 679959) (lf 679959)) (node (lf 16712114419) (lf 129756331606096) (lf 16712114419) (lf 16712114419))) (node (node (lf 1261716) (lf 900809546275553310) (lf 1261716) (lf 1261716)) (node (lf 9224227823600260169882) (lf 7822257249148155150376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 8781397851398063046664) (lf 794719) (lf 794719)) (node (lf 7852630077) (lf 1153052357497307172) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 1044936275599523896) (lf 2483134469)) (node (lf 128104447385737) (lf 1080980471888609364) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 9371954901322555981888) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 1153051256375050252) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 954868683783176256) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 15973736558) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 129753781469226) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 109960827043907) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 9150539907251877609496) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 134155384815676) (lf 2023623) (lf 2023623)) (node (lf 7986798647) (lf 747687702123823140) (lf 7986798647) (lf 7986798647))) (node (node (lf 303139) (lf 900812295390167080) (lf 303139) (lf 303139)) (node (lf 106115691405495) (lf 8855446054063609479208) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709958062288) (lf 8560117987306438590472) (lf 123709958062288) (lf 123709958062288)) (node (lf 140204578889919) (lf 140748628918310) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1062953972912341052) (lf 1006706695)) (node (lf 3288686629) (lf 837753103238774808) (lf 3288686629) (lf 3288686629)) (node (lf 99135754527527676485877768) (lf 9372062992111659581512) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899561) (lf 140747018305550) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671497359) (lf 3375481) (lf 10671497359) (lf 10671497359)) (node (lf 11289920815357025861650) (lf 1117009265485086804) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14027399313) (lf 140752454975524) (lf 14027399313) (lf 14027399313)) (node (lf 13577312605488242360368) (lf 11945869362) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253401) (lf 139648916652158) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 7600878300367170224158) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368585) (lf 140753462091886) (lf 14564368585) (lf 14564368585)) (node (lf 113643491687329514818043960) (lf 7010555471708161441828) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10847144912192706764834) (lf 1008913531129298998) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12819292319) (lf 9371810780636921724982) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 6789041407241773760524) (lf 1990887) (lf 1990887)) (node (lf 141303419248833) (lf 7231952432688632627242) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9740205152082650513412) (lf 3457353) (lf 140753863868476) (lf 9740205152082650513412)) (node (lf 4093943821) (lf 1080950781652107294) (lf 4093943821) (lf 4093943821)) (node (lf 1663051) (lf 14966423564) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 93469494558756) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248256140) (lf 3383707) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416491669) (lf 7379454317788934766616) (lf 12416491669) (lf 12416491669)) (node (lf 64327135043605) (lf 140752455024682) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 13959299132) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972878684850651272) (lf 1008889885857701912) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34638710399019) (lf 8855337962174994251806) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 17180983304) (lf 614427) (lf 614427)) (node (lf 9445854497302006923448) (lf 1044925280483246116) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 31338833174565) (lf 1144021520219095098) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 7822284280641524072506) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693637) (lf 8560027917512914272268) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 8707908131370195288106) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1153025970023153712) (lf 1204359)) (node (lf 92919941079177) (lf 1117002671837872200) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940559313576148996) (lf 8265042170506912530496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 828739301277106188) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040583335) (lf 1116992772810670134) (lf 16040583335) (lf 16040583335)) (node (lf 43435743043599) (lf 14966718512) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291535) (lf 129753513033766) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220755) (lf 100065222246435) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407757334) (lf 8265006119719660945432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 1071972722139840568) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114389) (lf 129757942218856) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 927848736225869854) (lf 1302559) (lf 1302559)) (node (lf 532541) (lf 9150449844055423057960) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 765686707470549000) (lf 1843423) (lf 1843423)) (node (lf 1711434935858593852) (lf 8707628905994274553894) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 8707718987882426777656) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 1080987066810892384) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503777927) (lf 8265069196502723313736) (lf 15503777927) (lf 15503777927)) (node (lf 108807751456828358694338600) (lf 9529950222) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187981) (lf 3162479) (lf 1187981) (lf 1187981)) (node (lf 16174686377) (lf 1144019868133081152) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192777) (lf 950352990869733412) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 97868346441776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080563207) (lf 113262785069134) (lf 2080563207) (lf 2080563207)) (node (lf 35737953443865) (lf 9150666008041444212760) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 1044939574134595646) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 1153012775078117412) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351843) (lf 954870334661230632) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 7084387493895012302902) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 882780298319200264) (lf 843877) (lf 843877)) (node (lf 9445881521099197104318) (lf 8707908129171172032550) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 140750642249788) (lf 9597689991)) (node (lf 4093992997) (lf 954846693550620696) (lf 4093992997) (lf 4093992997)) (node (lf 114912455598217) (lf 9371954912317672259668) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 96766955749396) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671480967) (lf 3473785) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 1144037460319125600) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 122606687060006) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 17181327410) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028832560988180) (lf 756694357796782104) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526425) (lf 7084387480700872769566) (lf 12953526425) (lf 12953526425)) (node (lf 16711950553) (lf 6789032397843495747592) (lf 16711950553) (lf 16711950553)) (node (lf 141303956299961) (lf 8781442902787499622436) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12282306727) (lf 1144021519950659638) (lf 12282306727) (lf 12282306727)) (node (lf 9371810785588751548574) (lf 8855337975369133785142) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925315) (lf 96766418878476) (lf 1925315) (lf 1925315)) (node (lf 1157564758318907584) (lf 8781478934883053535274) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 110510650499207) (lf 3457359) (lf 1153052359242137662) (lf 110510650499207)) (node (lf 11879669927) (lf 837761899331797032) (lf 11879669927) (lf 11879669927)) (node (lf 13893197963) (lf 1062965519932293132) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 104464611000356) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 101167016476820) (lf 7084369463003828371480) (lf 101167016476820) (lf 101167016476820)) (node (lf 102762974708232082422267924) (lf 122607358148656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464106941382832) (lf 16375513148) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3959676955) (lf 1116999920173121560) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 9150666011339979096094) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056415) (lf 6789140484234552836104) (lf 2056415) (lf 2056415)) (node (lf 1007731) (lf 140748494700580) (lf 1007731) (lf 1007731))) (node (node (lf 26940786663433) (lf 1008913531800387648) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624272048) (lf 9371810782835944980538) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906709733) (lf 6272640659568023879692) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 1153055656434892842) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3260709) (lf 1153052358302613552) (lf 1597579)) (node (lf 128104984289447) (lf 1144024269602144328) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369576645) (lf 7822347334334842257472) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 1071953479747289230) (lf 927843787484020794) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929465358) (lf 1826876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 96768432144426) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295441557) (lf 102264245534755) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 7600959361861928157208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 122608297689148) (lf 2023641) (lf 2023641)) (node (lf 8121147507) (lf 130857722298476) (lf 8121147507) (lf 8121147507))) (node (node (lf 10551960982613777399822) (lf 1080971123556745246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956091) (lf 8265042157312772997160) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1153014972222357512) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 1153018272770555942) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 1153035866164822072) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 1144037461594194016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 8265096218100487585864) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 17181032462) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789794823) (lf 3408241) (lf 43432789794823) (lf 43432789794823)) (node (lf 106114751733905) (lf 1080973871396290632) (lf 106114751733905) (lf 106114751733905)) (node (lf 16174948559) (lf 116009483075620) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 107763951239216) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893319) (lf 123154966773827) (lf 10268893319) (lf 10268893319)) (node (lf 11511308769138242404392) (lf 7084306415907579953182) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973385241) (lf 1071972723750453328) (lf 5973385241) (lf 5973385241)) (node (lf 17114783927) (lf 7010528450110397169700) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 878304194132918326) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 8855274924974350483510) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 8707718961494147710984) (lf 942147) (lf 942147)) (node (lf 141304358969569) (lf 792726996932493354) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 140751447654460) (lf 10134610055)) (node (lf 7315365931) (lf 1143997877900525592) (lf 7315365931) (lf 7315365931)) (node (lf 119311039013001) (lf 1004392885984198664) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 17181081620) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213631667) (lf 6715326495137909162008) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855446076609906933904) (lf 1098994318696153126) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856689) (lf 114361557975096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094462601) (lf 878304192119652376) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 7379562407478526738462) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 8559928836122088685576) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283577) (lf 7010591500505180471332) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 127005875314855) (lf 900827140340645946) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356228145) (lf 8265096208204882935862) (lf 35738356228145) (lf 35738356228145)) (node (lf 1597603) (lf 127552744914956) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 1044928579018129450) (lf 3195139) (lf 3195139)))) (node (node (node (lf 84122371432581) (lf 3391829) (lf 1153051262549065832) (lf 84122371432581)) (node (lf 12819243175) (lf 954855489643642920) (lf 12819243175) (lf 12819243175)) (node (lf 15906463885) (lf 1004396184921784334) (lf 15906463885) (lf 15906463885)) (node (lf 15772246187) (lf 129753378816036) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 107212987195422) (lf 12013756563) (lf 12013756563)) (node (lf 134152767963284) (lf 8855256894083166552088) (lf 134152767963284) (lf 134152767963284)) (node (lf 972894631594852500) (lf 1062965522348212272) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662515) (lf 130854635290686) (lf 16443662515) (lf 16443662515))) (node (node (lf 1532059) (lf 756694358199435294) (lf 1532059) (lf 1532059)) (node (lf 138001528610987) (lf 7600878305864728363048) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 8781388844198808289288) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 8560226089090658467876) (lf 17114816755) (lf 17114816755))) (node (node (lf 57727112241161) (lf 1116999922857476160) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231119024) (lf 8855337977568157040698) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 6494019602851450667020) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 8560118009296671146032) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p33709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45628f3c3af07ed45f60bc917c8b43150425b85a0a3cb13a42c3515987860e241c582df22b1197e30e865ea3c7028c01151e182920f3c84451df81a6008a8eec513089d476e08e8168a3b31cdc3b551d78eea456a8e9c59d23a547163ba91c5210d4756295853323a70ecc848519190aa216c47788a3101e22848c8819ca3a3454c09888a5033a206642f8818a39f0b4c39b83c30641473626985ae9087235442151cb913a472646a8808a38f1cd439885e0a38b0e1c8ad51c38232008a88ed11d033945d68ba83e6a38323944718796a37f215442d88ef1146203c450819d0ad216928a7c3a3229e459a88cd11911d946f62ce83c9212146ee2ce91138792444a8dcc59b0782069c2c287b4a36f166c1e09088a2ff45fc40751b58f021dfc2f051b389d21dfc38151b18bee197a40bc81722ea0fa28d7c3d1064146b62cd8783079a1eea8d5c4e50a0113f620e84fca35302dc26084710915469e09c9140a34b162c2c78855113223841f485a70d8a1e5a8d1c5f70d1d3af676d83e11d7946860a49088a33f040c0ab519d89ca13f28cdc8a31141466629f8156a13342640ab5197826245028cac59b07aa464e35387b8812f10cc29a4095812a003404b51298c8e44a28c8c50d0b49463e35586ad0bc1463638787150bc1462e35387b2a3130b4c1c251878ef60e4c3ca518585a60e228c1c69d0d4217828c0c55f02d144ce2c99132a2ff23bc44c517d8b3a0ee40a481a6a267169444c88ef101e23b489951498abe449a5bbc593229106960a38b768307060c06181a4a26b14fc2709134a2f7422c8bcc3e722ef22848bac8a310b545ce2ad86530edd44de89b887ea27f165c2ab913ea2e31dd4845915b22df22648b6c8ef11d945ae39b814922d30b4c1a48320a2cf164c39683a30f414596081818ea2c722648455161823a063a8afc3fd0ebe0fda8aec11f031d456e2c9872d075a1e828acc2490bc1455e1e28149212145560f28326a2a715142d251518f42453e476914d91de21541f3514b874a16548a4c58b222a44e4471850b11ca226c2d251478e5a0e8c89c41138236044c01145b18b2e16c28a2c8790f29450e47288e2a28316541ce8177033944fe3e685b0a27b221445188e90f29220646a8880a277138429c84f52152422a89cc5930eea44543d088e3226f2394478513589ea055c403c87f11ca201a899c19d0a2a1e82898c3cb0f6944be3c187330b361f041da87b4a25b04f40b4512b8f2a169443cc87911c544a6399859b0c7a17843c0869d0f65449e0a08168a24b0b4c19051239146205a890c74d223f228445188d8a23b0f9c88dc80f223323bc42a511782821cfc19051158eea1e52889c13d2121433e2cb90cea223153c27f510f883a13fa410c33b0a96056a311c06f104223743f946218c46188429a510d8f06442e39f87b480cf06e43118066a2132364405c8a31015441e2fb865c838706ec88341af835e070a883c0a1049944160558586a2071b7c2fb861d043e19720e7c1af108e212c46e88b91042207c0e781cd0b6e00040e151018e6e43fe2ad86590ed921a644b88689037209440d50fd88fe161a87dc43108d543e623e8586a1ef184431b50df8142437a87ac4330045106620284ef08311dc62a7853480cf019c0f447698ed2147c3b850f38cde1a3a0c4c189030e008a878c8ef119d1f763ee800aa1df061c1c450ed83620c1416547df8fbe002a419c6030d1d17ce41982b0883710142f984ef083511ee23d8586a1d71ffc41bc8dd106d20360ad87f18fe22032465c5810919018e0318534915b019c29a486190ce22e4465482d905a2374430482591ba20823f1c7e310491fb62e087ed115919ce33886730b0d20ce41088dd106520be46f882e907b03d416447e78fce20f2874c17f0711439e41b88dd108d439620280330835438e2ea868ea1c3102c02486090851437e33a824c900706c40e747eb8fd6200a86ec8dd1059436e33a868e9073208c46f8838a1b3148419250d7a15a064a86ac54f0a0121964668864a1a706dc0248609039502b633f80ad049943460208192a19f15342d750cd8366014c0e850cb91de203a864c5830915431e19c832f06762ba2862c333067a2bda861c0510c220742860c127032942fe5d98709175142f61aa8400815302a42c350bb91a6235442c4b45968a2d045b8862b16dd21be462886ea173165c2aa84d90b5d2dde06490b2968b2ddc5a2862916852dde316862f16ed199637386638cca170c33150b783f207b46bd50b58b2e155c3e485b0a16705e40d250a18b324282858c6770d6119e63c387850bc111b60c1802288cf11b428e84668cef19e433b8586a15f15740b550ad82f605f401150ab8aba05b2854c89b0c77239443f46398c7616dc31c487991ca226a11ec1b7037208f23d7c59b0a6a1ebc2c347ef8fde21e2853c3c907aa300a852c3c917f9144628a85110f41428e2cc842f08e212ec25350a1885e12aa84fc7830f6d16b62cb84cb0b5942762388488a1370a541c55099901e23bc40250978f420e1e40b88a311ed05be33f858682cb05bc2908164870b0e1c2c28384a12b050c0c081aca12717e432d5091830a069a847c54b066a1d32846c3a1210d158e35d86b720c1141e27085070ac613d2845c58f0a7216242d2508982f2069a843c1390339028e04f80a30b0d) (ReplayFast.packedGroup 6 0x6d416842cd836a0b32165c1b505950b3e0da82ce859306d416441d1836207420eac1b103a909160d98244882f101420b44f789c213da24ec591093913d627084f489e3138427845a78b1e169a3d0c5930f41068e2ca81a2833716540cd41a18b2a06823d1c5930f451e7e2c9879e8f4f164c3d344a38b22128a250c5910941126e2c8849a893f164424f488f9146223a3f2c8a30fc91f8646687e09123237c44847df91be1f7a431c8df10c5207646f881c8a2f235428b48a791aa234a445c8e511152236477888c909b23bc426485390a622ea44bc85311691fde44b87f6909722e44254801917220022e0c8dd0b811f7646e87dc912b237445b45c1914e1702449c8ab0b81224645485c08ae7224c2b9488f912a15ca446c88f0ae5222e44885728a2f222c28b47e5911a145a005c7e500151f863f0800aa58b1c8491fc77d02ee48fa961c61103a706c40e945a18b1e1682960c139033b16540ce45a38b1e168a27ec54f09f94afe0bc92bd827a069a3d2c5930f49423e392908ea11b165484651cd8b2e4732931c55f24c545261a99148a2231394888441b8066106a880c351220106962ce81a4a1671674859509f8b36427a214c40b08511c0e2748702820313ac08041cb836e072a0f4c1b903d116ce2cb85b28b5f165c2d7450589ca141227fc4e509fd140e2728502894f166425345b58b2e16d221cc40d087109360dd824c8953166425444a58b321292255c599095512b62cc84ac8f77166c3dd47b38b361eca3dbc59b0f6d0b860de82e0835716740d550918b3a42420d3c59d034d1ed62cd87b48f73166c3dc48c18aaa230291bc3c5246d46ce39c91b2a1bf06ec86f40ad837602b22d6c5550b5942562ce9094a577008c089813b02cd4ae601e848aa56f00f404652b58ab6194c3b652b3816e0642958c7810efe1a84894918d0ed14abe0a483cf035b16740d651938b360e648c951e18b3a4782844c59d211114062a884e502561402956c4310a694aae08192a9816e0632953c19b0ade1272280c7170a014a962a2908b101a2292951c6530ecd060e0c18022a543033c0c283c9035316740d4529fa3f61d328d0c59b07a6468294ec03701194a6e2fc871b2533173c32e5297831e06440948119252b02c4011529383fe3cba404c59b0e662022948c84f1021060e2ce81829183165c26585ae90db2304436528f910a23a2946c7330f7a22828e7c35f0282473a8a9c73306be44c63b5876f0e1e44a2450c59b10131e0c89840c98b1e454c450889d1146235446c880924b1030e06180c9004549662a5833d00da18bc92c528b827a47b22d2c58f0b494a062a19280a513238c3ca52478262491a943c54b067a01b4317928582b644243a85283897a1222940d2250f2949fe2ca8131033949f6258844ea4f742ec1f25279a2320faa93bc103235543c6081816890e743c4439527590aa0fa2939c62b0e421d42938c8d510d949be8e58152a4db15240ad526b9012235442c83e6a4b349640ad520f8b261df490752698ea2233c476c8ef0b2623b43d0518b8b36462a41dc8cd1075499e88f8750a4cb1df42c983a90e5a1e82899d1330a1a142c84b52638e6e0d4c3b7526186be1da28f7c59723dd497e2a1877d075644ca92ec33324b71c943a8510b8b3a0f4c88544f389c213ca906c5952419496628a8750889f10ac22748c191aa230292bc1b705f14956399876a9b1f0be46c782fa8fd3002c44b87e8a48b0f1c92251d18b2a4742929c13102ad421e2ca83ad210d485e2cd9216a4a308446c1524f89c2040c27a4d8f808a072a367c7510d261b3c46b4885914622126bfcdc71afe07cc6c7415d91de21ca0a9c15d0a1a054a889c597222513f627284fca21f1394887524d914a231642e83ec8d9f1b3c461c8c51185492e29085330ed549161699244a49321541f552478ef61c8491f511d8b2a4472922c347222d48963a688e3a44a238a921c39d02620f9c88d9140a483450c42b52318f0648c291fc3ab212f164c84b523da40e1d328a8c59322a148ee147831ca47304b48e152378b3a05240c281aca21b1cfc2cd910ca46b11c42c3510d878e44343c1922f0f7548ce314844aa46305fc8c2522f8d4e1f6a916c0b9032547c62c7858b0eea47c2915c7c706860fea43fc58d10fd48a63498ef4a44f0ebc2cb87c72219489647288d0a4470b4c1c2831f84ee0c7618e8533063d21fe3ba872109c214f4384887ea4431f141fd51dda3ba1d2284bd0970339487e08f8141243b154c0b4521b89c21c2427a51578b3a455a90cc39307cd485e1e3910ca42b15648ed5213820648460bf818ea3b705041a391daa41f1c841cf9150a41b067488d83eaa41744641f4520985a60d1c17d487f89ea21fc44288e51146234447888e90e921e7c35a8790a40f18ec4685205816e03c203fc07f00e6008a901c721227144ae2c785430b1644aa86ac4e521a9213e472884e908323bc420520191a21d328ffc6ab23f147f61df8f02a3f745b4467488991de222428b51f98e721cf42f0480f8742203c8d351f78ae2456a8a6c4e5023e154c280485f8e0a1d32407c80f0726453242ec85f10b945d6450839322e947d647a8877918a21da8e2c595075a47128f9c35702c947c63d0916f0b4947be26e85b2a3db16741e69090a3d7151c3148750a3d3165c8f051598cf2)) (q (ReplayFast.packedGroup 6 0x1e043dd474f8e9e505ca0a8fbf04de37faa0bc24f04ca098c701541584ae0964707474f8e9e3d346f3825d1e711d3e3a78de504d23cf2a07c24f04ce098c7f0488784ae096c806474f84a609446f544f78a86503a220c4e109ee21f4443863b11121fc4468815908821d3a9e5d0cb01d602ec0d147a78262426493f450788561e9a27bc4e10a0e13dca0a8159100a1fc444488db2795505621f84471112233c3a754138ace1692a08d16f0b45503e29e854b165531562c484f4965f2cbc2a28c54a81b095c1318fcaa7d34fa42d1540b8e421c9454c54098b124d0aa03c13302ad501639093f6a80735343c78d52a8034a3c88a529f8eea4a7c3d053ffa23e168a9fec54b114e47243a8851502ad4fee26285b2a7f315a42b39096a7ef14f49fac7090b1a4d0a9f9c4d10b654fc684791fb24c94fbe392929f24c94fb61d0813911a60f9a9f5c17f274110862108129222145ce1a6873722e54fa64768898a7cf1c243a653e58ab6194c23152b18e661ed495887b8a7c7450c40853e1a2861e529efc0dd09594f761d793dc906719d441953dd8e6e0d349d482d30eda0c7417d82f9008a17f410c81caa7b71cfc9e653d98d4e1eda9ebd31311314f5625f84a8a7a7016c94e53d1881e161a9e7c6070e354f3635387b8a79710f43a753c98f8a0ed49e3c6a7213d4f16923911f21154f0e27893c18822122a9dfc7cb069a0aec9ca51738f9645ca1fcc35907f14ef62c485a2a7771a9425253b9a2fe422a9dbc64f0ed14ece1a693b2a76b0efc35787b8a7671cdc3e0925507764ec63b787b50f721c5430c91b4a75f1ed43dc92550ede1e043bf86190bf217829d6d1b50f654eae84583a702ee226486592c0a753148428f83af22494e76384939ca74f2114421912323ef23cc8fb53a582ee0eac3be9132a7471c843a646518c8a19442f052558f824952449c89310d2105a9cfc00f273d4e863c18388a73f02cc86b539d8eea1c843c887490d6a1e7a9cdc6590edd4e66124838aa72f0acc1fc534182ee4d029cac3b707f14e4e32a8768887310e429a533382724cca903d2070e914e463bd888ca71f1f9446c538d8272475c9c5c72d0a2e23ca9c4c7bf24a94e1e40c88daa70b42b401180b303194e0e8cd85a4a7030d6c0b2537f827e02429bec7830f754dee257852f08d510be21784a4a6f301e49bbc13f02cd4dd6453927108954d9e26a9366a6e714cc0b453718172008a9b7c58309194db63028428a5db4bb427a536b816e46a423893698852180424640d7835a034e06980d700454d9e05b848ca6cb1d1c77153638c5e49728e1c4bf08e2470a9b0d0ad031d427625f909ca6bf1ef4399876e91cb1ccc472535d83b201a29adc08502c94d6639987b285bf0b7c38153578e5a4b829aac64f0bc1477693888a723b94d4e23884aca6a314cc0b6534f90ee227a9a5c11d26954d361d3817725814aee09f92baa6970d7c0b2534980b608e29a3c8af112a1a629a2c3d3034d4d0e91e84f4a6830eac93f533fa51e1e4299ec533034d4cee26b85550b5d201e40384f4a67305248595337a4e2113299ac2f3031d217e42f91aaa66705dc96953278eea1c84993533187aa4cbe3c187b4a65b23cc0998516812f017c04b524f8e0a493a995c7750f3d4ca628a874ca64f1a4c3cf53258a5e1dba991c345254d4c8601e803709214c7e0218428a63b0f3c953531b8e760b5c38153198ada1e7a98bc5710f414c56123838aa627432c8b691f7a3ee421a978c7210eea145c3f288f311ce236497853118eea4c3e390879ea2b7456c8fd908ea61b06140d6530b8072023a984c7830b0d4c1e2fc909305ab173c38d4145828a0b5297ec0b325f94c16409887511bd4c0e39087a0a4ef1c1493b525b866a496a980c42f094d4bfe0598022a5fb11d424552fb82660cd40ad52f98e4247c297bc633112222c28eec7090c52477297ac5ff0d1d4bce2398586a59f432c96748ef829623ba978c79f0e921e4434886270d061bca2dac5570f9216d2063c2c1016e03c403a8081018d470e35484a8a1531624384908b215213c2063c471016e46a4856848d01de063434680c7238610a2977d16f0b494bb631d889b0b494bae8fa87a2911f223c47b47ef89361b243f788c6a5d304ac38d52e7816a0652972c14300454b8e39092e18eea1e8296fc0bb056a03aa96ec5450b514b6e29090b2a323156c32c919108d11e9e28b88f30f4d0b5616a8100a5b3481c27852d788e21292900c0bb0856128289ac53f0e12163427a91350c76145490052d58aae16ba969c77d074e425a968c7250a7e1384384858d211e233c46888890c7610fc27852cf8176066a966c5890e12168c85484f4a597050c08052c98fd2224a963c4411111201e4038154a54f075c192444b88961d22940c1d7047d1f763ee87fea4bf19ec12652478e12423a225c513089546fe169831ca32314bc3b65153819e48da89dc683091944c60eb831ca2531cdc3b647df804e041403787df0fe9431601c803d09fd430e02e8534a16f17fc30087670a5e118a477c145004523963de913091bf164495348dd8abe454a46ac58b2501234e2c791be919b163c8c848bb82ee491a45cc17724bd22de3de9128916b162489d48ab86724312454c1f7216d20f60da883c914707fc861419f8b2a067a0e6c1b1039916a62c785a885a3) (q (ReplayFast.packedGroup 6 0x34e42ba94fd29c334d46778257199d339e2bc818e8aeb14ac59e83d904fe14a41438625299a06f46738b3d0b360f6413c85750aee0a1c34085971a9a1f54a7f918d081612226a6cd3519de097c6a64ce787b2339a69cd50307b201040e582eb0c06339ea808cfc967b327c59e94e09987181c0e54b3d993e2cf40f595032a2e547469c90df19ce095c661951f80825212a8ec25f04e2339c661951b8142093402085c50395545e1ec859b0b2e53441a494e8967b0f64295852d2a2e347ca688b3d2a3354549535517aa2e5386a708ca0aa2f0f64a8a8ca0aa1f09ac128950eaa2b53441a28b3c9a7734eca668d06a9e70f64a7955138bfa544602081caaa1f34e486f8ce6aa1b1bec167550b82ee49faa84c5fd045e541aa67c52b0b36165c28d94ceaa0f00ec0e5550584f20e32a66c52b0b3614b42ce94ccaa0715e40c855018a56166c2cb851b0faa1f5c374876ca9ff166c2cb86ed0fad53f62cd85970dc61f5aa7dc6df058953e624a8aaca9ef323464781ef193553d630e86dd220d53ce2cb859b29d1079e2e881e7004553c630e81e8a9df016c02b829ea9af29cc1ce8aa8a9a3166c2ce94d729de2d5c5b3d4d116cd53bea6b859b0b3a2d2c5e794ed87562edaa75c05b03d153a63ea8cb2a50b04c494254e787e632caa5bc2e30711500e295852d296d46162bc8577230933f6a018d3499a7334c67e8cb5040a336267ec1f903da3312669ccbd19fa07cc66954e5904a530a999c72d2665538e40d94c2a9c30f6c64d54df8d2632baa6ec6931a9d536e2a08c14a9b3162c9d254d78b3a535c5a4c3a507460e7c5a454d78b361674a6b8bc1073a2d52a6bc59b0b3a0e6c1d08b5ca9ab327c64b83e119352cfe2c493a4967b166c2ce8b3d0b361674a6a8b3f07562e62a6ac59b0b3a0e741cf8b4696af0eb41d48b56a9a70144a5d54d1874e2fdaa67c76d0fa953361eb827f06450b2e1b983030595532e02881d2a993166c2cb87d6a95b16642ce809d2959531e4128802a95b0384a5654c58c1e18d2a61c0532975530602d8022967b2e2c59e94bf874a2e4aa5ec05303a152ee30981d0a973014c30881d0a96f0d0c19254b58af2064aa59c76f0ed618f48c653bd8a724ef2a58c1d10c6a52be44b882aa95b015c06f54ab8ab216c2188c55f0edd0c3e1888515061d52a62ad855f0125529e17c84fb05ed52961de942aa94715648e654a1885612c424e549f8ab205a2a4ec0dd246d526e15c83f688b7116c2fd803d085152662fb85ff0ecd03e62a084b10b45029607c80a50045525e2a085a8a69f12d434994970f3e142c28985a3269e126aa4bc8f511ee21dc8cd849b0a12168aa4ac11f255151e67078f4d04e64032327c64f0ed91b0e78f8ec70d863c62a2fc72128bd3e8e08f84fe9af73e8c7b18f3103f635ea7d1cfa303de081c6c54fa39b5e07c47d14d879b0e08140fc820f1ae1361ea3c820b03e6361aa49d493292a404aa3cd4791ae952567ad826f1c29384e7ac826f1c25524ea498f7704ca38aaa49c26304d237d27e2cfc51fbe3dbc127900a9f8b3f1412882631e853f167a982571f89520ea418f491c1609bc7f254839c46097412b8df49c47520c7bb4ded9bda3db412c8e229bdb097412b8dec9c0b3f74702826f1e81524617f80fb05c151f6a48947d1c06096c6f5547d84c251f2a48ce271ee209647f0548fa91e09741378f44a91f382412b8df0a72f0d549cb548da0ce3fc412b8f88a91707cc0fc8f4ca91328f43148a10a90f3f047a782572009521630181caa90738ac12c8fe4a90318a4833547f9baa095c6e8547d84e63cf2a3dc3731d694ffe9ff8750a8f307fc79552678a8618ac93385a4a8ef15342d854758aca168aa39c51f232903663db87b90e7a46d206ac0d901aa008aa38c1b9036e08eaa37c0450a0951b6022804909fd4fe609c87250a860eb49fc93d7a7ae1692a35c17f03251f76013927f034215ac0ba8173009e145c08784070fb9426645391c9213151a60d881b50629519e05b8194a8cb190435186f6a8c7200408754618a96055a93bc17f032142662a59099211d477e2b6849aa13349dc0ab4129a86651348448179035204a40a391de90bf1c942a5934d02ee204c84c88a70206217aa2fc74d23f61e7a23bc4770045517625584a90a62160c0d6510f8a9e443aa2dc7c507820ff2a2cc03f008613faa2bc12925cd515603a80cb01d5514e0bc8190818750cc0615297a15a4a5a061c0c308db50cc0d581a9028e11b2a28d1f90f71513e06280cb00455136844943302f214840a381a9031a13fc04e80430045512e0be817b010201d401154498ef61e52902c4cf240947fe3da91ff0f6d511e2a285a4a88b12d49f454438b021222a20c185035150fe290853108d14ee69dc92c0a87b1484232543b8e425022a1cc72d23e14bb69488374a59716249765295816a4a520c0c181259550de1d981a8a86b1d344718798a867050c844543182f2063aa17d1210b4950b631a806f0fee22ca8eac78323aa1ed221ec43d09e14b960a392e4a857033c0d454298a7a151c590542787620ff2a12c7c70b62147c29091b8a71f4e3c3a8523d8e1248f2a11c4d30b65508606e81a8a83f01ac232523da47a13c2969c72d25a550761df87b8a8370e9c84cc13921324b02a0cc58d0e1244f427a54178e4a4fdaa0ac24d052a) (ReplayFast.packedGroup 6 0x10342af87330a69353e75e83db07ba3ae26a6c179285535160bc94a49a87151429f8a2c9a770474a334d398a661db266bc5d70b92335c3478d358816103c05b84d5091534be29c94189a4f15448ce4d1f82fe0ed49d04d1b86ae0fda68cc11d229133f6205840f250533e61d592e299ef15348ce4cef8816103c269848889b3102c20685d10b92155426c846308ca022432e4ced8e12420a65accb51afe07fc1058f3499d30d9439987c10621339e2058c9899cb134c2454ce38f12161a670c53b0a8e28c266ec70918b933661b2855f24a9335e205840f016e123a667c11d03293326267848a998b18a43684cc380261724660c227039532f62c2818e99731c9419a8440996b371c7dc81f11f0d32cea448a3a991f136c04348a99b0e323c4548f310406362a658d43f215532be25a8ded1c0932b60bb8ca98756329e3d08ca58a2a0672650c1bf28fa09c4a47437d86fa161a64dc59b09ce1034637c73f18dd32662a98fa2810f102c20680870aba1192649c40f081a4eea647cd871b4a3d4c0f88f9c991b102c20693e4990b08a46c74c7f8452544a63ec55f09ce103439b8c6f828214d2635c365230121b619d946083bf0c740ee81df031219e41c446d18966113c43686d098bf1ef49ac4c5d8b1a4cfc27a4c338d22189c37844fb89f610a2321c64326a91e662ab87bf0e664ec49c447938f26159c3cc4c318d121b32614c5432599217e1d3833510bd30862b3857123a12fde2148488978b2f145fb8ce504c632e25fbc25119812f1667b8cbd04ae338a5bfc3b121bd2d9610d88a28527086c14988a296c71a8c34f85e0969f075c1914293969e07ac10d8c97193e2dfc128826b192632b486f848706d62d8c64d8ce705d20bd464c8b6519620a2c14982910df6323c6578c7d21da20e4a614b63994a15d428d834506ba0bbc1788c8509fe32c42778b6296cb15e42bb83890a5614b419094d119f2543c68f4b4f84362d3c0e58603192e327c1358cac969f2d3c177857921a12d8e2cd85970b3a30ac6128b63178e4fe46144b4f96ca2d3c0e54b7f992e327c1348c6e96cb180c30385fd299e33f25a7c041008a52d210dc21b178a09e46498c9f04ba2dfa10dcbc504f20acc15b8d3904360adc1598bc5050e166c2cb822918621f646a785970b360acc15b821b045230c43ec8c21178a09e45b28b4f054e15d42cc85790aee2fdc6a287471aa60bac1c68d3a986314ac28d94c90edd308610d82b3056e532468d4bf798621a4c6104bc5969e32825b2cb4f1942539c5b24b7f9926097c12b8cce96cb2d3c5b2827919412d965b28cb519252d962ba8cc50b3616646118597185e0af40748c33096a329a5a7c575169e2d942cd85991846165c6178579198a0af461984b5194e03a40c84b65969e330c1cc85750b3215e42bb859d16fe0a0c1408277071631fc6768bf716ca0eac6778b610dda12546744b7f969e0e642ba85790aee16745bf8bc529a22d2c1c48cd719c12f161cc852b0a5a0c9466b832696ff2d3c1cc85750a56165c296851b07562dfc8c28325064e2fc4194951506920d1c17182e505ce2fd458291ab0e4204c45f78589254a499c0358c5f17e52dfe1d683990af215dca68838b04fa2dfc5e582bd15152dfe1d6859929be2f125a7ccc307320ae45bf8c5d191a500c5a783ab075a2a225a7c399191a500c15d82b30b321674649827d1a4e2cec5a78b5319521a4c1fa8cdd18d63462654c5990b3a2d3ca6e8b5298bb2dfc6618c5d191b09dc6494c5d85720e642cd940318ba2aa41d38a9898bb166c2ce8a7296ff2dfc2bc857707320e2c13b91850572166c6598a9907ea33825bfc5790aee0e641c5827704fa461415d82b30572166469783ad19b232bc6648b7f1936323c0fd81ef03fa31746469509195133263498a9498d707ec0f781fd18d63324a848d429a5f16642ce8d2f1a4e2d3a697c59d1a4e537c5a94d2799b2338664d8309191d33661fa8cb2998715e42bb839904860e2c64f8cc304ae097c12e8ccf991a31bca8f8cac998b166c55b4b658b3216741d58b610d262d925fbc5990b362fdc5f68a9b057a537c5f94cc3873214ac29681eb05665464a684cb598de097464f4c6d85d20e22630c04119851d8664f8cad04e232322bac761196653542ba83d918c254041768ce698cf06f40dd838c9147325c64f82631919206e0d888a28a5314a4296935c843707ac1198231043608946478c8d18ba32a40d880290bd6228c40d81ae98c315e42bb8c608ec315d43b085790aee063c1728c61aa0a0e2262fcc5f0dd2338466781f118d9317e6308cb5198a07fc62f4c6199b231840f98c6699b307c41058cd89a0f03949e94cd380b602323b0c7610aea334c66bc2e519cd334e2bc857707120a2c1c64c659a0e333c1318d348ec353cc6328d4d29e631942bc876119a60bbc0c74c65a99a1d843af83d90b36165c3eb86b318c9320e46983ea98cb1d14a81839719ae349c69781b10c22179c31988af104a0744451805318ca52b464154cd872e34d26a6cce11a0e07b40fb81f9199e31b4a848d44967b06ec12685d7004515d62ce859b07b22cf41eb85750692165ca744cc1849e33022bac3d90aea535415b94c9196534e6a6494e08aeb53541ec8b3d04f215d469c8d4d0dd2532269cd5030aea0f6405b94fa8aeb0f6459e94cd04f2)))) (q (q (ReplayFast.packedGroup 6 0x15348d54d039a5a340c1358d48a9e753cc1f650f5881a43d2ae6c2d32b9957463848a7eab9f01ac40355cd868a0beaae5c5270a4601a2ae4c34503ae5372ae3c72129cd571630085f708c5570e19d94e1154957067868edf068a198aadfc73f07a21eeaadec73f07a24f32884c753221220824f1c33b29c21f74ab8870913c555c619d854b0e420e94ab855bb86765384554891f0fb956e63e193cca7f71f0c9fd55b782622a6c9628ab6ab6b195c37955b38e7e0f443dc55b1849e3ddaad7c10319b956b6a3b90cf09ba1f4aad5c7c323dd015602a817302ea002e0058801021156a6392832f0e99569e57e832f101e2c32ad2c5f70cb544f6081812b165654e4384913cab470cbc09c911c90730cec45391c9108648c4847886d10420c4c18b86fb01ea20e2acbc0272b2d56461ce959090730b3c41c881aab4304acacc559f85520fb2acec2ff0bfe3692acdc7090f29564e1f3911d2383215c2b891c0a60304c4081812b28c22014865950b226a3022617d59325c630ba066c0cd086a14d49808560ab331c648d5558f820604ac89a958ea45f1ed491787baab2f1fa441447dd867604c42a585950e420e943ba87a129be23cc47b88cf100a448c3a6882102ae1c243ee5595886e1892a6fd0cb22da537a261c4c32141564e1ce83ab185d56461d08bbc89931a94264558f984a0e74604558d962e0e74586558b80ea03c2219c8ef0865562619d94e0ab0f18840f455858b92174432e55839f0a41040f78fb6ab0317442ed87432991338e2ed85d7081e338aabfc5c90ba2196aabec5cb0ba6197211cc5cb0ba606e40db865b04714d0e29e9342aaf7089c630557982820c92abbd267215915ce28b8572aaeb1c843be83ab24d155ce2e285cd0cb955c63a688cf219645b498b927eaadf11843315491a9220be2ab6c5c50b8e1e22ab5cf671fb2095c81a47718316161a0acc54b02620562219c4330ee155a633a824caa47423c9c3d38726990ed63e383b52a4616c2aacd559067a0cd45c04b9d8c562e72ab3c40107ee0ed43e8556588020fdc1dd87d0aac714f490d555d86aa5572ab0c17f0f060e2aaafc43308d1557615983f6aab70ebc91191e6aab32bc41998afaaaaf147c2908320aaab1bf43c45553886601f4234555180ae0232aa6d54d1dc52e2639287211711553e2e285d50e3554a63929528aa9b39740a88d6caa97171412655498b8a3692aa3c2631f19551639f87b8aa87166c05680a10b0e1e041265541866a0cf45c1553f872a2c329c8c595272154f629e8547187d54ee219846aaa7313dc90d8b2a98af44d462b44c9899212a28fbc81323ed54de7f28fcb04c63d22a9ac3bf20a554ce21a84acaa630ed484f5349a6920902a97c4310c49381670293cca1b3147c86c5349a692023a0a2c17b028954b61df93ccaa570edc1fb5221877648829edc3bb0f8a4f6aa94c72117d1549e0959430a5f705e484481a9013a4beaa92c77527d1548e28f932eaa4315748ed51f3823a47caa8ec55d006e0fdc19280e5043a546602d8090a85f1c84a1755178686540aa8ac3b502fe1e0c1c5811d06ae4dcc1fb827d26f9543e0db82f6aa0b1c148a65503876e526aa80c07708d553fe92991cb288d53f6471874aa9f70ab41f54bc1826248fa5aec6290c5629ea5aac3a1073a2f025a4cb4916aa2d72a79d2410f2553a61578a4aa9cf0e9488e857122a153861c8924291db1c841d283eb241a21542b888eca9bf4c0c2b8927ea9bb0f0c8df4d878a9a361aa6ac54b06761d42942c54b250953463a494cf91c61e42a66c6410c9646d29fcc6a707a20a8a726cf55110e3f1a724c11d27f139167268e4504ae3922a64c40d09ce14d296cc53d25b152d6141827f0f754aee29092baa95b09e413b8324a93f0b64080c13b02014dce28f9372a91316140c65007837a06e41914e65a00e40442778e64a8ab10cc0344b55873a2d52a1dc057006e0242a15c3cb114248bc9be542982f606f417085db21591b3e39086ce8e971d2c2858752a7131c941979388a5b34b643a9539182ee4e4266ec53d19b90d3e1e8873f02820d3c953541986b64d6a4c2c2ff05ee1bfc1704983930626140115415827e01ec0b3540382fe45829fcc08b27014f9608e835b02d144e639083a522714f4e0bf93b18256063a980c4c326014ea61c882ad07c94e268b293f6a6bb1c1499f528fa51e13c29a2c4c7268a4d5628e85aea68b034435784aaa67f153409591aaa59b4b3455483a315114bee0a380f700454b361cd839f15314a0e315862915dd2d561cd839f16a9499e15a9454a4b7150ca1d5255814e505285bc5f7216d23763de88dc83cf06e40f34b5787462d5a8eac3cd23a9221e1278886965f13dc59750a98a7242a2918c54b24b548962a592fa9aff166c6bf44fb8c0a13ea8c2c77522cd341e10e8d06a307152ca1450ed86864ea2868c3c724613ee62ab93889f4705249a2487f8b2621fa7cec13d23a53e1e2a684fe9ea71df41cf93029e6b0b6c8d94f3186960504a4f4ebd8d26477c3d14cad8eea0e94899485186ea2144427912311e232b223bc4ab095210d423b41df85a6071c0e281de9c0b1cf439c91b523061eda3b8c4e50ee137b6258842b0935143e86585950ef645040bb850f1119371e39092252229369617f82f70dfe1c6a6c5c40b1b0f04ac27f4d7f89ce) (ReplayFast.packedGroup 6 0x567a4b6c33b0a9657ec44e91c912da494a4b7c50f0676538405e83d91822026cac793008a1f02f43a2872307b23b7a164c7110e05002e4bd80bd0592002c2a1858b2bf61f7444d8b110a1e18ec4b7400b80162cd24b7d56312db040c04d47dd8a8657ec452885d1136450c44c884d0b1605dc1ce83930fb9143e58581378256026e65e95f880170f64586896f12da56340bb89e309ee2cac2c68709230e238447490cb0a1e22148a0819f2a7213c409a8137013600cc00549e3825657e42c292a914b103be26a80ee81e703cc07a92ec85930c044bd80bd06d60b4c86292171dae2cd42a1858b2bf6226c31d89e32152558c01982c8a18b02f41ec87451dbf1f54606c7832bf1302e15683e8980b11c4260848c969f040c9fe49e3a7a62cc24bdc74507b202f43ed8723872e3be205ec723017a15640a7897b00aa48544f194a31511278e384858d230e576447088e90652432c442914121e2558a4bdc0bd242a528c4f1935512f62a424f1c0bd0e46528c550897b817a25e62ac85af024a247e8628f868fbb1dec1bb83e90ea709543cb4723a80602f238fc4d10b5d0156384858d0a7a13842ca8725065e0e8409c95a9247a4fdc46784050066432c4208889211a0684a348054859303d416490eb0211112e15482ad150510561a39126817b0f643a280bd0f36105422588bb13c61f74ad6891e889702f4225858d0e12577a225c415017a1dd41d287210f360f643a2949508962c2c8d784d102ee0e4c907923f10a216bc1948339025e0b1c28f8b4f15e1105605e95d711e6472420a833b0262484ca304415817a1e6c1ec8745082a5254aff8a5688971d141ec879b292a1f4ca118a56882b575c478863b0b1a104e9099562817b230405e84d127e6433c3e191830896105419d813129c230344f689ef18061c2489a841302062e4cadd8685816e0b04954944b01e110568c1897b12f22cc45938b110b1a1c240bb839d230e238447490cb0a1e22148a0819f0136558c2788135026e1054005444b817a134486793f30f8657fc52f833b2bea2b42209c33b00da18bc88440bd87b21d1405e94950fa6508c20995bb14bd104e52f833b1dd22b44384946d1e4d02f6460961923064e246028c0b06765384ae18aa10e12163409888c1017a4b6454e40bd867644d408281070e12163427094e10262165425784bd1dbe18a42258753123e248c54f841311a22364453842b22861f9498287230e3e02fc05e92c90ef21a143c84edf91822a72605d389180a586452b88c1230616343848a5b1182293c8c388e111ce294c86588a70c525752602d389118258648c184d31dbe0ceca708c05181644d4942c10328cd302e19d8c0b17762fec05b8725074218a48f5928511b601ac42e80f1054e0faa602c33b29c204c426988c10e8a30142c68709226a040c9a292d9016e4aac95495e70b064c1a9a2c7090e8a2ffc05b92ab255218bc2c18b91260f122c24683450c023b9caa7868e980b134c460874518162fec31495c109664d146024edf89a64e2446096192306586c76f91af0e1202dc9e18b0715ea18a419792aaa35f2bec9aa8b0a9dbf586446091832712134cb0d87451dbe1c2405b93c3160e18a478984b3268a2c2276fc8c12306134cb0d91cd161602dc0bb839d07261dec76f832906722bc48d7819f01760ad407751af8a42147c408884f06ea0b1c8d74edf9182134c76f9345260d586e5878b2d016e1c249e15389ac324e24b0d8131067605fc156818f020651848e48859072e0fb296cc33b0e8a18a496c875311b2202c41084451e25586e19d95ff159a57d69099134a7131e0caff93892c3a586c46095f5072e3bbab0ec57502fe064423c8587072e32729c4cb2d21a205fc9c48afeac371abc96b5307964212cc5944edf8e8a570476f834525053c4e78993071e1958668678d8702564316241819480971094862804aa8db05fc99a481782064fda025d46d0095067640b819ca5db4bb48a05617a31e56fab0ac1d70e7e0f441925613a31e4df2afec8992bfa425ab08c5432bf5583e2c69562ac1b107464c5495a19e51dc26887d2a7871634270918711c223a49c8888508de4f0a955c0b70e1216343a592d911a2104431d848b2ac6160c9555377a92a154c08f8c9902fa05ec212802300fe4ddab05c5230b0d49ee93d874a8867107488792fd086558262c69186ac0f0cec9215355865e203a96bc4bd26aa4b5a878c12f21e145de8bb95faa9e712f42d74423884633da99bc3970d120ab4a795239a66e2272219c421086648e2b02c5e10d16580e23982490d0158061d095a921760f9aaffc17f256557f62b485a4a2431c7439f8bbd0a864484afdc58b0b4957e635395be918b231446d55f78f864fcaafaca5309662952994c50d265157ce1568c30abe314cca1555ef855e0fb2af6c725074220e2af5c39d243157a62a1832f27d92e763148b9ca9db0eb4a7655e7971a18ac5ff55e5879604e43928313058e4faaaf1c3c303ae0adc1515209823a4822956c74125590f1e39f83c726f9112e2a3844aa86b1c94a1a55e19ea64ea688c93a8abbf0e5c89c55dd82820d1c0b548838e7e0f44adc444b89e2220c31d886f11a2112aaedc62b0e9557661c9839d230e49041f355d7874a4b8aaeac7490a2a45029f1d3e32699574e3149230a78f1f0c1e593c69a5b)) (q (ReplayFast.packedGroup 6 0x26c5f88bc9184a1dec05b858d0e120e543ca88e111d245b44428c2f2c1e040c76f409ba18a0cd4005858b288e226c31d809b178e02dcb0781030329026e2c59447113a472444d91430c76226486590c50a960cf400580cd0e12583c08181510136146c3428beb096e4772066c54b026215845f78b95016e040c0bb8155033601ac96f4077abfe056403b8097961a02dc3bd81952a7e232203bc00b019a056451590c509ee162c58480b7256606542c1810300ee1c2461494092c1e12bc3928881091a2bd447386830ef61e4203bd2b302f605f42c185790afe05c405b90c10b162c2c4b5896915f642b49338969016e1d1457884c91642133c87a8077091a11ac90280ed0586025c30d910689930e9c09c862f147e55d446788d91662432c8cd81a301f2168405d8b2909922cb2584c00b02b2545c515cb05162e1dec8628b15072a4a1469749ed825606524ecc3432ac90566aff854b019a002c5958b09218a2764a338103022e049c604877b016e4acc2c1817d02b21c24b0793f718ba18ec392868311a24d9c246874b17c6133c3148bd482b330240bb813117be0e9c4f688cf11b2432c40581a302b202ec03582b901d527b65168a2b00462f7c918862724ce2e9c4f684cf21ea54024ecc54b026216544ec8bc9184a305c384928519712cae0058b09218a545c2a58bf1184a43243bd84e10b1a1c2460b94670206583c62e887d0c761a0c9c888d108de1d2c9b3862918592c262a591088ac304c43a28bef016e4b14a4484131855146e3bd83950f29033600590c516124484aff87450ac214dc290851f0a36146489380cd165632bc57e40cd8e8a162c06684e10e12519c08194091852583c39284af10fa220457a939111ce1dec05b846f22761e42066c96b12d202dc26792b32182160c856848b00ee0332890d5ff16121d1486285610a6e002c4ec80b7099e4acc2c1848b08b20ae49024c09977a505c6045109a50a43c24ecc9d917923094657c725250a4fda4ecc58b288e43c444c889b0206432c8a189d90ef64d341ca959b178d2c26aff91090e8a43142b0853700162c24595912116192c26290851f0a6e1d142b091270686401c28d851928ce040c0938b090ef602dc26792b30b06123424586830816116466e90ad019b481407680cd05860afc13d8b29165a434c6574b09a00e1d14585895f0e1230a4959925b0b0642b458880cd24422c2425a8b0ea24f2c1458a91218ef602dc267870928ce040c62e868326de4aca884d5ff0e8a43142b085370016545c864d0c9020643c45f88c25016e133c3bd84e10b1a1c24b078c5d10fa1a0c9c8846f091943c62c594fea193026c5f88c25016e4aa4267877b072a1634384858309161e54208928e813704c42c594471136450c4ec877b258a0e5489587970e121a24615809b184d27665f790a9016e4aa4267841121911a164ec89db17161a145f950c58256519a76fd4890825397e9488376997b1b743124c57868a5852608d1cd0a3e134c86780b721722e4c95494892b56160c245848d0c021a3c214866f007a1eec078828501d92eee29e93e6972742e4ad680b709a6508c95487d30b064d9c245868d0dc610a401e80f0966b14f42c687092b52238c8c34a3f8a8e4d8a080c11d06b605943ee8079215a063408092fe93db54f45ef9363187d26f638495a892db1a4496b48c9825644f42c68b2a87c30f8477c4187830e527a41ed36909151f76041812102c9042e26990ce817b1704464408583ae4fe2005c3d90e8a02f4005879b12dd01562c68709230d002e005811d0fba042c00580bd280601541948339065e05945c18085152501560a7883d12da163438480552bb22ef24b6cbdf26aa302241ed591107a05dc1c995eb223a21648a688a70e0a4ca241ecbbd1932453420e870517fa151c59a47dd8216002c05e83d90e8a0d1c3ee87d51dd20ce45d88a41147e0d1c08e8145182205923eec96d0015042e00580bd07b21d14085896f28061f7408e883d06720cbc5bc9419151120f605e883d072e150cafd88a510ba02f41ec87452bd20f9c5dd83990e1232f4890922e907b154c41e832906720cbc0b2816916f226fc4de813b027e020c9c2483d872e154c2a195fb114a2174af483e7137e26f41cc914d2b321c14388918f197a44843dd410b801602f41ec874506021f744f6924505a61f5476b814f0216047472f410b907a03d441f87eb0216042401990a893db1f740058347017a0f643a2896d0faa27b44f78ee9023a051419c8165172630460418079270925b608e80bd07b21d14287ccbd08271cfc1e8922e8017002c05e850f0826304419d896d24224f4c0818c5698232bf402a93d3165525b6098833b12da0e84908810328c2201442095e4966b0e5cb00496da7a657d45ef441392da150cafd889b0c76162c287800b27a625ec2098afa92f70e5caf4496d92da143a4b7c7d50e4525b62a195fb113a472419d921324a5143e005897b017a25b4ad380bd2b220ceca708bbd072e0f9c287885892db25b44b787dd15e925be2a195fb1132432c02a908d235e05c49d8496d8a8657ec44e91c90676494c08194e1114a217428789bf137a0e5c1f682a916f22a24342c4d50d09143e09895ec801725ec05e83d90e8a002c19d854b29c2143c4b795fb114a21744b687d51dd20d145c989e3872e) (q (ReplayFast.packedGroup 6 0x2c5e58b8b48a16f156c85b4c558a72315293dc53924f50b7e39d82deaa5b150ca9e543b81c250eaa0ac55d2829426619a90988883152422041df836e077a968c13325a132b62c58caca52f515c94b52b18f7a4ac29bac54726e94e362c9938c900f14fc403541f8e661f04a9653d9877e4f6435382bb279a1e0437a868d23f1107620e8421221e153c97e8103023243d4a0f8154aa73422c2c4925aaa674bb42d453258a3a4c929e5c2bb27954e561a69394995305dc8b690cb0efa32a2a8bc3a50d261e929fcc13927f14d9e2d3908b26cd543e39995018d5e53eaa7fc11d28d5237e98994be833f067c0d085710a21205644c881502ba237aa7dc3cb26f9537e25a95f2a9a744741f393e18ae24f8442b4ca58caa1dba3d2d0cb22da1e8c3d28571194953461d2885510b6234c8b6919b282614426f5c26d1bd552fe44c85a6a93f190c1205495a3960552a3ac7750f2d51b6382911498170e5c60554698f7a485aa33d19b2bf54a0632a9280a7db151419693eca81320148e490cb113a5022a30d0a3051210baa25c4712a654f663e293d8a837466c8919409a88e15a493f53fd8a8a04c41d6872d27ae30842b49096a7f31cb484b53e78aa246aa9eac54521e14f4609881a0a79f1514afd53cb8f960fe29c4c08b2711478e1e191e322b14f0e61081310a861c84a6f95fca783049c0c953bb85520faa857c35b215d4e262ae943f02d54dae2908326a6d30ca41905367896a2b129b1c4e727a14d5612e8fcaa6a30e5c3ca53458b161e5a90dc6a524354ca619c95daa62b4f3c17b5305a60a2aaa983c6290d914c1625b8ab2a603162c88a52ff83c65372978c1bd2a1d4bb644d914325bf162c04b52d988e212a2967c8d329f521b6098886ca5931a2495cc77b2557162cafd929190f21e5a947c80110cd49ee2c484f0a4d313ac27482e0a4cf11c4b0584aca4b7226c91cd143012f1dec344809698cf319cb0950af811642ba91ac397225548be32b8462a43711c49ea52078b3248d2025c0b9009541f63828505090e120c82f878f20f94816242847f094947de81a904504e23d9a8f2d3c109e5478e0f282a2a3bb18d420b91d190c622c28d7c8ef0649051608b8144a2ab04ac282513d8e121d2289dc6af085f11c425d842ea26f1cfc0eb82a3224f495414e4815902a432c43b889928ea1272890c5e10cf24792864c471097e4eea860c12b28d53ece31f84669eff12c491c80f89b87370c7bf81f11f653c4e90384f48fbb0d6c3ee4edf8a4e04fc8f14cb98efa2caa657c347023a059262ec51f26a130be0c49315004530ae315925c984f0f0c8aa4c25866a42648fb4c1f9a6a27ea608c17f18cd2fc685c8bf09813096c75244258aa64de427f842500452fce035823e97e302dc26992b3174f160c41e44fb808e13ea5ccc7d91df12e561c88c0a972723341f44b8b896e16a21f0c3e11d95214e429882a96ab0e74a5f4b31a706216a595c72124d11306260936a830f35bc74281f11d39045608a8186965304e41d081a0903b20740d74b17874a2d5258ac39d074a300a586c1f729a52c2e15682a9175d2c26157862b24f52bc6a708c0e87bf0f6c1ef8eba95d702d48604a2b9a9e3baa4b4c1bd03760e124aec2571d69031e08e941880ef25a4063800b14562c644ae80770e8a57fc5828c110ef61a24ad74a2b92ba031c005874500ee56ac58e8b930eea040c66e868326ce160c959495d92ba25a6a51807692bb031c0058b15021601da150c3cb213d018614e82a100c207a2464c2470549221630085ff23391a163ea8ee881db1dd439094d0818f01dc063800b0d0a031c03b84d3001603b4aff8709110a2fca076c0b70e1216342a5813102ee519c0818807243601ac43e92cf01d922168e6854d09a623043a28beb0c523c4c60884b3024e4dac5f64685a39a153434295ff17dd1a163a294230fa647342a685210d0a0ca419a833d178e58545ca468582ee47342a68c2711823054314854b0e8a1a146088bc70206506a342d1cd0a9a230460a8c2709a6570460884b3024e4dac60f44dd8d123bca160c54b066a1c949c740c7818e002c03b95f705820cd45e795ff11762eda160c0772bee137486786b32bfe1a12063d5ff00ee4734290851f2bee230426e90cf0d66152c098800b0b2a1a14194833d200e221445d89db17de2fac5c584e10b1a1c2416080c725e210ac5f64885abee1374867854b0e8a30ac5cc80b71726163438482c10206573c078468580ee2304098800b119222ec3908bef17d64a1c442868491931d146158b93110b040c89a461b874e033203bcd3b00ed15862e6868e8a370afc46c44f791e6229c3a444c9a5c644dcb0742c391d20afe8cd96108337160c95c90ac82b3160c9b3409b8b06064204bc3950f2d01deaff809b012e002c03b809b1456066c86294670206049c15f877b016e4acc2c1815912d64acc05b89692aee556215fc95d1616257c57a8c29066602dc95984af15d642b415f958a8337002c03b809b033628aa0accc2919ba12bc89d409babfe01dc09883350652026c862815903362ef4aa0946717be27344e780b7256605dc15f8103024e583c85683f710fa01d41cc93ca83370ca4a8141598652162ca23889b0c76540c05b92b3032a05c408180cd2c1e0e64aac82bf07ed03362c591d081370cd40058745218a) (ReplayFast.packedGroup 6 0x47acb2645b5898a16d28f5caa123d62b442378a6b26ae2a448eb88f910ba0e94a018a57065a51761cb83e6a6af2a84ae48aa1072e0f0c53f846f14d647ac56883a506924854814833714ad47ae550846f14d6002c56788a18e661efc4505113865e2a4419c964490e71dd4b1e449fa5e61782237d113159e47a45488725065e4d5c56688c1157647ac4399113159e4d5c566817923d22a44392832f0b2e47ac467916d230a2b44a2e8aa123da0f343c185210a4e14cc6f887bb240e161c2d780bb0d222b1423784af093d4d5e0bc91e9127624e4afb937b15424844093819107924bea889d3571542444c8ab8a90a2d31cdc8b45113872e596c568877526ae2a84b1e911314ad4d5e8f49356acbf155c2d8565ba3421ccc3df93312cb559763de962907a21ef4399958d2cb74d5c5505657916e1dfc62f545d95224d5c5678725065e2394a2e91eb2beb230455d545da8ba236a9bdca9126ae2b3c1978393241e2b429abca9107364dec568935711f2517642e9358a6f75504472535991ca2a4490c95f506520cbc1958a57159e29fc2ac935915a24ccc535813d27c94d6649d89390e663ee43df870f0622190c3c086ab26b12396548839b07262b2c2c595d514ae5174472921907d20cbc1958acf14fe451c55d85410b4a22648b69265248a2b428a3c55f0b1624ec49c865901160ab456688dd15a24d5c8a388f70e0a466c87f937b0b4d23962c5893b1272215442d90cb22da466c9a692652bf658445358ad10a6e2b3c4729367159957562c58545166257d2a2ecacb15220ca490c885b233657ecb088545159e0d7c52b479987a21e629b3c5a726ce12bca2e53e3a766491455753b38abe24ec49c93e327662a429f1d5d514d644bc5508cd906ca24ec49c93e315960efc3cc53e38b161dec382839527c61e521b3c36721fd4916b2a8acb0abe24ec49c811d11ba0d7c8968acd14d6162cb2d8a91028249145508177073a0e4c46683e9055e595ab2dc35f0abe04748968a6b127624e446e8acd2caa2b2c1d09403154259669a6877b0726432c8d25657ac2a29fab2ac7bf2955594e1ea92beaca315642d7564b827a592608e835f230158deb1b8a910746592ab1bd64915420e7cb1b56499596162c1ec9649074a29ac91b949d01762b149b38693096a593e2898898ac9b002c567564b95224d5c47c885d181559263cd86b30fae0f0c78156379596162c3ba93a5072629acb1b91a4a9a3150c9778f52a62f2154a6888cd22da142c98b5647878a4afab22d5c914fd58de8b696370f45579e1e795e6a7534ea49325643877a4afa855c13f00f642aab20d17d14d558fe099833502ad58f6196914eac771c8419d9150ac7341ac7bb825b1fc958de34983cf2bce2b12b1ad2bf14d558ce0a48c56ac6356f4548562fa66629aab16c3a50f4a49d27bfc68d0bc1353e2a0842b1efd28ae38a85f70ed1224e202889287bf28ac6a783df1db158ae1d8824cac531ccc3dc5627890e1412b12ca5714fe01b455d5623888a105ab10c38121f92186277841910c21c3225cc6b7092a12e218cc5210632538a4aece8512ba3be2b0fc3711dd60db41b98ea4ac3b3bcc12b8eaeac370984752437186da0dc475354e380ce07a40328534a91f09c476241afa9c606baa3ec015001e0242733c015001e0232730c24d053d3796a3e948f04ea097c6f240319cc200c401a8e669cc339840198f6aac27554402b92bf01bd043607a810c88bb1d9422e8662ac171bec16656018bd606baa65c305299557f60a493190b0a06b2a2ec3d50d5e0374a2e55f5865a4862a03c32d280d57b609c81a0abd7157487a802300f61192a10c3bd28412fc62698bf1016e4acc0ca8583008e122a5f8c10b17e1579e0a480dd03554dfe0b4937f02c94f862b493e0abcb0f3c95f547b823e484276bcf0328f63b5aaefc0f5021157660f882031f3d4ffe3c187d0841b150c9ff420184020832a65c825106e532c2dd82ccabab04f43e08733237102960b6816900ae00e405251f5877a0ffa250d1f50941068e0bb8139074e068a077c0b701dd573e2f2861108921b0431a481b8bd2206c6f5c41710c6208a6f3cdeb1bcd426e0c28783213646b2ae1c67d049957062ce817926c54da644c88a5109a21741ba83e7058e4da2289c15d22da144aaddc3a50eea1e8c1c3927eab5f1c24ab855ad8a960cec3a655ab8f8e51da90fc34b243d569e2c2817b1dbd51e633a867107151dae2af876a841b39c4739820d1cf937c60bc81a89bd737ac6f8826304ca389a6f8cdeb1c2209bca3c4deb84e209cc1338e0e9bcf37c46f58de704ea51e26f5c26b1bd537c67aa8df104d23dc2100d5a7040a080477055a79d86082475c44398c4210e2463c2a914fd22f639683168a1322f4463815d2336169c2d485650a12126aaccc3d900ed4c6639f87ba8a27128424f8513263156462fb8660a7b31f149ec558f913245b47a9889d0e4204cc1d18838ab1b1e0c3d9558b888e105aabbc365062155961d1920b230948661cd9218aac71a4c78f55418aae1efc2d8517fa69a45fcb085315a62a0beaa9fc7c707f547ee8fd9184833f0e940cf53b581b6512a14cd0a3085e0a6414d832498471f0439993b4980f46d4b0b419fa2da432c0cf4bed97da0eac1ce8c2297db2fb41d28c06aa7b162c2d35429a5da169a5a4c17f2851))))) (q (q (q (ReplayFast.packedGroup 6 0x441704751840e07ec79746cf9f5607bc7b646cb8a665922250c34121ce582a190c69309424c9a18fc34d0e6e0c8215fc3f5063d069e2a291f0805b02940168aaf076200b455781df014a0fec1aa8a7f07fa0a9c19487eb159e278c52b854b05762b3431582bf14d606140d391d5284214845688ac50d9e16c425a8aca857f1fac567802d155e077c1fd835514fe0ff415d8acd0c560d0c54882a713c6295c0ef87eb159e02940168aaf0d1248c446788d722da230c8eb86cb15a21a44a9841df814a500c3f58acf03be2a443928a570a960cd446d87511576236415f8aca91b71fac567802d155e236c56587cf159a18a4afa48db814a00b455788db0fd62b3c0ef8a9114ae0cd42a5893b127243c45358da3876606140c78c33830a049c97d8190957700b455787c715a21dd43e78acd0fd62b3c0ef8a91066a152c39280a50ea22cac46783ad22da29ac993818528422b1246dd2130149077e0ef802d155e02941d7834305a60504190873b0fd61fc608e931483bf02940168aaf075e0b4c1c28343237e24ec52b8abb05f60be408181df14fe1fc4535828d246d1fc63f58acf067a152c052802d155e43c49298acb0fe2489c3e788db15a249cc5664abb8fd62b3c52b80a5005a2abc1d78343237e0b4c1c28abb0f9e2b34ae4827714fe4a6c155833d0c563ffa55dca57014a0b4c0168aaf06862b2c1d78705070a46fc3f58acf2c2222744538abb15a20a3c1e34abb8fd62b3c2a580a50e421d3419e96448fd702940168aaf127624e41ac87eb075e0b4c8df838503ca09248c693dc95430ecc1fd47eb9522278c52b802d155e0d6405283b107ee0acc53f83310fd62b2c2c581330a8a44bc56893fd0b4a29ac44e91c9233e50c24f1d403014922fe39b83af06ca050489247efa8ce23a23f5c02d227e2aba052c0a5159600b455787eb227e2b3a3f5c0a515961fac2a395f48fd702945658aa1005a2abc3bd83950fd629ac0bb88c110862aec56686890c521fbc56883ab19f255d44788329109e450c1ba8793058e1c1417d811d14ae0cd419e8a9114fe0edc89847ef814a2b2c4608abb005a2abc4218acd0c521a2455087c70b6616c425784bd0a3e2b1421583bf0f721a4498387ef117e159491c48438f9e4fca3f5c02d155e24ec49c817928a6063c09383bd25f50296550802d155e1fac56880a5159a278c42187c10b162b3c597c2c3012d278e3f58ad1005a0efc5574843814a2b340168aaf0b16210c52b944724b62a82421c35707f502963f58ad1154202944218a5691cb049c97d4843805a2abc4218a6b07821f149e68533236d210e0168aaf0f8a05dc06683a72c6102963f58ad1005a2abc3e2893b12720d5c052884314d502961e0813d257a06ac8dc851f0149210e3f58ad1005a2abc9d98acf15421f148bf96308fd7210c5668aa10fd62a4493288f122864b7c550484395421fac548926511e6210c453872d0752167c0168aaf11ca0ca41aa835706b229fc52b8acf165e497409988c7062e29ac0ff81f303f20ef415d8f4f1b4637c401d955091cb00b455782bb15421fac548962f077a0fda463c177075603323f5c58b005a2abc55093a52c811c363be817707562142237c7c1275d0b362a192f8821f2cc41f440f38a164e0a05ec0bd0e1900b61cb846f14ae043c53580f315a200b4565858b274a2a848a582cd0e0a4824548446f821e29ac0798ad1005a2b2c2c583a5274a2a849fe8a9107860e5c775410f88de0ca40798ad1005a2b2c2c5810f14ae15142d2889922da461454888a510ba2274453889b22861dd41cb879707da1a0c1538349005a03cc5689637159a1dd41ec8acf0faa1c84a6a8c330f3d11be0798ad1005a2b2c2c5810f14ae15142d2889922da46145488149079e05e40d687eb159e3d4c2378aa08fd7043c52b80f315a200b4565858b0a8a169444c916d230a2a441e781490e6e0c940eb8a7f0fcf0cdc452885d13c511be079802d07b257248b494dd159e1f5414088c72226400a166c0f315a21dd40168acb0e5a46148a7832f074647c447c832906562b3c2a0885d14fe2aec8a383e8821f03cc95f91e107924dec55040f381e62b3408782cd15410d3e44c90cb02ee0e748a0812f26d10b360168acb0b164b7c47488eb233621749b38b95073a29aa087c0f3159a00b4565810f14ae1514afd88a510ba0e5c15683ed065a0cdcb228a90821f1e0c01683d9021e2a449f18412821f0f2cb1a802d159625ec9228ace81e703cc0878a6b005a0f640bc8fa311ca2a841e695f12121043eb2680f38d4e5972016c46f14d647ac0bb802d15224d6488d908c805b00b456880f314fe043c1a78a56821f00b456891eb072611bc535893b127256249218acf06521e62079d1eb072611bc53580f314ae0cdc92140f3805a2b442378a6b27c65932016d1eb072611bc535839d195221541f3832907d20a9c402879b26f64d5c567877b02ee485452b8131066e425c53f850b03ae00b40aa806b047e19545ca8acc805b11bc53591eb073a1dec3cd937b06024d5c567921514ae542c1c981771022213c1bb8243195221541f482a72b761a441f3833714fe075c14f832910a20b1c39b83230262425c393872b127624e407982cd107e1f9c3f58827021e200c012802d11de02745ca8dfd0f922b329abc46f001629aa8f5c46f14d6) (ReplayFast.packedGroup 6 0x97c6f051779cde39fc12f8e74a2d75874604c271181145a630889c0998300ec6605147a28e39bc1378ea4a28f097412c8e748c6f52bc31b51279e2e111c78451259d5a0974778511b9e424d9478b5113a2263abc12e8ef2a22709d4b0d51099e4e3c743a38ee8a20b094c75250e79bb609446ea4111a51e044286bd09921ae3abc1288ef2a1af09ac12a8ea4a1333a7c762825f1d7520e63928838a12f069494b451b8e4a0cbc28d8bbaa123069494a50638a7a1c2490c90bb2b51417639b92a6a0b304cc84c5027874a1e92786cf0f1e1a1ad4788451191e220443be851122813ffe1d287a524913eae285815a9e9f0124a374f3d819e4ce23eec3a50fb93b7e1d28ca9072649d2724c177072606726fec77d0f4515b6b2793bc8acb150c25885652942057443b889911ea168c2b393028acb150c390856d0aca4fa2678c39322ee0fa2670c32f243133462ce91e12b01331629e87090e424a7a637ccf319e20c146684c2f827a03748594be98e124b2a5f3c733265d2f8e399933097c31c5c9f34bd78e661efc9984bcb8abe0d7c0b54bbf85720ffa5d9c70524f511be1df83650abe11ba1f1c3e32236465a5c2d089050a42ca54ac13d21660a1495f48ed82620cec476410b82162a525a9c8a71775042e08595ff177d2bfe3eb8722959f162c92694468217042c5a98a9513a305e4959410b93a22f9c54a810b17960e4c0bb839d159e2bfc06689d317c52b3e0858bcb2c92031c0978b85055206724e9c557239927460858bcb07261dec3a289d115fe04ec5f1912b0e0a1c2456749d182162f2c0058b53067627445f087092c1223ac42e810b17960e4c1f383991a9a2a524e8c10b17960cec0058b53072627444e9812b289a0e645d98be322f258425d9c179087b04ac0c68d870906433a09dd4ab01061f4a085cad116a604ec57f810b17c61514afd8899219610f41cc950b176510f621e949b152910f609d8aff02162f8c2a28a9515a22d4c194910882172a540858be90f8e508a085c13b15fe44fc5f3854b152a42e45eb8ad116a604c42ca87212bfe042c5df8be119f213842c6870911e223cc27b863b087a145a5d9c3b1177d2d0e0bb80cc95a32a541de89d113a62bac061413b9a762a5203fc55f016202d4568807300fe044c09d918095a34aec0b64acfa29a2f82566c55b08d52b2e04d848e94ff06f40dc831c93fb17a4ac549f9830a1e0c1e6838a93830744a578632933b0ce43178721041926561ea80dd0f7616042c284ad0a6206b240fc58d0e12480a3eec775072e482c98146d181a60a44a19408583ae021435391268bb349bc2d2435b815a19d4882824c8557090411f81c503b230ba11ac35d272503a6197914e81075954a5587c30f8e020c074808b023a156416293e50fba4de409d8949129a4e12119c1bd03760e3a080c63b2c1d022e0748101010652ac3e387c32caa594c0058235023a0a9cb288559097a0b149f287dd103e4de409d806b04660aac045899d27090aae2a3862906b64e14155899486b7265c155c6890da108ce4c9898f270903a6b2880e9010504060419651020203a60748cce8203040408e9215010652ac3e387c32caa0b141ad8e49103e087411982ab037a172c2ec89f113f2270434786290d12409c82083051f6d0aae04194ab0f8e1f0c162881f00d615649f2813b023a4de43ee8e4902020a9cb2a9651097a4e1467389fb13e627d467086891989040608e92152806020ca5587c70f861564b2a859b13fa27fc16293e50fba040409d8a7f0efe0b8211ace49058908ce3318233046a059211cc00b14c5022e4cf800b1485020e04194ab0f8e1f0c2ac96550b360474045818d291205e41558acd15960d6c72487dd26f208e485682ad128d2b3608e9419055a0aa45d9800b16850aaea51811d0ab20aac1ad8e4927ca1f7411c892d14fd022e08e808329561f1c3e185592caa5944045941526f204fc0b380e7287642cc1558acb95962b34530408ba9461564a5596510f861f1c04180b3023a4854a01965508960d6c72493e50fba08e409d8483004632640454acd855a002c5d94acb855e2a4656c800b14dd112e22582ab94f204261558ab2810752ac3e185592caa594408480832806485408e8e4927ca1f742419379027632641ad8239023a02cc011808b8bb60b8498a4083821252ac3e196551522022c0418079023a0d6c0c682390b06435c2e485d708161a3c2474a918212207e08e938082130474084819490031c6c17e47ab873a0e845bc410981721eac08e818f0b0a05f42ac8167027e4854a5587c32caa166c5a48a9102121c1417e81b7257617240e54109a42a156408e8167027e063c5a48165029e3adc72b8ec31d92359407a82f1004e042473888010416207cb004ac58b3631ba3d5c8c10f5526260bc898b131242b2557c62d15811eae55781030f56065255dc1f3035d1eaeb2894ab0ab200dc073943b012204fc02e805b0b3632543d58534955f047472b45618b8615823d6d54f25e91eae3d687ab05452a46ac2957d14ff04fc52b90d694d706e40dd829e94af04ec76f46c1878a45aa2b1c6c10ac6416435a905a8d83417483186c120d1221e52b940f110e3efa52bcf4d1ee2095479e49e382820d5c8ed91f3199e147ca8e493b8a5a569a49cc11d199e47ccabd82f689ef1c8427b8cf891b7)) (q (ReplayFast.packedGroup 6 0x2c4cb92bf073249cc1668a28a4e711044fa800b132e0f348d089e113920e4c3bd8725065e2352936c40b1932288422089f509ce10342af926d1452166c6bf8ac5027a27244cb83a1277205c40bb89e10f064d8a936c44113ea49b44e4926f8aea31f2936c40b1932288429c844113ea0e8ca1c52538e2e13ea915c55309fd43de2ce818526c52a862a1810317d1110622093d3088205fc8b28aa1144e288487b8a232443150c5f450f788822a84513840b0bb617241da92111452040c974872119ee28849fb84c910fe0ca41cc8a251b931f3c1fd44419542289c87b89c90e4a00842ed82e10fe2259c19a8441132e549c51088171b91110655080210bb643dc17087f112ce27244f083a702ee11040668a229b932a842ed85c90e3643dc01082e100264c5417e8a0586aa072a3f8c40b0bb60d5c64c87f0888343dc4e4813913c22a845138441258a28a2220caa1144e102c6c38a210e12176c2e4871b21ee272409c85950e4a008417080130ba2006c04187c712ce16b419a8a050882040c98a8355136a1984049862f00da372287bd0f712ce48ac511834313c22a84513917d132e04c49628a2924422894597c58b165d43de9158a2313c2494c87b8a28a4a7162c8be93a5132d48ae90a89e11542289c4b3917d132e49b49159252a4db2a8451383bb24a722ec5144cd98b2e155ca644aa18a02288489f8a2306b233644f0912f14522a844cb91712ab62722550ccd913c20d6400985d70b920ecc5508df107ee1f2c159827b039645de347916ba2d645da66cc35909ce0dac66c89970b3a05e467187c107820fea66cc36b227e288c1ac85db004205dc92994d9145249b44e482e1074e49bc66c8939080149be0668966a4db44fc51194d91452494c1ac925d87760fea929c7c10f9a28a4a6c8a22a4931cdc922c59d0292532291cc54124f9489e02281caa43b1cb4a92513d8a7618a489e520b824a4872901d5fb0a164b826c7d2571b1d47d60d886130fd92cae3148b2a907320e442c51df885612cc34991df261d47ae23c8586994b1cdc1a88ca490db040c43651d582661c9491892c724490b0627082c0a3970f546a6512d823e45342a98179266a44b28b1d02722c530960988c2497c304945f051b98a1a450245ec139274e22f28cfc7bd2b7946061d19313065a4922652c5570f92329287bc3bb13c53956230876c990b0e4c9074c098a7a1c24a1a4bab8686556a4fec1490e6e4c72456c3d32a8910e6456843882df05bc1c748b39d2a08247364897857647d2434c249071d219e64282f890c300ac4fe46818d3a1a0241bc01b00420534a64481b87760c923ffc7511b111fe608e92f08fef133c24647a78e66595c188446f8e6611ba335c06d24d9197e0bb87a68c730ef409446378576509a318d1cb280d17062fb86d30d1d04462f484430d76105c8e8863080e33024038868322ed043630881fd0cbd01c62e08111021a095412f86831baa3bb475d8ed90c12434c66081eb0452084c6b38ef11d1e184402884831dde1124ae788af116620943fb81d3060a3b3c1748e5902a2009c03845c18222043412a825f18121a0c8bb8eed1d760894869431b8a6a0c6cac345bb8c2218d4a5790cc89f7154c8ce441ba6e60c4220cc03701ca0274a1d8289085e4602088c10d04aa097c604868322ee3aec08882270452084c6b38ef11d1e06ce223802b103504463418c0922ee3754020810d04be095475d951318c23bc477b81111cb206cc76c82e31d9e03d476c803309de17bc77c83f508361064a3188668837111c2218d671dde0394165c6ed058906ce77b84ef0e8e0b2c21d84471ace03940d942cb806617bc20c886110d21a242dd88b30c6106ce77b87470122025402c805b2c92453474781fd1755044612f82551d76318477b95131de20bbc1748ed91d9e044421d84471ace039408e809482231d1c12f82551d7617bc08886890c7218c40fe860f1d1e0a0c77a41118df617bc202866b036622bc41b85c10596183c77582871de9043660486831cde04347518dd51d4a09ac74f8225237104363418c091cde47540888ea9021a10ec6048e6f03d63a941358e9f044e084c6b18e8700560144905441980661062088cc091cde18240888d631982106a088c4fb1d46302473790d303d6043421d81111d660bd41758e551d4a3a84013815104d603d474f82131d0e014490144fb981239bc8698225083504466048e6f21a604447438213083504462f68c091cde434c0f5810d087601440888e55004e054403887f9112e3a941358e9f04523ab43a390f6822317b46048e6f21a607ac086843b05d23a94750826b060a3a7c1148ead0e8e184431b92c2821b302473781111ac6106c8f581eb042608947438ea3244e3aa48cf80490c1210a427684fb05d63954750802702a203d408694cb0ffd489e20d8c091cde47ac1148ead04263a1c0888d6300a2089475181eb0056111c905cea50f1e3acc17a82eb1caa3a840a880f5240701c4a6587f2a3d73024737868323ab37548dccc61233f3acc3c78ea48223044420dce9f04d63a92088cc091cde1a0c66082270c0e18247598ea91baa039404a814f023a395420d803309de04420afc05902be02328c0c2852c2545fe0f9861100a652c28bcc6110cbf014c4e0421f843e197a889c0f52a1937568898ddb1baa) (q (ReplayFast.packedGroup 6 0x259e66b8087125a335c4b389b919ae24741b2814120b926e666b891d0026172463e81cb16c9259e1db891c869f0ef495e414d810e155c89f91cd1259021e043814d069e155c8e68906869f021c1a7859718fa528c48e434f810e165c63e8967069e05dc1ec836b2956020c1eb89b9238a265a4dcd4ab0f920e4c1ce85d70b921a24347904e932f1efc3e48a44930334d44a04087810e05344b88967069e49bc4e7813902ee0e741c9911d065626e4063894092cf021c0a6836b2c9625c43b5c5570b3a139c0bc85b10f7e338a1f2c32b055e0f921b3c58d28e90d3e2208087133605344aa834f133e006c00f80130042165c63e898307360f641b585d70ba2020c4d186b107ae1a4c77f434f8f9252aa043c44112ce021c1a74307873e27d2043c77b0b160c1c043839d02ee44cc4cb813924de275a043c3070026008400f801b010e268c44c916d24ca49bc4c143079afe04bc20684e70abe2b14399858b07261dec2c8840b0026008400f801b132e260c1cd80871132226c452884d02ba450c42e8797230e0fa41f3870506520cac3b589810f7a13ec1b3899f1332264c35c84e10a7210ac6f688890ade0c1c1ba40878b1603e42d38993095e021c48749978b160e4c3bd839d02ee450472489379022213c8a187538ea60dda1a7c967029a11044aa81770ef60e4c2c58cad12fa1ccc49b8899069e432c846895a926f03e449b85a6869f0f441a74967829a110447f858b089a1ccc280896b12ce226c8a192df132e25d24b3c0f9277a24de4b284af096a32344ba48ff86d621462eb85db2589113609e8d7e82a7135c646414d82a611045128a27073e0e4c3bd963d029a1cdc49b8a2906520cdc226817710a232a4add80cd058e238434989b903ae0c8c51d85010a42195451689670ed91136514833706521dec1c9963d029a0e7c3a2840311fe266c4c085452bf647c45bb8899113a229428a872b0e4e1c148b692712392217488087a313ea0fa44c98695133e0a9c22681d70caa2fca514c39f07261deca7083e722a2266c42d850b28cd24de273836b02a6165c2208ce302e2289451383930bae174449b8a29216a1ac4914899e945356ec34990b50a0228ba0a6c0130042007c00d814d13061c745e049378aae473485a858d121e24dc4a34a2787261dec4d1839d232e05dc06688111482450c2808a330b1a1e5c3418cef12a528962ed815306d6175c9624a2386a20adc940444d885612c491c815b089a17a419b92f6944304cc9c5926493fb0d444fe49f58efa1a4c3d14575866e53820a9c77b0726054c098839d232e05dc7248811019a213c8a183772a821404516858d0ea5054e2ba81532a82266a0a9c733029a15142c595fb1136450c8c387050692054c92587bd012e267a0a9c733029a102c2c585452bf6226c8a191870e0a349c4cc8349113a47242cd8013003653242ad89932c2a2604a54833700da36b42778152829b053c0098021003e006c0a68cd913ea260caea899a93eb0e4c1ce81772486033419689ce90af05dc9dc45758bae17244e4868f10ae550422085750e660f546a689c913ea23a48cd853f2bf625024fac58d012e042c4f092450ab6137a4f0c40b081e12224e4c733132d215e2208575065a5504aea858d0e66486442b9143012e28ec4cbc7bd232915d64cb965f132e15d45168d430e665754afd89cb11320524922910b07a605742ad85852a8a28340d68691096248024cbc5750e661ef43df8a2f145a350c1c995d52bf6272c452924510ba1d8c4fe89b711d70cdcaf745758aa2362a220c8eb145215d42209541144d259e3829608888323ac514857519a2259c22089f508160cec5118997144227848d089c90e4a361c9474a2191d628a45108574944733444b3844113ea0cec4758a290aea53844f08a218f0626d62cb92a691d715d46688967088227d44da8a231442289447088e711d645b4453885d230a4b0c4e48a270e6e155c9228997074a5172512c44113ea0e5c5118a210b1a4454a3a8709144e15d42ab8689144a1f242d84a238816361c2ba49b58aea33444b3844113ea102c19d8a27136a288438b8cf6936b33444b3844113ea15d419d8a270aae0cb44e48737248a265c19b89b5194a28942c69297126f0e4c6548edf02ee2384add86b928e915d66688967088227d42eb85db144615149398a292bf6226444e916d114e46144e48575144224dc4cb92c3144e1b04962c7892b814b0e19d8721177524de9398a29088227d4668896714461514afd889922da46144e483a519524f0c4f08a2705a60d241e195c929ba0e144da8277072e0cdc1548ffc8aeb49cc5148cd112ce11044fa8a230aea265c1d293c30a02289a2bac44113ea15d49398a2919a2259c51185452bf622648b691851392162c0a492c3144e53444f09237019e24da961c5510e6e5322939ca2324e6278495dc7830b364a9e0bf9362a53f1e0c87b527399a2259c22089f524e6265caea91a1139149ce6688967088227d40bb839d019949b60bf83d699a349b44e48cd1132e49cc51493332806278294bd5c913c149b6936921514453346939926d144615642cb813d29924a5c4e4873719a14a5e939926d1446156409e85970602592cac0528f944249f65dd870911a249d68a19608a4e749b40418a22a4db49b4513840b1932288422089f50e12) (ReplayFast.packedGroup 6 0xd540498d6f28461c24b1247f1872a3bda3d7c089010e1ebc1db89e28f5f0dac01085db05c21fc2052c0a50f5e215e69a890e8f5f029404482bb28b623fa1d4cfe31f92098c7a3420d9fba3f0c1318f40814b02241b584e7014a165c1069425112d08360438089014a256c22085d70bb617442e4899f13321c6c38488c1132655fc31490830f8e1ac44d186932101029622080a51336267c064c4b50a8654ca052c089014a23fc1e0955d010e17242e8865d011223fc06491b70816004c00d820d011a50fc26f89e0841b351404440c98bae172434740a5ac8602260648089014a23044a041df896a251a052c0b7075102260ef8089014a03241c9877b08165844895889b0e0a1c248a184d725be28ba052c0890192077c1068d3506d6102c3bd839322561c1438484d70149083669a80c90f5e08344a047af81924cec64789408dc3167409e92bf07aa5602106d0b90419135e2a7919c841b102c009840d0036155446384d70419077e043808903be28f422080c90dc225dc1b68a31211622648659197134245b43d78a470efa459c4ea83cf1a9a25323d7c0870112077c51e844101921b844bb836d1462422c44c90cb232e2684aea91a113a91b861b68a310aba1b845218c8f12991b8651e840f09ce103425a93bd113245b41838a471936275416089a102f204f43d792be85830e6c42b41df810e032485c894c8193077c04386e1011211043ed80c9058226b44b249c3a4b6525a4d6c5db0b92077c04380890dc21f6c064871b2afe26b46598ced145926b6220808701121b840ef87db01920b0425a952d2a650b065098a43147628bc25893bd0e1249d444d40c9810e110420582c11426290c51d84b10726162ca4b8899113645b48a18f53230e291438284fb12ea581caea80c9133e042cb1989ba8583021c22082c112cb28f450b84b525da525a160c0872afe102c3bd83930256141438282c1225632ca160c39120cd077e2cb836b09ce077c160889782f2338a160c1df0dc2022404382c1133e290c5228f5311ee448c9a089752946251a160c1df0112021c22082c1148e268418388f722464d044bb94a312990b062eb86e10ba2077c35880872afe11041608993134612cc314869320f6134c48742c18112175c37085d103be1ac4043957f058201dc22086291e321a4c4a942c1943e3d4c47b912326822594a51893083bf022404381df0106259450b854b12b62834ac487092c12264c47391a1114e56a44e341df8dc202240ef840b081e02dc67241df888210ac04180870b22225c8f0895b07aa4224290812f0b62241c4a6894703be247431482c0912f020c04389c28dc3022404386e11a6a26b444b80831387241c4a69589121d225e3e18896935b021c2ed836b0bae1e24ae0895b09a259444d68977001625524d6c391129a581c4d18999073e207a370c0890dc228440438a1707261dec205912b0e0a1c248aa8a0c9313102c8aa89ca930305240d546e181121b844c0408587a21cfc15b80848dc30e441b585d7003e093437049618dda1b8c4f046e1888212c403889611de61b84777496180e23c5475a8f230dca121476588d784a6378a437cfe52026095483544d981761592106c08d08c902264968089010e08344fb8989145226b44ff844128461f0c4fd84d91e7a18ac4f989c30a8e12cc51f88d710de113c03694a312c12626043898913fd083604389ff041a262647f8988841b021c4ff8543011226b42208a2713f612d4514858b0b4622744538c2b041928a64c5807713fd289e3598c1e86db153c6c5420da342270a044c92d0112031c4b04089925a307c04389ff0112289c4e1820d13164e1c918420d810e27fc51389c3066a04cc392836b0042176c17080890d66152c49684410b220834abf89f3085628a49c78d371a160db46914a2987320f5465c8a00841b1acc04389ff088213644fb84b50b160832513c92d010e27fc8f08988811324b404389ff0816189c31489f30112133c23349b987a657f24c4c0771315256e2a68d8a918f102c206855509ae48ba44bd4730b610d8e2ad836327351b2e8be8ad086e31a4c828414d9dd60dc476840879372021c66b8953029a1b2c483844112821514a0f894707ff12d4a9943a98816103c6644087810e0dac1d483ff13161e6c009801b131216742b6c4e719c50ffe3658087075225840a688c713ed0ea64ad83a919ae24748be890e8753256c1ff8a271452243c1d487cb06b2225a1d4c95b07fe289c514890f077a37c405d83a90f3611042eb85d10d62251c25a86930ada41dc28081de94530ea439685450efa110469a8d45133e162ca224a2792b605344a08d451335256e1ff81770262256c969814d118e273a4adc34d07fe0534463950312810ffe3cd86cb0bae174448382b907fe1ac43e58d4512aa4ccc9ca895a87ff1b2c1ff895b266635144aa43ff85721b2c220834d076e289c34989750f960ffa513c6cb1e7a25541d5814d12e20edc3be87a320ee23c43e5914325be25d2512c7330f8250724b3cca11bc91b2e4dc89670d9604741b2836b0042176c18082e102ca542417b46cb93720d941b580210bb6259c18082e119ae157c00985d7003e17442e4801b19d21b2c35896490a6604f43b680df23e6047417b89390396175c00f82171cc11b2e3e586cb2aed26e666b80871259)))) (q (q (ReplayFast.packedGroup 6 0x1102190c08901f2022c09e897113ee0cec05f8149078a48dc1908103226a11060958a2c86430c846c5851f05a60e14146832686431d1400985db0b921c6c16995c903960bf209ec0bf22ae02fc0c2808b01121d14220813d0a42135c2d889b51b1616bc3b98783095e1f4ca1b92110176040c2818515064225f443f896a8a2b275c43f89ca8643152c392833527ee28cc349832128be10ac46081528a0754a40858897145e25d419a858d2685135e09e85210e3d04f68de80be811702fc8dd80bf01f2022404389e7011617440448745027a16742ac94c90bb657943a141df90ea23cc8ef40f9817e03e4b21808703be351449244038e4a04cc444436d85d20bac28241dfa3a614846c583b328824a848ab836d0036004c047859f01121d1422085d10b92135c15982bb0502198420188ff09be077c0e58dc289af004c00d808f0e8a17442e483f706aa07a43308403039622a2201c9b7134e4f144ac436d88060614a52836d0e0a102c26b836d01121366384802c86db0db426c8cd700591366044854325961136081943088070224043895f06da27948be93c5137d03e605f80890a86021c220840b081a100c4ed80f912be0cec22684d900d6162c2d2889d0a2a1c142b289e50a9e11a42818627169d1596201808713b6257c04487090a2b02242a180870b16169444e88a72b5256b44df8721234227ba26cc58b0676150c20585a50bb2227408188a72392444441089e50a2a2eea226c95f13be12c4a4b889d2392229c44c85430b22102c22689bf0292468484490b313de0e6426c444da44a48c48ea8447194503e604380bf0806276c04485430882102c09e817919324afc85989e5073202ec2c4844d13be03e42b2889d13de229c7d189bd137d113605f855d01121d148f086e088070224220929f0806113450087210eea162c2a18d8b0a9e27cc25893e9073215aa226c403253e02242208d8b0a9e0f246a689531262162c16684b1133a0e8c48a95c91239100e201876b089a0f246a6802c889b43dc3b9844c8ed70f242b5cd4d1259113604487090b161c842a185a5059a44ac44e83db16a5100e044929f1402231c87b8773246a02220d0c7750e1248d20a9c709141902fe42b8441017e266c4cf84b50112150c04389872576268c2c59411264d02fe4ad80bf13160224043898713321c242c685db0e8a172438d89b50ee61e0c4d1872102a62eec468914326a1054e0098021003e006c197833b130648244aa40bf810e261c044895b133248441da853d0206268c264872110fe0e649fa899f06523722044c089089a155c8e680bf0ed6243a05fc0bf089a02240a989d31259054e044913f089902fe2268089010e054c05f954113dd02fe0a98089089a02fc20181a112a61acc2eb85c90d1e33ba201c997242e42d4522415388061134044808702a642d44f44153811211344e98403089a022405f83a50b2e31f4009801b128e241c3e48153194a023c498891500da0f0c6e04403874a1104a8b8855181502fe044844d0aae02fc8e6891c834311344508088817f11343b58089010e02fc0d089ef0742165c273918511ee448c6718171258106862ab85970e661efca558836817f113404488a1011211342ab80bf239a254a05fd403230a23e442e88f7224623cc8e483a1027202242208403210e06842b58175017e268447d89070a0200b4196853f117a0fac9c6940702b610ac0fb87de934302244e9844c91734aec520444d889a25923b5c44d117226843b580890aae49240438441124a24745eb8953135a42d44a349ada30a23d446186930b5e12bcaf949a18ed602244d0913f1259268622688b992821dae04488b925421daa45cc087089a4a844f347f1a392501a3f5c3cd1a991f3e28994be8f5f1424a6f46b1866e4eea227c7330f7a5632226c08919ae113431684410f9e243c227891d0f5e1ac2227c92d24de0f0c496890f0fd6113c946893112a612c41d28efb1e061bb41a483de8fd7162c48394471132251ca8b86b08f9f335c226890f0c5a110489789530f5e24741a6955a8f5f162c20583ad23ae23dc8cd941b01f2241c498844f1932077c9de87ea889b18b466b8441089a241c2a287af125a57ec44c916d225e254c3ba83b30d82247426993cb128d1ebe22689070a8a57ec44c916d0d8224748c286b1a576254a226c59d081611347ce8c7d12a624b448e872d074647c429c9253005918b666b80871249134e349872d0f3d113e2668c8c819318b422740a58e661ef4998408999ae2532043c089014a021c69a894c811311040528087011228f452184b50b1650a2044c089014a021c06487c728462532064c441010e02940648a431182285c25985d70ba2291c35886931e22134c4a640c98112029404387cf23de2532052c0890192210c4b280a501921ebc0bb87f11342162c45c897d0c36275a4d0c36b0042176c17080890bae007c3e289a10732093476b49a1a3fa02223f8c0a5019202249ed858b117234d44a940c98f5e02940bb8089010e1fc40648a3b12ea03341d3810b128e25de15c89d88193110406487f112cb335c4a048ff91fe18a431789ba91ff284c31589b08fe30224052808712b61ebc2ed85c90e361fc404987c7118e1c845e0870912d5231e3848a32912f1c24517409392b6176c2e4871b0026006c2d6957f2212) (ReplayFast.packedGroup 6 0xd243cc480d8262539a064c0c900da20344384bd7827e05b2434c67910d217825dfc34b222d2e5e2c0858307110c7e1db831e869b0d343e083bb177d02f61cf839301792e4e3458f7e9717447cad44b538bfa181c3b64b4f8f7a2f9a256c4ad010d2d2626695b48a2712d42894b318e661eea11dc23f296e08ea584c3a30a8a0f9cb1e856716612bce8f6853326612bb6382918695a32264afd4ac5a2a600b205ec7752c76162c2a28b772bf647c444c889b0e4e1cac8b691430f4651d42f6866901791d0e8b3832d24f1188631087431ede09d46f7474384e209cc71246219c5a3e141379060887310e4310874293eb0eac4fa40c98a9201b40644a6b836e06e4a3888a91221291e9498d78948b07cc7d04a419b7a3ddc10590669467278c0f681f11465289e5138a4104c609947144a419c264042513cf751eb209a46f94a1f9d663a0c1278ec8841b08345138257143d289e5138f6c86c30d849ad4a3f86aa547a516c1f9145928ee0288611285928ce6d082571b2528b62f994b89453147428f862491af235c80993551c29235e46b8fe504d2382a513c20d04a23d4250fcfdd049e4022509ca1304ae098c74f4a139ce209447374a119d4a093c75d4a0daa6e2834ad89012941b50341288f5a894b103420784a5010d221e4438a0d142209441358f4494233d5412f8f38941b221ca0782711c9928065008a0d1c1a09ac70f4a0d84ea09a48004a019ffa385c136903093ff0b64877463f8d4618fc37b49fb8c8217824fbc0a12c5527be0dd89da93cf279c7ae8fcd049e3ff24f3c9e71f7a098c79d49e784ae09447a549e59e523cac1288f2e93c7278c7c9824f1f35278e13182571f21276e354808716c527660f4805b18b9275e0508b3c93ab01c4771446d81a611b24e9c0711d5d273eae18586939705dc72f934c938f3c5c78484431e1d0b562e182d493830c1476849bd82fe0e2a356c6ad0e7a53ea459c9bd11663a324dec9bd1dc207bc73e49bd83e607f473949bb9dc205446b5498b85ee26140c78017169105360a6961f13160dbc75049b786ae0d5404a49b585a6078c18e470385b61c0a4d8c5af0b66155c3e9438f8f060e3a4d6c58d0eea0cec390870925122eea4d3c3e910aa216c4d1d16d2336480a4d0c2a915090cae4cd90c7066e0cac58048cd82ee0e7446683e6933f156c39987bd254526760a483cf01ad20861e688209337266c57690c715e5266e4cd8b7b066a2e5a4cdc32d218e2e1a3dac7bb0db61ed24ccc6031982120487090d3045211aa16ec2dd0e0519762fe82290cb9265e2ad8464932b1dfc3c0918f28a1262eb0f8ece853b06e40dd829c92eb18442f589c08e2725d46c445fb8aa217ec38987668c3705dc30d498990f21e42378c8850bf61bc24c3c7c7295517ee2fd85f92339004600880909307179433493470c6525f639985571f7217e43b749759f5a082c79740cf8292033c0d646c58792035a079c77d073e0f9c8a880f310b51afe35f86b90d8a34fa35fcd470d7e34f2327c35d0c9d25c646087d092d70c140854961906632424acc26d1a5111562bd84e521c211542464955837613a427386750c061782498c33f1096209a0fac1f5060a24563098802906320c441d911291ff148c28c8469090611aa45ec0af117923ee2f581f30c2218d2463c1f1035d22f62bf819291730bb40c948a18bfe43ca43dc87b198e097c65b487b84e2095c6754875990e054463148658c26530c429869a90af215c432887504d6095470148759c120944713486590ae09b412982691fc1215e42b88651bfe097c707486584ea09847df48579c223f1c12e900c90a313942c34837833e22622f7c8a7239249621bfc3eb22321e8a1bec37f06f912e62f7844510ca21ec25c4821830a4e823fcc58b0a86504498847dfa2da4c423d7c3a5262d0c662998318857f0fcc15f476b879a426a361c6c327b116462c685908d031e043404109855204222f7c5ef2c45007600f801c8b8319bc2e046e186ae1fe2361cc93010d1af667e80868d6f1e0c633466194d6478a316c53d1e25176619c8b088b2314f491e456b8b32499a00ec01d273d15962a08b8a8a2b1d046134503874a53b226bc1770b160e4c5c9444183ca0c9216fc78505bd0ebe811830d206d0c8635b810a827b1b0c09e86b90d7a3c5a09ecec50d6a3b0a07ccf251c7e125478a40bf8b8e4a62049d1ed0a6646b2045c6af1329022625a87ae810f022c31680870112024c05f95ff1282150c908810317d203e49e9896a81f3584444e91c92422040c2a18be90e8a176c2e492e9257643c4b1f83291312479c1d783fb12c21f4205fd4030c59024e3169403010e022431681970e8a26d43c185db0ba217244ad871b17561d0c2cb88370816103c2eb88430d1e12242d580931e4d022e045808700160222045c089010e01dc49640878112022c043813d12be152c07c89e7017e05e419089db067611047d1895b137e2794392916527e9110609e8851017d0c8605f808701f204f44f381790b3a139ca128ce2827b022c07c80bf011204f44b8832122fa474c4e785210e4a0cd46c58a2d102e50c405f4321827a03e405f8089011625c42a589f706760c844e787250882135c5168bbb119e45b48c288b889af102c28290f70e0a1e0cad491fb148111064b889cf0e4a27dc19d810327ee)) (q (ReplayFast.packedGroup 6 0x359258ecb1d1fc92d9e6b28ec3041639c2281c50316ce2f3a82acb57156d350e2728d4296af415453345038a062d5a85cd1431fc9426e14a94409657151c5954387870e4d025abcb571695423682c885919c1421e1d095a2833b1a241568c0b033a15a48e05083865e295a840d35d005941ee9208c0a960b0e9458249b5936a297283bcae500162cda830c39f2bc121a60988868a0bb408c016505587562a6a828c5930e5a4cb48c250238a7a1c24647c58d191d4026455899aa003422429085ae9fcb1634acd4d5fa5b616ba6adc58d28d935666af8d5b03e635627f1c0711ad93f86560806d14b9371e2c687090a7a371a41ed3c110791bc628f86f09fbf00f4231405d812a4a742ad805d08c53f7616d83889f9305e49364fbd8bee3ef206cc27b095a06ec13c80d892eb014c4ba4ea5a3f23a927ded1f91f793896293816a84b33dbc71282591fbd3f1e8a38dda822702cc08993609cc339847a68da10416402a7e1c5fd0432072c00680452bba53c2586c6690d3117ce2f98b0c9f7b53343d94fb980b2430a7d1c5510ab643827ced44b09bd3e4e141827f2c51197630e865c9a130c14684487590ea34427c8c0e5006e5462367c6cf20591ffe7e6903104b63d723a8c7510ffe3e823a8cf9103e21d447ae4f919af207bc6d54f7f888e17d27aacf7304b63f8a6dbcf551b6d3d6638782aa9b6f41542248db69eab110c2228db89e733ce48304f519af236ec12d8d969e273c4c82d4f479e8e3dbc6bc82111eb93d1e7a38207041236e27a3d02f041636aa7a2cfdb1ed2096c8274f2b85de0652389cf2b0e253ce67b7825b1fbd3cae79581f303fe35e2723ce4304b6391a795cf6f1b7207c47d64f2783e2108a789cfdd04b63db277fc44713e9114e0db845296c32fb45b04efba5ca42ca76bce751c6e3bc44fa8e8e835b4b940d64eb587061c041704d479a8e0902669c03b19a51d964778322814f029c031c0df0eca018a759d09f2b861eda757c51d0a3e3a9631293ac917b22f463a4e6f94fa29540368ab89c2719a4211476580be037a3acc1e31c250c6e30e87650eb1039e02d803701ce0c6a730ce611af2083c7b74e61840a080c6dc4e5f9cea23ee1338ef28beb17d401a841723a223ea726c37d139d39260dd86792b8538fe01b80e502bd38b61398e2a9bd717d401a81f100a211146f594ba9c5319d48d141af806a06ba713c001082d117e22189f488a7181c4ed41f783ee074218dc15f0122114c22f831a9c2705140114e1184ee3eba707c6b5298938264fa8fae9c07180c66047598eb2538a6ffd0571b7a3ebc0d990668d4b1a942274df3806e55426f2c1f11f5d378e098833b2b8d372619694e09a6f2a740368a7690730e8441c4b5585522a02434c17710d12c7638494fc960b0e7c5324ae19a6e2942325c64b15c229941cf8a7295c334dc570464b960a2d5458a83a500da192a582cd37163a0eac5824dc38bca45a26e0c5c5038536b62e390e29b2719f43c44bf580e23c7a5f7cbef0e122fd26c3c0711de535fe23980ad2c562e5a6a7ce171eba09647e647ed9de61fb473a4d4d9c2e3d7413990309a8f00dc9a44d43910a332269fc1f71e6d11063a084409a7b0eb49fc4d3794f201b45554d3587ea3be2429c2a9202509967fe82651eb920e6099833b10720f9a362c1850d891a6630981d110a61a62677c00f19dd144e34985129a4f3a340f88e729a4710ac5634d0b855a2b6a67ed1f510550f9661590bb07c9231615788c499df11d441e48c5867223149944ced97261222651c725065e30ce462874c981304cc41c44d7873a135a49cc357127111de25284768c9f1c543274bbf8f0e580a195c3d9065512e601584b890371cfc40d43198a4e0c624bec29124a908ee206823a87770eec5df47038f0a1c0a067c3cf019d228636a88a0803b1efc4be4015802a0072091c55302450aae350869d0d4a021c2f04237846e0aaa5b1c54b23a92c464b48c3295cf08dca4f4509896a142252bc58d18111e9e3de87a693f714b452b44038a96100a4fac5eb22fd14461d585108da306ec36849b580162922432d0f508d51c6633c8b632c09192e588839d15cd108e24a886485b30f4489840d7a5ca035a0c0c719084504b616c8180809704b40254387870e27d211dc5c90bb6328a119c2330476192c4fd44ad881a103c2564995932a47fa434c39d03390b7e1e18a7f05bd07760a581dd064505be33c816f0bc10b7e16f83c329ba26d40f2818905a653741e181b910d1048e091804a847b1d6c11e4ceb9e6a33a65f994fa8e870e8c3a140d7830a0f2406b4c5f8d4a317a06bc23301ad127e33c849e99cb1cd48e3867925e5338e19b959e99b31cdc1a4876c875f0ebc7d24cd180da353a664c6730d1d32e6043944e996f1aec7634c9b99360be2659d1c7296532961d183a516a1328e4ed840f27be021a3f6c2731bb51a5e34a86970fd901ce09f807302d92c261968b089937493c17b4c938d262f7211bc1b9036e08da647d40109e9087e2fb821e991b14fc438446d87aa321ca19808708d9321e1ea808b01ba14cc0d54c679cb23bb42778ef6984f309c8d64c638fb61ee2613c3cd0a664c32088c60f022122de1a487bd0ed218f432388b7236a4c6a60fd1452bf52fce3578087231d2fa604b924117292f9e0ed91b490e30cb493594068f33) (q (ReplayFast.packedGroup 6 0xd740e549d78bae172425f868e86230c44667456d92ce481c6f34311897e500c1af80870bae172434789e1095e102c64c855f29e6004c00d802113ae166463e8b8b0ada062c0b293731316542466183110fae346c1cc8941005a254c48e85390b1248725c5c5d70b921a3c0438c23107e021c2cc8c7d002604749a5898b19864262437c3972ac920fe4a382ad125920a68018ffb202e4074181868902151fa6920886f1f96097c80e44bf810e12fc354c6a909491cbe1d094d28e5302dc267809b23ca065223ac5431716584208ac115023a00549b894fe885b1c545a982fe862f0654a0a8f5883ef0f0c8c441b5a2ea57ea0d8c35107a2041e0eb90d90e7e0d1432782b508ea0b5c8984105807e11b2027c1b1036a0c3a013c04f020a009c2708133020e1fa43fe8829009e2104060872911120c5c21681f68e5320fc41487290e5e0b3c0fb830e927704ac2a98c9906ae333c3709459081605a449d93b08c7305e4a1080870c71488e1a483c324460f7a16fc34905a60be41e182df2aae2d4a92bc3c3088245627c8c1c71f21495644e88a71136450c44c916d2739494e15c83b72381493ea1980d31be1492e473805483072bac0d28149028a060a924c2ff2a1233627acc0b90225128638493f0846b1ef411a844f09423d62922c39310d1490e0f78faca47705241dc81aa9a5b46241698349247523362c5839311991aae1ae8733220253ec35585c7038e2b9a321c35d0c8521b6aeb957111e61c148e4886d1a59247e48f90ce81270f340494815885612c42a08131102a525a920c86f04a209ac7fa4fb788a2116429a4f49ac723edc7c6825f1e913ede12b82711fe937167db81f11b89390612f8e409ba33744138826f1bc137466e882751cfd48f6239848c910b0fd44429239a472098ca4752399ce209ac73f523584ea407272fcdd71bb6098c6e848859cbe2d5a23acbf308e919be2cd8d43110a1614337868ea3bf0bac8ef522f8cc602541015229a28e51fc7e3520784fa09ec25652038eea22da65cc2ed03b903460688cb8a3ff2a4c8ff8a6ca40312bc20e51ff95464ccc56b51fd8ace34f23f0ca7f0fc146be280802c8fc31d648d74107820e04143f051e5820647926c8cd9122b90f061e092bea3f70edc9914bd780fa54ea03cc07917ad47d617f80fb05f147be5258a87150a298445d8a7686630cf41988a96a3cf50ec1514dcb9f12410c1038dca82db1474298816c9b23047c2109415215934fe1d68cc496cf3bbc3638ef091c7238caed420396ce080c6b0820f1cf907b60f691e72bb234fa0f6d1e71b0607b46c851e79b5257647ad44f58a7e13d26b5c7210eea1c24a678bba84072d9c10282031ad5478e2a28131292a511a8efc2e9235547563888f34a3a700440b551d18686497289ec62926ea227218fc141063d004600b8010a26f1c9489e41218242059401d803905fd426e1d88359237e46240f2828f27ba0a3412484ad23193f0e0de81b71935189e31393889f231c5417f4e3f8c8e182a707c1bd24ad2abe5ae8aae9aff06f42e581b70bba1c6c17c4d3589ca481a1b6d0d306d92d5e69a8eba8127024c84d89f888eb0f1c89b431b960a2d5a110c4751afd039e11080e68447088c18d49838c1e260a14ec2bb053922ae19b88aa9be754247e14ce58bca383a284c6930a1102166068084843b08747c84cd3842e334a070c0e11be5301605b8c04846308c471f43198a5a0c6211dc5df047528ee2928ce4931748444c540c98a920322330c4ad0cc127960ff8a3a93071ad44c149e393c62792321c7030c861db2069c0dd010e034a3c3c787273147363a795691bcd47061fb83fd06b21f428deced91dd60c247474be7874a2f9a8dbc0711df91ebe1d287aea32b4bbc9324507815a364c2c341a387561dd42c681390e5a13842c981a30a0d463e33492f6a3171c241e946f78ea651d230fc61f0ded329e29c802c93470a1414d86f28ea723844d188e88ae7049c916453b8016316224cc177074a1dd43a941a3827213840bb853b0856145c2b988130932068a3efc7df11c12f9e1f487af90aa1ebc865916d0ad2159c65344c381a2130a3d8cb33018e2b4a250c35d0e2a4eda1bac7bd0e660d740cd865523161c549af8e050f622f9a09ac3750a1a04d425083d2a24714e4a6d51018e6633a43878ceaa00f1c141e949cb874e272a60fc5890d124a4484548b78b16307a1e9c58b07a521e63de83490e7e22dc92590068d5f448c35780868fdf21e496f43d38fde51220cdc7bd046906361e992be81e30e6c19783e681df002c53640cb857a02dc26a80ef01e2032c0cd818d024e44028bfc3d31301459615b8b48a26f0f4489b514587aa4cf48ca487990f2511a378c0711e450a7635383bf053a1f1435383bf279a1bc44ca46c3877e1b0c353829c8cdf19bc98c46af8d5e56ca89acfbb03e237321f1c39d07c543c6878802ca2670eac5274eaf86622a2a5f3cbe71d5d448e1e88994a2331c242c68bbb11c65122281cb170a05444e80394c10ec92fa68898be88867165c2195117825600b2889c58d005944463ba87a2a2131df41bb4433899610ca3a9c86919521444470884f0ea5440608b944ea1ef2c643e48b1aa1e3153484650ef91c2025a510c5931441438e76487471d85431e01690c3820621fa455c14f11560cc45e650bb82a2) (ReplayFast.packedGroup 6 0x4732067c17302f2033c569417382e62dd40bc92b315a505ce0858b11185a2ccc1968af1185a2ccc196813902e6316c396839729cd05ce6168b3d055205fc19683a1146a28e43c183cb07120b1ca2e832d02720e8442a8859219621048e48b2924fe0c3c189817502e61854029850b297a055cacb815a967b30b41b5832d074246041f58c5b18120f2c62c95610e6653ec1cb827d20092c4669d8ad280ff333c1af807e86cb04743708c6b027e0d940b28ccf006e1af2089c0b902252b9e667811d0fae04ec0c796492696161401b88e4948b24b43b64a439922290c128824f197d290e67a8257197528f67d48db5209206cc8264a3b93c2397c75d8e7121be28ea010c17f02f6008251dc2571d3d28c60c590fc945f375c1358de0942f3f8454249fb84be3f024f9c2f50c0e541c0b249eb81661d624f4c0ff070226124f0d2391de639d41338eba93bf19ec2eb43258e6e1fc4192401380264dda08ac01302290c5e009831685bf004c16f49bf8026495a0c1c013030526a60099090933b004c84b49958026364206bc01301ad1aae00986aa8fc3004c3f040d5802603524c9c013180d21e6009887886eb004c1ba46438026190a4c4c01322250a76009829c8867004c21940cb8026032a4b2c0131f79257e0098ea48227004c089475980261d624adc0131c911d96009876492a7004c77d41ad802606b24a6c0131965127e009849e928f004c676416f802605ba119c01304651c6600987189283004c51d479980261e6249dc013172524b600991c6924b004c4ce46c580261b1248ec0131c09243e00989948f4f004c3d349078026368a11bc013046d23be00992e48da3004c368407f802601fa237c01308dd239600989fa91bb004c58848db802657aa456c0132c2d225e00992948d6f004c35b483f80262b9a41bc0132241109600984249053004c47247f1802623ba061c013018504a600981288ca3004c32847ed80264ac235ec01326c11aa600988dc8d1f004c8c646798026456232dc01323f117be00991b48bc3004c85645df802619e22ebc0130bc1008e009802286c334c41f88d0e81cb1d1400992b302fa02dc0ca95ff17e20ae418891cd01960bbc3e8840081c7038c85940c786ae04740b280c701ca333a063c01306c2333c49d8d1b0dc201fc2eb80c70bb7547c86b45d785fe5674aa789f7110d031e06385c513ee526a063c0c72a21174613885d11b6207bc6c645d1840e07c47d245c98b923e1412b8fee8b9309c412f8f428b6b16d41048a448b6b3cbc0fe8f5c8a5b40bc9218f6e8777372c1dd8209041636ca1ddd2511ecd06261dd87d0815309c413a8de880bf004c296852700be062405480228b334c14558454fa13e1ccc3ed450d8abe1db2273c5250a5643f225fc0b3017212fa262c6c71cf912fe00992e5211112ee1099510894b12947bb8df504ea3e32252c4a51c5a41aa252c271094912b60558190894b09bc717440f808a00fc206cdd10fd90e3e0dd81bd02fe0e3a205c58b033a0ab4286810e87f31e0c6084311837606dc3a742ab8fe223ca082d453020a50c20a9c0271651023e1378f42810f52446c788db0395007e2a2813107420cb4a04815a80370e4c1e940138b9217440a9801f1b16153c25f865b07f2102c04391a919ce004c00d808f0a420aac188840d21663c747858d6f088e27cc0058992881b12fc1fc840b010e46a415585d70b921a3c41f8ecb04f61bc21fcc153003e256c1558087081a1f6c86487d485570aac0a9895b12c90aae1888153081632641fc854322aa4f4c38282ab12bd0fe6188854302a6362c29083f90816455438282ab113a229c847840f0bde147c9e989bf23f626a2207c1531b16153c1888543081645549e987050556277a1fcd6110623102c0a991550e0a007c4ad8a3d1b1614dc15593d313d50aae1ca83d282a7054c04382ab02a6175c2e4868f0d79054e66b894119ae12fc00f83110fa2175c2e4868f0bb6007c38d80870816174400d89e10976196c1fc908520f241fc20781531462285c27784471cd6373408e930a82a718a40a9440f803e225c52143f98d12251a188c5d70b9212fc347801f13c24aec25783110d12290c51789e9277a1dec1ca90b911350c462c5801f0622290c51789e9112e4ef43bd89888623007c4a6858b0a86168c44d914325be2492155c4c50d5108ee25e965080430d0c170401f99ae008400f80870b6a2502010c01f00420fe4155892d062208ec48742ab92a6007c01083f9010e176c2ef85c90f7a317c15587832c520e6449689252baa2d0c48e88ad121d0c462a283a52836308447b87a30d22129425684af017620dc2d440218622241a00fc5d70b921a3c1fc883f002617245c581cb06ba007c49683971b0d007e00985c903961af40438599081e139c010801f00362cf41be92072b924aec90887d705d220a25c5c5d70b921a3c41f916b0bae172434786bd0026008400f801b167a481c95d87d713af4074809856d84e23d6a1fcc3f9002617242b682b3039515b61fc856d13ae481c2e485d722ed275e043840b081a427436b92048adb102c009840f0bae172415981cb0ada1a3c372848a87f3275c0098021003e006c1fc8b3d21ad0fe61fc87c10816021c4eb909d227e0ec48e043f997160ec41fc4b8b93ae004c010801f0b92006c59e88870802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11060c9829104f60f7a0c9c6b309a242d4421824f03ca1c7c2aa8bf1012a1534290851d166e35fc220874f02fe064c677883d161e16041c5827f050a01a2220c0b3216a210c35984d1049e079459b817f0e3e15342d9818f08821b8c3ff8b111afe4bfc5874441a16a210c35984d1049e079459b817f0e3e14842cb888713ce1a34345847f078629fc2208836849f47a4a188d5f28a640042d9803f0da20a144f341e58e3e15542a684d1128e02e40f2916b038602b42e28bf683cb251c059884317e21c7c2aa8b3d012a1344ab481e51af2365c1278da10dc616ca0f2c947016655a438f8555216a210c5f88b3d0c3e0254570864b0f862b941548e611e9a521cac88a3303ca0f5a3e1c84317e21c7c2aa90b5167a187c04a87c2928f42d44218bf10e3e155459e861f012a15342688cef239a1dfc3e1c6e30dbe2904572477f891a02b44b3461f8e3e15542a6851f108642d426886a70f864f1cade87b306d216042c2877f107a52446bf80b905aa4db44a3461d8c3a187a4f3c3691622279a245d0d30922122ca42858327811ffe3ff8b8b1e7609c47ea4b8b84ae097c7b24b758706364a5a9c02d0f6258245544b3d872e2ce61ca8a9a966f07dc1b4425b90f63244694825b197d2cce6408cd513ea3492588c99b065640245884b2d817202840dd8b0b06d243d43f88463255a107c4ad90f89653336c66f878f19a92c666658cc70f1e32fa588c8ab21ed11de850801108ed2c3e093811700452c2e0a2836895cf35ec2da8ae70ba207fc1088f2c95e30b4c1b44ae78ba235ec6bb81fd1ae12b4e1698b9684cf2b9c1338ad31ae9099e133826b1af12b9e6d38d7d04c636ea572ca79149629845428a8710da5744ab84ad384e23682336c35f12990266336809904892b1e01583bc9523147c9b549df8a32389230cc61913bd296e1cb8ce294730b4c1a382f6946f1cdc2864a359d420c1475149fb8e021e224b2c7bd12391b4e36986dd12c90a7e068829e93cb1664217897792862aca4b9c65b29f5250e55884b5155923b67408e791c62358425c8e7a915b367c7cc8ff11efe3faa14fc1d7056a0a7a44bc6e30dbe498a37bc58b074a1bda40bc7731159153e2a7937c8fef1cb440647b18b1a44523d3c6a70f4d1bd6a82802c8dc31cac8c746cb8a86480a30ac6150d9640541288fe68d9709ac4fd4615a09e3f6c12a90048b2709340c281ac8a9334cc63d82691a0914ee37986f50caa1f52250d485039617f437944998dbe1b8c3b4443d8faa235a1dec5e90886183c8ee43618bd2111c4f2430f89be412a067c30f019e2b921a6c179097e0642187c30f16320e5c1878b19069a031452d80b7077a2cb41b0908b1136450c44c884d0b1605dc1ce877b09ae0ddc3cb82a704861a0c42b43bda18a296a1a6c30f1632065c1a68b392a8241da187ca5b17e20d3459c80c5087a2c3c1de810b074e1dec1ca8a5b016e27b40ca8b2d020634bc1878b36887b57fc52d43bd8686540c52d43ab96a61c5417c434d819e2b941a680c514b6162c9d28361abfe2c3a1a6c79b0b3e06c2189c11701a5033e4b9817928a650c42b980b3019d0b7e1a4873705a60bec17c804505bd06c606380c503622fc415542cb837a06dc08e835f05ed0aae4a1834d15b60c4c280802d1566155c4d885b124220aac08583490786572416583de8557040c52d853f05564612189cadb12862acc552877d07260c4c085834d2c7a296a1a6cae729550c4e189921514b50c4e5598adb0a0200b40e291e914dd07162c68393093106c606380c50fa6508c0d840e38b6216cc29080e328a506c63e98ab315b62b6409d872114b60cec56c8a9128ee068ea1888170059031e0628bf115b6031c0b48a5a818f031489f8ad91286031c86785af005a068c53786cb120e128455241a38e121dd48ad810b21da22ec55240c7818a230455f913f15b21c844a184bd158e10ac0b98a6f0346031c552817f2422040c21e802d2aba4fdc19e8a82818f152c1ca83ab1a3a031a0d1c54b076e0ec40858aa5271a0cd41ca836082e750c40d8945282d3047407280b9199d03960c78585032a1564370835711ca05a2063c7210b2603140988cf911e612f46918516818b2b4c06280c7021603941a6925281cb2b4c06280c712ee042a063cad3018e0e54aff8c0e818f07145ba80c5018e2ccc0728683180a57fc05b8c51181e026c56587f7082231142a4831318b23be43e08c5b034605ca189c0c5018e2ccc39283350b220c4a072c1c516ea0314aff80b7181e06543bd83a70206039462d830f18b23374189c9ed18a50c3e3e0953481cb03143cd91d701ca23c462c91430a0251d42c68c52838b351406241b1877a20a20b9c50118a5033e08b80d312a5031661680c516162ebc0678b7502e628dc0d881c5181e0e741c88575166601fc1628edf200a0f4462d41c582e606c41a48c2d018a2c2c1e1918921a253743eb8277072e404a0d8cc2d018a2c2c5d780cf16ea05cc62c833903622ccca7088ed181e434462d41b1985a03145d78c5906722c2c0678b7502e656641a382c51ffa400c1c887d921a2303a062c0cf16ea30b429d87b102e61cdc61695c9181e0e440678b7502ee0e740eb8345028a28dc4349197054e204440c8ad3109e23e40d88c5b0e1a1df488482c70f46090c0ee8691053e225c06880c5038a) (ReplayFast.packedGroup 6 0xaec4de8485090e2dd40338997043e0afc5be80cf150601b455f4b7d96fa095c74086bb1cf52df675886bb1d5526f6159827729ea040c5ab951f1622341c4f3868305720aec1f983f50256121c5ba8dad0f5a524424289bd08ce1dccb128cdd142d2dd65ab803f13d706e44f54b5784ee0acc9148b3795ce0652588c27705660fd459b855d16ae48a46f98b1096af0fd459b90ab0372044a59bc27723e6380c10e92289617044c5854b11a1a6380c6584ae78c06489a49cd23b0356051c0f4462d8416365215fd1251d5a377c12b951f1cf909660dc804113d505a67e9902f04ba095c70e951f1ec5040605988c117e206ec08090df04f612141598277242259442d780950a3a14840348b0e82030acc0b4810104b22fc413b827b118206ec1fa80b30172025415f87f1295a14942978b1100d2178215fcbf1118202540dd80b30172262c0c58b0f2b962c4212cc7c717e2012c13b83f303760d341fa88c10b3e031c3b985850f86063c15f81032c3205a43a28663012a55645738b8905f21c1412c858d0c5904061f981bb069a0fd4460804b0b3e1f1c0638bf10e8a165c15982770cc604042a68979123e433c04a818b08f2120c5738851233a1dcc3e18705057e3b8412cc745168a18a49418b7d22b62e8a080c27d07ea2304025859f0f8e031c5f887450cc609ec13b8259166e063c58881030f860afc17c87450cc61c1449c809523062b9c5c4874d1dc223440808b9c966f05fc0c58b36962306ec05980b91182165c0c7858723d60884b2885af01f6025428e8521049d096668a8d170d6a344a054c0a91a99023e12c808f04ba2c425a9cf3b1c0209bc7e64b37aa92070a58dcff320d2095c7c54b1184ae37ba585c5e1032117262e48f388973387c7108dcf1c32355c25c8e1a815302a470f826f1ec92bc612f8e2e95cb380412b8de895a748a41ad840c955f09e41fd4a9184ee2b9a047c08f1c0d29fe12f8f28948b095c7f44a3d947a097c12b8f78947b3cfc1388fe6946700dc01f816493ff404c91a8e1491db23b473f49f3a2d6451c51d86e312b9279e6b182571ac126b61d183eb10aa216c8b6919b2826459a318c5450c624f3a4d1cef91e4609c4742499b8e0a201a4a3c3370cd525061cd84d09157248c486891b293a24d20eaccfd03a915c609883a507d6483442a88590ae245b48e48fab0f410ef635d83bc8fef0cb43fb432594fe0c92433ce0f1489210e0f58aae907b2d5c76c436180560d8241cc2f113e5039608e80e4901b0f0c69648018b1a35aa361c2bb0d851f0e3808b748c3306ec30c476586ba3e42295c1bd0dfe175a11bc9ff046d06761cb819c896714ac4a040c9896603223acce0f10cd1b460dc87588c933ecc2338649106d19e61cb915089a30e4c77544c9872e26b20c9c4c920460f6ca0240e9a76200b2025c4d1216a57dc025884317e22ad455b86d12bee210c0258bf1156e42d455a80e9029e064c5338679005a153445d8c2515361c76ae48a8a8cf3210c0258bf114ce57dc55b90b5156a1dd4074814f03261c248ad8a8b2b920c4eadb8a66838b0d1476c404b97e242d426887c31292012ca188d5f28a600fc189404b8cf242d43e18775072e2524074814f032629c4b1e8a97068a200455381c517821c34016871d058e075c2a6804b025600543b2480181d2053cae481928f8719e4074814f03260cec39087c3072e20343ba920f229e2994ae48a628f8719e426886d1a86240048678103073213240164679abee42d407484d115ba0cec1cb86792862433c081802d0e12583c9fb88812816239c8ab8b528cf303a40a7819301d257dc85a8add072e29cc19d94e1155220e4ae48a9881d31344b288bf1216a57dc421867909a2297c52e8193072e1b44074871f8e0a1c2499f802c8da350c4867810320b903a61cb877514ba29241d295d70fba44e407488f10ad2293442791430f26572412a8377149d19e6268965117e2294230ad009065618544cd461f9922187c128825f19fd187e67a82551a5118564558b1a8a2b1284244868d21be19e4169851489432b4c056438b8e9e1b8c4b34273a98e22ba03dc07b2642008a133c5dd1001093e034802283cb3d7481a86e90dc63d1c81790310b6a09cc6838e168327134485a88430e3e15545f880950326153487092fd03ca147c24580b92a3e544c24494430b06093cadc90010fc2099c1c5844198da48421c5cb3d0a0628f2133c4d120021c7c28f95b90a9a15540c990e10916547c24485832886544c05c90b510862fc404a92fd03ca1acc133827705060e2c3778b3d0a062c44814426789420a3c1c585030c29093e2a6855521c21344245951f2a2602e497e81b70a4214744d1824f00d20a5c13f84a0849f2c3c35e41e5836e148428e8b0b06d20b8c24580b92a3e544c011875900d2268c54841938e3e15342aa85210a3e210c85a84d10d66093c0f2817f032606ec123826706d22bc41e18b97064e20f405c875884cf1acc26890b51086093c0f28193048e06ec38f851d0aaa2fc404a85210882099c5709211161e01a413b828b07bd099e290851d2422091c0dd817f024e045c587806904ee0a2c0f3826712761e147ee444189a242d4421871f17e21474359824f03ca05fc0c982490376155404a851f0b2e0a54146827b08822b84133868d24ee11fc2d98cbd106d)) (q (ReplayFast.packedGroup 6 0xfcc1fa87c70f9a031c34484af219e00b404b858d150a2a1cae8853d0eea03b43c886bb0fbd025e867802d0b1a0cc41b6862b0e1220043a588d10c76450cb07809702064844554436d8b5e15542ac86631fc2210c04a8dae86630db42d7855921b20cc452e436da19e00b42c6862b0a7a1c2419e80ed2ca2297a186c4b7150106be7dc929c81b710d406d84a680070acc00181af03fb180c18f41af861a000c01d83f511660db40fe86010bc609f413d81af090a0dbe0c8927702fa55a20d7cf111c7239ec74981af1e090db600182bb21b607f4001430d80060acc2fb830d063e07f6914848503f90c7e10f81ca861b000c15d8e2884230acc15d8561236107f67558eef04ae39ea0e7c11d2b3903ee3e68561220d000e07d800300760fcc1fa81ce83ab3ee404640c78b3e1f1c06341cf8566434c0db82bb063e54446308c7f0b8a178c110807104fa02840e18bab24220ba4587804d039e3a3476d8edd1dc23b9c7668ee50c22101418686fb0cd207520e7d0d3039e3bc474a8f071e323b4c78d8211080a19a430986fb03a9073e0fe8e8f039e3a6435a810a863f434c56542bf857e3b8a181c24d0b8a1754043422184423b8a15fced904ea37620fdcee31d2e07ec6b642219d2e07f478b421f808a01040ca4003856603ec00181e385ea31840ca400387ea0acc07d800300760aec1f981e3081e0ba40e5831d0bfa087c8de8211075e1e3c77342118422073a10fcb8702161a2488d4211861227020f1d0d305f6078c7718efd1de63c2474b8f211cba0c2427790d3072a45545c08bab171d07a68aa90be83c7434c344836d1752319c1ca92111721000e3a280fb00760fcc1fa82a707b2000c6c3883d1d1e46f413e827b067e3bd471b94e5108d000e3a2800313aa3b8c746827d04f609d47728e351bb2014c63f8ee10d6a370a001c2b30006073c18483051da23bf4175878f1e01073e7488e97060601c413a8e8b1ba6544417481018b8a48440e140038e8a0acc1ec833f108e209486e80031d2e09d46e98c610f1e3a6a001c1cd1006000c02985b90c2604044e9824506de46da080c27d04f638f207dc03b07e60fd41ec916b04fa09ec07d8745041204040e781e31cee3a047188e6d061224c4a6141e387b209c477e81e91d2d073e01d83f307ea0f6474791bd039e39d2080c3f5041200ec08083f5007622cc12c840d05660ae4230809501f645ac0dd82b305720fd4519855f042204749bf40fb81f61032080c7510ba2062207dd16b020209ec13e803b05660ae415d80b903c603ec10f80911f3a096210fc43b04b2120cab7821f1cfe38ec78f8f091d2e3c5c2f481ae843f087c7408e311cda39f4a6194af19c9087e1388ef11d1e3bd471b86b513e903ee8b5827b020209f401d82b905761d8407d8221043e0964241955f1f39096673d8f0f04e23bba110c03b22d606ec13d80a10172093c08082b90566078c3b080fb04fa0aec2f08221043a273a127c5270a4613ac127422188f23c34541421f8a3a148403440fb8172028413d81bb00760acc15d86632ae6070c908821f043a11f4110847901f6008c87a943d28a9087e29384eb28aa008a10ec17f27fe161a104ce731dc609c476c41e380760acc15d83f503c608242da852d2ade1b3a104c3f505760acc01d81e3041239cc138903d1f4a55bc0f9958284130fd415d82b30076078c10488b32ade39ea104c271041207bcac1956f1f6908468558b0a83c71d442e88e73031339b40fd8d60820345ac15d87c7031204040f141e98612073e0e7833e820316ac15d87c70b3e031c3e6827d05662304a7986650d1204045da95631749040615987c70576167c06382b916ba040431041e38b3e031c3448f0e83131f3401d82b305760fd445988c10cc505b651e8f4480cb3914723827100c90486789812104be09c47a041219fda095c7c0403b83c609dc8b5828303d228941f9803b03c60a0413b82b305720aec1fa90d30cba084441c81210396170c0b6821d29d6157420a82e9031105b6140828302da31746589353296a137ca214211a1a6334c6c38bf5236e274c7f180711c763c241b7821e83d300ec0f18281050609dc15982b905760fcc1fa81e921a61f441088cd31b0e2fd48db89d31fc637540388e3b1e120dbc63f821f9e2e02644168860842320e42af81211be6072c51b850d0b8627620f4c1e304ee45aa072cd7304be35f2032ce411c8900ee0f1827722d60acc15d87cd1182198c14192d707ea0fcc0f187c70076167c063828104ee0ae48698df1159612ec63082590b86171c0f4806501ca08440388f168423198c5a291b71fc627540388e3b1e421e340cc912704221d1c5618d3d170d039633185970ac616ac21c86891a5100ee13b82b90076259c683803701c900ee669803b01c9087610e95190076259a0c4c31f031100e60ca80390321078e13b821f03c6380c9144039807217820f1c2bb0ac2078c10f828104ee06e415982b905760fcc1fa89391dd63f1c76c8d670c06072c5738dad001a39640b281e902a22eac4c98a492266297a10fc2b32a3e078c14182bb07ea327c76c8ef5193a39d424284871dde3bb410f8ef122061d6c8d1867114620bfa10fc03504120ef20f1c3f505662d5ca8f821f037202e435e9211002e078c4c2421f84ee0acc5ab951f1622341c4f382830572) (q (ReplayFast.packedGroup 6 0x2664114822711fe13a42918525041a324413d827d049e189412585d6841b0874694826118e908061088045009206dc2bd84eb06420834100823f08ae01f424680a100450806022820d06420c24108804909ca18240db857f09d2149422d82eb0cb2195c30c821308aa340c15c8201014216b41ca8397049e1f4c14886b717dd0c861088221808a121c2918525041a0d0c419822112a90c2610880450c1206dc27485230a4a0c841068309068620cc49d89ef0c490c260228309064208341988527215e012430481b709d213ac28c8265090602840118bd700fa0bac32b86191a0608043c78cff191231a435f8151019d0c8602284e50c1213a429185250a3226646608229000623fc1b18ef90e360c8a184c04509ca1824291851905ea0ba419089990612330400188ff1df20c8e191878f1a950c8e63c82751a910c862928045042201240db857b09d213ac291820d042608fc22b807d0046028424688331276088631286d50a91084e02283310a4a149c10882e906460bd432b83431a062ca410986890f1e34240854213864a33fa108c0450a4614641098219042e23fc235848104ca088417a821118ed0bae02284e508b60bc430484e905ea434c1a182eb0cae08a4106861904020d5c1908cfe86af09ac19242658442099445e43438a46139428c80451332434c106864512a90836648861f090e0832198ccf31a2209ac19884871a290cc6688826918e50c9602290d3054e012430481b709d213ac29285191a2a343430f822118ee120c050802303ba2f5c32b82190c32336c35f896a864301148698683009218240db84e909d6149428c861f044231c424180a119f6008c0ee8bd70cae086430c8c6f06423402186c11d0c290c262fe875884cb31dc1358c70844308844ac8cf4844309a413a8cfe843b097c12e8c76842331d43c78c788403277c6948cf510ea34ac35c80ce808b01142bf818e808b0bbc02282010996133426781b70af61464108848f01662c3c10e822104ca5424a8982190cb2093c15c829107ed0ae63ed8d4b1a6609ac68242658a32080426784cd05de15ec108848f036e02cc58782e9023a0bd410e8221008a132c27585230a4a149c23495530eda262418195672856094e30a8684844331fcaa982c500062aba10ec57b091e080426684cf0a32324430f8c7f2aa60b140018d3304be32aa108c2e905de0bd410081b709d2148c28c8603090a2b9c10884690ca21d6433a820d192108461008485099a380c4b0820d841a31d41288c70841b09741298cf48403148c28c84652a12118a0f7c1ef04ba2d4a0fcc1111ed5078617a8194829b0534132826f04d23d2a0a6ce0d1c2e098c6f440fb999a098c68240af9d063b241318ef680c717342e1806280c3000c8b5874f029a121c64c80b7029a03ec057916b000601843e586dd0f8a22849e9874f090e174c2e785cd14862f143c48a3109fe02e435e851d0a3e27cc31281f903c247ba0a6d16b015e1b743e587c500c217fc0018a430e9e2f1438d85dd0dfa1bfc05b8a312b3a0fc41ab835501721af41c291ef03f227ca07dc00322d602bc36e80610e9e02dc09585ff0d1614ac887871105ee24ec4db8a6a815f000c3a780b700061d3c8b58061090a083424392f50ce215844508a43178a28c407d814d0f5a3e1c88784ff0fa2424c28f8fc50f7602bc1f882011a8e2a0a0a6d16b00c2000c3a792f50ce2290c5e28a3106b202e41fb83b7131503ee001874f090e48ac1b287ac815f1b1c35d80fa80c3000c057916b0e9e01845218bc507ee0bfc51885850f523324ab6837b05f103ee1d4900f04ae3d5a057c35506520184001874f22d6121410680af018e03ec7e286c71ce23a7c12b883c815f000c3a7916b0422121410680b308fe121c50f835906aa0fc403080af14862f1410e8a3b0442062c1728673029a468c4908fc5161e1b1c0fc81e8844345ac030818f05fa36b401040618f8a000c521874f178a45ac03083f705fe0be40c58a310ce60dec4fd406187e245ac36e87cb0daa1f1410880030d160d5c1aa834304420bf40c780210b9e01820fccfc5040607e402d89e284431d3c0598a43178a0b9451883850f12177458791ef29de080a108c003016e1d3a103c6e322d507ee6558c8b04e232720f7cae51c2d062681882611c2d03b66c68d8904be361204ec0330779025e35d8ac680c71544433403b9dfa09d46ee400387e60acc00184af013a062401d90d30922510ca8885c50912070c2c184408077025c15d806301da042c01d83f507e602740c4840d014206ec05c83250fe2206c3e840ed87ea0624104803b05760ae41598063150603b41f991bd04e239dc1848e6c8313027415d82b90566018c541803b07ea19d48d181ee813b0aec15c82b300c62a0c01d83f307ea01c407681ef013a48a40c484190b820a920c4c75113ce349c103818880c71a24031409d856607f2031c3f505720acc01d8003012e018c04e80ed042207be0fe88b2813b0c3453d406385720acc001809728c2018c53e84b51501018e1fa82b30076000c25780ed00c622cc8698e0308cd018e15d85610572000c01d82b307e60fd488385c123461d5433a8671054a07f42ad9461095e48a4a7b8419090e02744cb8523146250c403140ed9dc63a5c11081fb03de542473f4097800600ec15982b90576) (ReplayFast.packedGroup 6 0x2a5a00ec3d90b3e1e6c00e87d5018204640cccaa7025f0e4c77c41198b16030416694d107324afc52740c1803a48dc1e296470f360f642cf87d52312572413d839710a6292a00ec6c10e8a0c042c58775000a592c527890107260e7c079850116ee1d4c4d3802d0e0e1c2c9a28539211647c444c872b22da1e8c334889110920aa41a040078732493a002c0c112960014003800997c200b2003c0c11296001c4a88005023200742c7840509c610242c485390012248c0bb877d111a222c43e88f109e64994081914912350026004892b000a007429c80c11296001c4a8811909c6101c9c688bf12350306004892b000e25440028119003a163c2718409018200b42c4812f06960664aad8922833305dc3be888f19f104be00e800712a2150c08c84e3080e4e3448d40c1800e2544390801d0a86002449580050232163c2718407243e246c09c87e511ee51ec93289228013007400389510232001420280091296140401685890a72422c9eb93a51136246c491863b17664822004c00b0231001e00280072806248a003c119000e24ac00e84e3081205dc2c7858b27221dec44c888b2bf620448dc4007800a23f42378007124600744a585430232138c204858b27222b42003d515000b001c48d800512a2007408c89050a8a163c27184072bf6186c44c89230806252c897892b072e4fb2003c00512a2007408c89050a8a138c204858b2bf622649c88224800b007448281df126a04bc05d80052386428c4a28565125d001648281df000e001409780c10ff620bc3fe883b017624d408c801d27fa246c3cd858f0b7e16f400484e30812226444d8ca912460b4412283c30b161dd444581990f4a1a440bf856b1da21f0c753412f823200749fe891b11fa138c203812f04221c844a582131132067c654892b2136248a109d3cf0039084609885450b1e1f9444488f711321e7c2b39446825f046400e85450b1e138c203812f15a1077e08c8131003a1514203858f09c6077c4448721129632a449190cb042202ec9fe891b080a084c3ce86910d26234c93f89450ad2578c4898cd1125e45cc358892a83bf00742a2889903be16a4258892e8427046400e93fd123604c42a2858f09c6101c204815d204e222424d892b0e4212d44a593bf1289084600e81190a8a163c27184070812205449781df02ba04bc25141df823204c400e854511fa201444c908b0b524804016412f8262432c444879d27a1046600e84e3080e102448681df126a084c495858b023225443ba934f128a04bc4918211120a15149e790511132226c452891b02ba450c42e923701765284251892f0d220e5c52d934512261a0c8b24211825e248c8dd890c825f084409789048423084c4958393023225441cf8775003a24342a28b092c7606d448d894b066e27f4489412f82322544109892b121a0844b25894a8233243408c965312090466109892b03be24d4486801d080e10249e7889902ba04644a284b50936127434880bb184e26e449195d512350466109892b003a4f3c44e91c91136450c31d889902ba15142c581df126a243447e8405080e102410e80bb093a5284257892f04421c1493d9187005a248c20e910f084204bc08c86c484430074202899f09fa252c854802c843b084c495801d279e2264486821d124657548bf891a843b00742c784e3080e029491b894b0806246a109c21d12462434109894b003a077c49a8179044225441e087c1120a45142a283ff1289088600e917d1236138c2039643120a1514510421d921a23f44834213803a45f448d81790b1e23f42718407069e18e4482802d0806233c923421182f23d4c478914300aa457401641df921a05e40ef94211255077e4868c8712a2124c486801d09c6101c61789050a8a077c828839f1155077e00e8c2f120a15144a894392bce246a00ec8fd127e077c108894b0426251400e890d28a650c4414954113620e644a884af0eea087425e8934803b084c4a2893f03be24ac00e89510eea0e941108935043a12bc11342218426251449f81df125600744a883a50442089eb28890502620672110c4bd127d087620384090d264bac24d401d83be24ac108894b127e23f404187bf120a202449194e106520cb400e86af1235084e025893e8423084c4a88211120a152c0ef892b080a0884392891b043a00b42c6870909e222044739609044b4344491422183be24ac1088905067610142c8802d043b0874a93890c843b077c005892a8427077c4958211120a0cec3a2893f080a1e6c02587210fa61644a3b802c84231d140ef893f041b012c09d41df927e083448d81df12a21f1c8e841dfa27e252c460892f0a8e012c4a2917d121a165427184070e42084448281310a2e23cc0ef932b12da24d2108c979218e3cc2106c93f080a138c203913f1296012c4a2820d005a14f41088951284a261c3e3890d120a16b42d98595080624bc257886b2465084649f913f12960834016853d09c6101c108938d1219084689f894b041a00b429e88fd09c6101c483964312462884482420da27e252c47e84e3080e56ac4bc8951120a152c9c68a21121a241c49142018c0e26fa022c201008a08941064045808a080410890d3045608b410a88ff04420992108c2ef0403011410090d2841b434c0224201808a01242728609036e148c28c82110402)))) (q (q (ReplayFast.packedGroup 6 0xaec06c816b0246072c006800f022a0c0a0b5c27904fa383c15b87bb0e721cf438c808682471f5425240d9aa22047417f4011857a0aec15b86e30dae0a740dd827904ee19d416186150436036428e85310a5e148c3dc812305d600442e782d51b1e021c16887c32c41048e15d82b7053a06ec13b86750586048c30a40d985760adc14e81bb04ee19d4161861501b2048e2ff86010c0613ec0e740d985760adc14e81bb04ee19d4161821b0c2a1b5c36f86e3057a036417585cf0c4a147c299852500220b546c7808705a21f0c1c084e680230494887812302d6072c915801105ee27a475a847a85a30bac2e7829d0cea1b5c37180d905760adc0dd82770586086c30a86e51b1e021c3e1838108f613ec16842eb856e0a740dd821b127613a41758d8f05b61c041ad42eb853a06ec33a893b09d20adc10d852b0dfa1c44175951f14620bda175c2b705760a740dd82770cea0b0c30a86e505a3122c0e742c38dae1b7c371849914560ae6992892d0c4a1a3a14ec29d0dc60adc59b9482853b0aec15b951f053a18540e7848719310a7615b82bb057a1b8c36f829d057206a453c42b9823a106a14ec29d056e547c37286d70dbe1b8c15e868b0d1a121c15c832b125a12644a6932500ba1a3c29083bb0c4a0a0413f8f930356098478142b99932073c155c55f0cd90a7637286df0dc60af415d82b70b9606dc2ee92f11c1e0a74243811d25d2017449483bb134a0cb44ab429d836e520a0f7c1ef1a9d09966528be484c329d41d183a1168d097e814903704e23d7a125cae11b65091604a8ae11ad108b67c48f3703fe360a076c8a90dae09f42e4822d041607cc076422d844e08b40ff80e51af108b6794825f0453291c10581f31b11089e7998f8503fe35f20c4c2270312098413a8fcc8313380412f8188844f3f5470f825d2061089605082791d6508860208a04843b09f47a4421382320cdc1968a74838b34dc52741a99d5e04620d1c119026204cc531419f872e2b82094c129033e068c0d487bf0726414c1ce890b0f3106a6094819f0b3e06a4539804b03620e7c2808be883530e4c1ce8eea834704a40cf836b03462c5c26841a38252067c3df83931282414c1ce8a62833f55048f483d90b2e05e40259453286242240d482ab1052149c06e85d31232253c49990b107260e6c1b84129823204a46e4832d033e29c41c98725223243c20cfc17928a650c4081882912924ec4a0b802c825304640948a97123256241a68a62825304648f4812914e21dec1c9833b033e220c53781a30e0a23140e28a6083474cfc0168709163a40cc315834514c1067e1c983d914e60e7c02587d320a504a608c804b232e432c42a839d2b122e5456c411982e629440458a5d0232297c48189b523420f545268129065e1c940d1408b82e6294408c8a5f01164a343de812f149d022e1098a4d019e05cc528819f14b2162c08c8a5f0e660874527877b07260e6c8d290cb234e29241ea808b14aa12d4a9e889b114a450c42e879507d2486438294e9065243fc187421d819e05cc528819f14b2046452f873307960872109c0cf02e629440cf8a590232297c39983d10426293c10ec54f2a021a440448a54842705cc528819f019e29643bd83930a02307c016419f8232550452f41738232297c1df817314b21f1c89f83b52a7e16cc2d885ad06aa2974527804b08ba294c1ca9481019d05ce08c8a5f077e05cc1ca8211149e347c172921082e7046452f83bf02e64f2489780cf14ba08443448329033e00b4aae87091496238c3c9419f8d1205fc08c8a5f0f06166c428927708e211e423f8a55096a416a0b9c11914be293c0b98a5d033e00b414e8b2f019d067e0b98a5d0a861dec2c5811914be3f94474919b0b4612bc36180cf07fe168452a913b14a505ce08c8a5f077e240c39987c11846507c4878a55019e0ffc2fd8ca6823304640cf8a48823304645288173072a293c4818906833f04645288173072a293c1d8821117564f4c1948359149a00b469f8a5c82e7046452882130d12033c0b983b10c6e08443e5832914ba371c0cf417382322944481821d02e6292210ec2130d12033c0258a5929b2293a109c21311c20874527916d24ca293408c8a51195245f4524421d8426087452a8221044a2964474919b11c245b43ba95fb0a1615043cf8a530d2210ba112c119227e2942110c8e122da2974988869105864b5c52c421d842623a48cd88e122da087452e9327019e012cb088a58843b046452883b10eea240c9e580cf2136134c52642138eea4d14a3a8793043a296208cc01d14b2012c0678213149a046452483a5072e1a2415687dd14ba1404016858d20f651d210ec58d2101084e8c288f910ba0e8c00e8a590096302c067421187f6000c1fb419fa7a600b208cc01d23d22962060c32f1989007600e80c1072e04642c5819f274a452c382914d005a45c4a018a88833f298c1d19439059a14e48d78a708233067c1a9855f02321d4c0a0811d0a022f2c01683971ab64922100c57f1f7217820efc39314c9067e08c82cd0282162c5388949274a32b408e8347154e05c451c82012411046658283a52412473c38283970d9629c2060c58b003a29249d28a4f136a140401691712446293200ec01d018229341d19439059a14e48d78a5c81834afc8968399005a0b3429c94392c96) (ReplayFast.packedGroup 6 0x7cc6fb4111837e0af415d82b7037609f413d827702221b7c3728675125a04545708095048a356465a849525b22ab208ac55b0585044613e8271057a0aec15b811102be1bba088c65315c202546e64063837e0af415b81e504ae04440dd827d04ee018c08a86ef0ba2194c04a411583761b7c33a82b9093104460df81150ffe2d4c25786df00ba18b40b440d9807a00ec07681c1037e00343a282b706be40d412b80d9022a1ffc5a986df0dae121c0b48fd702223f3a06cc00d007a0d7c01d81bf057606ec13c82ab0f4e092433a825f152a140a01ec03b037e003415b86e3007a0d7c06c403d8dda03b401d821b001a06bc01e40ed8246021e025803b001a0adc04380e70f7a0e5c28082a707da216c8cd80ed1762422c5d640ed90de2e0c8458b8081cf039c1af83972069039e07381bf057a0adc07683971c463d240f0c7450d661b7c36b906d20ce183c2f5805d0c6636f44588029103903b63a286b304f609dc07686df072e393c83389751f5d03b613e827704f6039c359839720be41ac8368e4f1c263eba073c1bf0e8a1acc37286eb1e9209ec13b839720d6393c8338faf0be245e2043c03b037e086c00680ed0dca1bac376808703c21ffc12d8ca10b92073c0f9825704e208a40738f9683c303b404386ed0dd61b9401d81bf0436003415e82b70376018c0e7815f83c208a2031c6ed0dd61b94031815e810f1bb437586e506be021c93040ed807606fc00682b701da0d7c11186e301b302a404380d884470d7c81a825704e23f641af81bb055619d482240ed807606fc10d800d007a09c40d7823101da0a7437781f104ee44d20f8c27104ae06fc3ff887b1b36088c0f88f96853b095c36f829d05a1082e1058f9503e23662105c20b03e63612168cff10416367a14ec1bf04ee061a118c27104ae0af415b80950ab6194c11886d700ba0a740dd82770cea24b4161c7672a5e1a3a14ec1bf29050176243805c84631bbc13e8ff4835f09bc13881bf057a0adc37186e9045202540fc855b046207cc7d28cdb1bf61d5c0d74231812a41043108d410eae01741188fb6845309c411482771b8a082c0f98d8c845309c412b81bf0b92082c6cd403d807606fc10d800d03ca073c37186e9007a1d5c37486e30076086c15e82b70d6602540fc82290876017420c823116663eda114c6e3007606fc20641f984ee341c65041cf837e0af415b86b31a66073c04a843b0ca6419c0fc81f31c22520a0fcc4191a0e382472741cf837e29046de82231bc900f638982771ea2082c2e4403b856e00ec37486df0dd600f47bb90d32a22124201ec03d024900ee01e800d007604961cb8122807700ec09187450d663d740928f6f1eee1d7c36d86e31eea3dcc7b885e70c1e19a44c18633115e209444a869b092a390c14082851e5e3da41d18802807b00ec01e8e8480c70af415b8095099a018a01ec03d024e0474006803b04360af415b86e3004a0254046855b04121b8c3af875716323ee2012c6e3039e00920b5c6e30dd205aa01ec00d0076009401e81f91d0907fe14080e50b92089c0ff8a7e83f31b8c0e7c6e902d635dc6be875f0f1e3602076c2830db203b20afc6eb0dca12bc5488114807b00ec01e835f05fe057c1af86e3010d057e006803b007a0d7c7b3403d801a00ec012821b057a0adc04a855b0ca6057c0e784af03f24c9401e846283f31b8c10441cf82be00ec0068f610dda073a0afc03b039e1bb40af41cf857a0adc04a8653001a00ec012821b03f200f40e741f9857a0adc0f0c4cd012900f615e82b7012a194c2ad803d011a065400c84870dde09f434f887b125a3ee20afc2bd056e0254329855b04361b6c3af875705fa06f40f08451007a057c046853500b613a493486250e31078615e82b7012a194c0e7c05d032905be13c827b0355009610d8745057a0adc7ae8125197e3ddc1af86db0dc61ba43ab87631ee63dbc0b78fb9011a009401e81f882df3dbc7b984af1af208a413b828100ce01942558acd092a39ba0b5d16b1cfa09dc0ff8e6c824b3db43768f7682470af415d82b714f104563ff86e5205a3d8412b8fd081fb3d5458d400d86520032031c6ef0ed21c3c4ed403b856e0c7a007c03b1dd5003615b8011001a018ca8880b9001e062c4c5400f802200340078063016602e415b95110e1e086c4c5916b03f60bb408b81bb04fa09e413b802312ca141c0b784b3039d021e15b80632a22047405c898a80c70784206400f801a012c00882bd05760adc30a80631072012c15e82bb056e048c4b3800f0d4e06ec13c87b70f761bb491e865a80c7185410d9511001e0c346d282f709ca48ac031817f21f1018e17692691b4a2614915817b21f1003e37e871b024a154c887922b294e003c17080fd23a5003e3c183830faa3d22006c04b00220aec15b8e0f1b1e003438080870e321e0c1c180630faa003ca888f4880c716147078165096618f403188cb28864ad498f400d856e363c7078011001a05aca88811505fe47d413e8277014200fc1818023177e0b6c49685d7039f18f4aca416b801a05947078011056e12449b790d305fe259c02384a50dd205ac21485510eda12cc3bf416b856e156c95a88670e62092404341658dd61bb43b44115856e54448b5400d80220aec15b8615001a0364007c6151b1e259ca8382e902c9003615b8e0f0096)) (q (ReplayFast.packedGroup 6 0x1c54305807b00861d8c3ab81d5013203940b58124805f00bc5c2800e805f0044032800f005e0adc293859d0062170c290853329c6051c2e582bd05761acc2528f49253a028413d88ef008600fc03386470bf20da417f402f8a6614c42908029002200c415e82bb056e1b94ae29499012a0da430a8397049500a60088065001e167401885e30b96170c15e82bb056e011c699802f013a14842998143028e538c7d780290dae17fc3009499010e45541b481272b3900a67bb84a51e924a7413e827b1b7a41b47278029118d00be01885c5005e12940e18f48805f3ddc01885c7057a0aec15b86df0dae1b942ff906720da52440178369039e078204ec03107924c3413d868d1e91011e0078b8505761f5401885c70b96003c03286e90e2a1b8c30586ed0b3a149c0a18147013a55b417082fd008e008c051877e813b00c42e182b70b8e172c00780650dd20aec3ea87150dc6182c03d831902861b6c2138087830a0f2406988c9035901eea4882ff23ea011c36285211a71019615d82bd0062003c30185cb0392493c13c83c9004b2cf46c34011952a003e15d82b70022012c00787d500ca021c781400f8062009430386030022171415d800f02ca0bbc0ca921100f5003e15b82bb0062171400880250c06434c04e800f24ee140a04ec07b012348440bf944318d901ee28181c3236d018ea4490e8804b0094206802500960aec15b8063199e01961b4825280c70adc15e8031004a1b8c36f86e5290609dc2ff8a2b24c242dc194809500c90096031802480cb0af415d82b7030e3a146b780e715c1009602580310b9617142e182bd05760adc35980250bf2181434787d500ca02447a44025a2d600c42e281c3014209dc13e807b065200442e582bd05760adc9089403161e0da402686470c16120c20f86ef012a009404c87130246098477540998062191c1148124804b00c432387450bc61acc7368e7d004a45a203dc0310b8a0aec15b807b22d6070c10d94030132082471f8614813305fc17c87c303f643e203dc07b0dda3d2437680310c0a17e42e282bd056e1acc048c27b04ee070c03384cd2806025203dc0310bf2012c38a806585761f5410e86ee807b0e5c55a401180960adc15d8279007a004437880650dda3f2486983d700f6510c1c6407b87ae0ba49084065857600c413c803d00221bc43ea86e907ae259c12d8fc904361c5417c860b06f643e2008c0310dc6180c008956a807b00c415b82bb007a0da438a83d706d60a1c142827900e2018c8b589d31e3e38ec79082ef05c6026472e88311da9018e3468030807b0aeca0183d680770e2ca414031801a00f200bc3cb02fe1e1c4b9400d8076018c3769651013a1b6c018800d07960e3c054400d816602e401d8a9500c60af43769651013a1ba436d82b72a2200c400682bb002e00640de81b903761774090811d05fa1c6cb06809100ca486c142816d00f61c4c11481fe80f726ac3d5897e80cb06ec0dc801901be2cf403280fd0e2612544d940178172018c15e803b0dda594404e879b0dd21b6c15b951100620aec35980170cce11cc3c0868104f209dc3da85252a8617840268b3d1de23bd47478e7503e61a6200bc03b00c61bb4b28809d006201ec00b811280f70adca8881c304b6196c05980b90b361bb437486db004604fc076807b022215744324111817210a42a9811f02cd01ee011807b1f72154c21440ed80464ed4090825b0b361224a2188db0b061ed4a5a828500ca03b47dc8163031d03b615e82bb056e03641cb8123155a125465a40d98e2636dc53d40a9977e25ca04ec063001a0aec3ea408d9cee09c48398fb11ca236fc793907080c700c415b95111e9209f4112827900760aec54a8063010f500c281406780ce37fc1388dcd1ca63eec83f8eff20f1019e7c48f7d1e6e06cc6c140639ef6414c138907480bb500c0e140318076003415b86e30dbe1b5c372803d2a22018c112868b090e326405c811d00ba523415e82b70d66247432d827f0f66257c2f78431086e02440188067010e398a018d05f20da415c018808c80c700ec01e82b72a220aec3718a952806018a047c1b903ce20da046ca410779021e7c78f7d1f0608b404e406784ae22b2031d0df07ae140c7bd8a4520a501760de8266807b333c01d402f9c56520c7bb827b04ee00bc2f58e4f15763eba01dc00d05760adc30a836900761b8c81a82b70576003430a836900ba544401e803b00c61b8c7ec82571ecd018e15b95110dca1b8c359827b04ee121c81d903f1c963e9c821845f1ecd017601d86e50dae1b8c01e82bd05760adc81a805d04f6470c81f90471c9612541cb8aac80bb07bc869950708ce067c6ab825d1b2900ee01e82b70d6600ec13b805d0152434ca83806700c63e848178dab036640aa033cfa5208236c41b0903880c709d46ab8df91c3a06cc70c405d856e5444104403d856e1ba436f86d90dd600ec13d803d2a2247da01ec0a921a6541c25c904504ea40d201dc7ff2a220622006c2bd056e003410d803b010e03b401e80d900c6073c088805d0dbe194c04a81f080bb09c412b81bf00ba1b5c14185c903e63e5a02ec26f04ae0af415d82b700ba0a04033808d04521b942558acd15c209146ce94f91ab9023615e82b7012a07e402d855b0dca3f7c046405d8416025404784cd00ba1bba047c1bf011e) (q (ReplayFast.packedGroup 6 0x1e45588589156e01648f08a6700be4e943828a9b242622d202cc079156214e42c4940300b22a6a03cc04b00f601e4556407b847601742ab94f280f301e455b8ab30d26124c3ba8ab11286162c2d387cf269e226405d849702ba45b42698ebd15160e64046898114cd01e603c8a7909262acc55b807b010e47a490a809114cd021e280802d09262adc3ba8a8b010e134cb25943111e604640d48103239204cc8cc4079956e2acc349892900f2299ca1894531052028c1e48b391de9024608c838701222a6a03ccab3156e026c04e8a8b00f60d442ab892901322a6c1c3811900f2019a051c9292862514c414803f053602cc4a9409d95660c042498197010e01ea04dcab715661a4c24987751562250c2c585a70ff2226455a916d09a62a2c4fe808d14cd02662498197011a02460bf83c30b2e4854ae481f705a6017416290e90aae1cdc1a4880d0afa029c1d58660811b2adc559869309262ac44a1858b274a142454d8ab31862572422540879516299c55b91d711ea21dc8e2856f0aae2ab455b86930b5e12bc24d842b11822aaa03dc13b00b901960598190800f24a4003405f80be2a6c2c68ab700ba0d2453393a5156201943e48ab3195243ba02fc2df00bb017c0bc805d01d1017e55b877502322ad43908a6700be04c4559800f0fa616b445d8aab15364a1c53c871d066a0eb4595405d82322ad403d805f00ba0c4a03dcab5156e01ec025943121862aca03dc0292861019e0898b0b02360652032c55723b1017e08c8a67156e1c845e08a9b02fe012c014818e80bb2acc55b921310fd016655b8ab1274a465453395e5151500ee01d80f723d9011e0bc857280771e0c1e691ed00be37c2007cab3001e2a6c558803b2a7200b201dc0291566003c54d8ab10a86443c2cc953280532ac40819221222d003e55893d3005a2a84558874515661f6c007870527a600b42c5854300b2422a007c00f005a4534014400f8e8a1f6c0078d531aa22acc558858b0a8600ec0818059008e168a02cc89b113a495431d88a7156e13c490b841115161c948478c2b226e1d343a4811914f22aac1948626808f2acc4a1859913ca428c14a82891fee4084128906e807705fc5588c2910fe250c55b8471261100a600781190a9604ac5598ab121aa14142cc8aab082244f42d4400f8e8a1f6c384802d218204ac86a859920f90036007800d056e07f2007c00f001a0adc01d95110b8a0174014403b999e003e014827704f2003415b800f0076016418e82e9008d01661778047863e37040ca403ba37e00c61779210801f00a413c827d001a06dc15d82b70062003c2e2803b008e0da43de9628808f1fb430a82be807700a413c827d056e0034869822503861bb4048402f9df21ef41b486151db100a66c382bb057a2cf40fb800f00330f2cab040178636535c82a4011817227aa006c00d0dc600448b5400d80321b5c00b800d0062003c2e385ff05425242006c00d023a005c17f82f70dfe00642ff800d112e0504905871a802f00341a3801680333d24008c011001a09e413b834721b2476a008c00d002200c42e2805c801b00344d18011003200a401782770dbe00342438f0b1e3a35bc0d98e9c805f437c13c81bb0dca0af415b929d090e01640bf851480531b5c00c8011056e0a9c0148d0708320a941e189f28053004424386e50dbe00640068ef913ce119c15e82bb056e2b841c881f7038900660068017802200c400786a7044a1a348b5400d840e004401480430576012c3718019001a01ac0dd827904f609dc050824f002e1d8400790f90fe2570c1c187d50e6e0c9a014c6e322d609ec13b82b7057a1b6c37686e30dd2006403586b308ce096447680d9007609c44e3400d8022027c2c2801900d61ba437186ed0db60af415d82b70d6605fc0bc818b22d606ec13c827b04ee070c2e28667001a57e4014864b011a3baa014c46700861af43f8945480331ba437186ed0db6004415e82bb056e1acc00c8047005201942c1817f02f212a4017825922d6341c04a827908763b5c01d8e811cee38c424a8b6080cb0adc00886e305760af400c8047001e1ba4376916b03f61d84017812304ee4a7404a88b300b201947db84590e6e2cb2032c2b7057a4a7402c827903761bb428a402984f600a200cc2b7057a004402586e3005e4a7404a801900ca005e371916b03f6005a032c7bd0dc61bb415d85830b0a1224209841f0061005e13c859b0dd21b8c36d8011031e550c3c18389002e43e4176860a808f003c3718011056e011c0bc8149255e05bc014c4190051011e00786e90dc6004415e82b70d6645ac13d8277005e4a7404a814b08763b5c21d8011006e1b8c8b5827b0db606ec15e82b70dda11dc13b82790ec209640fd800f0dd20aec3598391094212247db841f0e821cec38c803b1d0239dc718849517da2d6a01dc2711c763a5c4fa8f16805f35846b382711ad900a67a880e504e2095c6cd4011807600a413e827b005e011c3728011057a0aec07c8aac808f1294017c6e3081900a620686e30e45004604d84a8801f012c00780310b960af415d82b700ca0044014802f0db61b8c37487d5008e09e413d827702de42540a387150c164adc03380871679019e01886e90dc61c543058043024a0264113816b04ea3552023c6e30dd2096c4b3859d0062172c2e382bd056e) (ReplayFast.packedGroup 6 0x3b0a020c02b0006008464a8c9701660004050962b0cfa19fc3b8402b800202cc0018051005601041fb402b800602cc00080510056008472b80a107e258ac2e285d50cce19eca888ec703d6015c35987cb05220a2c7198e892986014c411886300b6108c3738ec080b73a2435981eb1d723b1476186f30bca45a487184830e363afc27690e480af02cc0288001014258ac2e295110cf6000c010802b1d8a015ca8482171d8604f474485e5018e000c01083f11d7200041df82910fa238cc3a2810c80af02cc001802107e23ae472b90bb23e602dc08c4051800602cc0378000808304041104021800602cc000805b00ae02840c79211049a175401089e10082171411082fb2a2201440dd86bd03b208fc3ad955d077e07ac8f9925f016e0f6438d891f0fa21acc0b982b12a9a20d413587e31db23bd474781f51d9d016e00080b30006016c17a89e116fe034a02dc0b30316014400080a10376000c587805b015a55a412695c313c2025c2e282ef0b0e54441fb82910a51016e00183b100b60fda04bccab04d6327202dc05123e604ac059818b000206ec00182ef110a029c1ac8355114602bc243847f090a19d468f80b700b6025c4b88663245e026c0f440978dba192410195d1142d016e6b382631ac1014600080b30006014403089e121be2dfc1fb809702c202dc9f5835501c2025494e88c100b6470436a82a281a70bcc1fb409b96ce098c2628e7a812f000c00080b300a201be4f08057a422437a028c0010166000c028822105de0402028c02b2a1202841ec83f72c56171433d9511027a085c028826b1e2e3a5c1488a2d1c75014605083f72c561714a8882172a1200ac33d813d07b23bc47478291145a38da015cb7f147e0fda000c0b30006435c04d8487090a000475d8a111cea3bbc7678eed2a3e28fc0f583f71db200ac6b3822f042e3bc474785e908861b1c308830504e618d2015c1eb1dde00ac22280571d1e014418280d880af07ac10c8ef1012e0a5c77a40018006435c0598485090e026c509951f147e07ac1fb800104a23aac75480571ac611140378e8704323ab404b82971d6101be0158051146a01bc3f987f5104a218c0e985b7082d015e0f5822f042e3ab474385e908861b1c3088a350c6a22bc458882510c6389c0e940018006435c059951f03d612142438ebf1d82015c35986dd0daa3b0c76385e90886183c1de80970c6a00046b288af042e20940e88e8880af000c64a90d7016628fc75c8c972a3e07ac3018041036e3324069822f042e3a2406f80571c65037e00190d701363adc1828ec30c2202cc2428ec1090e3afc22185e91d3e0f642dd90cd0d76209c763884b1142438c19f40d3800602cc86b84851d8228fc75c809b090e3afc75b83f72a3e07ac6b2844501a60864744830500a200ac06cc6230399034e6b281eb1d8608fc04b82971d8d02ce00180b301a60364134825d1d3d03668828eba81a7439c6eb40b380060dbc0598ef31d8a09a46f040b3816609d451740b39d7609b46ed40a98bc20194587409b80c202cc07f81bd0136027ca8f8a3f00060fdc0bf8041004602a41db81d905c236b436e86d529de08fa059c06105d2063a04dc06105d20652030c003013601843a78de7015222e2010c0ff07020084a9582e080c3000c04d806113c21bfc00185ff01522dfc0c7915f25d1018604d806105da50c204dc1bd0006026c0598bc500c2290c3a7817921fa0d3438083f101a502ce06c809b0006437c16d80a70165036604d80a90321034e1d983b9292102ce1fb8379076e5242054c5850af215fc1c0835a814f0b94908818f0386175401040a3a11237c4049853312f9026e442809a813b1e0cae1409b8006221c04d837907ed026e00188871bce070c2ea952b2921026600686f28123237c2b491fc811b0234717826b1c550236136826920d5021e006827d16621f6a03dc00d0589015e02b85e080f306dc0dd888680bf083408e9161199e0d7cb2492f10b0a28cc472402980ba017c03c8029156901e602c8395251a2a6a02fd21116710176558805d156a1404016853900b21ccc54589292bf62264865805f06be157c08e964b085a299c9a691011535017e558805d156a140401685392bf6227c461889d2392226c8a1863b09c20164399858b0b1e2a2c08c813300be040c62a815709e605543828329035210440358a792322066c5558599156610fc223851706161a243cb86c918421a4453391ad25722a6a02fcab100ba2ad4280802d0a7257ec44d914300b224a402f8a9b00f21e4c3448ab3046a00ba03ccab500be2a6c02c873312521c1403c876519d501e655a8501005a1c1402f8a9b1516046409985392bf622748e4805914f206a43358aab133e2acc1628c1f0f1651ac2258e65090e403202fca8b023204cc280802d0a7257ec44e91c900b21dec1e9870500f229e40d4866b1556267c02f407980b2066c02fcc1f15650176558858f151600a42a1805d153658441e98899113a1c1438488a7239200b48a6850521aa065408c8aab246248945b184490906348202ec02924210166003802d0a02001c016807915622adc4948ab500ba150c896915d023e26548a68a6702fe05f40bd8aab0e0a2a6c21284f70c5e29e2003c079156214e455b858900b22a2c9eb8a67000e50e2023cb0f0259001e023800680b3))))) (q (q (q (ReplayFast.packedGroup 6 0x2294384885d19c203fc5fd89dd133a2a7207fc001079a0fe40bc91cb0f0e50ac28f865b2b4200b2039d61900e603fc086cbf114d1040619d8725282e49f4081921116b103fe000833b0e8a50c4081803b01fe505c02587d301c600b207fc0ff23d22f4a07fd4310206064cb078bdb1102455c47380fb80aa300a01dd4310206514c01f91a101f62f4c4e2960f007622049258bb881f70004a18810328a600fc19d805f2306505c50484bf00760e645fd839310e101ce000805f23062c8457187092862040c0c9960f164e18ec8d088d12b522be2033c0011826019c61b805f163e01cc61d833b01f630f407f8b692862040c8d08bd1282e04ac61a40ff800201cc61d8077157103f6779854d1a8503ee00080731876019c61b805f163e304c07d8b692b5e21b461a40fb80021e6c0398c1300ce30dc02587d3187650c40819477032630d2039c00100ce30dc609804b187201cc5b4945301f34b54078c485072e1372039c0011826019c61b805f163e550461e804b01d230e2033c07317f2019c5b492a1157101ce0008c1300ce2da40bc8a03072601cc61d854307a657ec3828709114a30d442e812b22aa03c40ca8bd10086051449240738002304c0338b692c962c7caea93cf17a2229442e89fd00e5019e0008c130016019c61d407394b62e6a033cab9000257fc5fc817718260e7450180cd119a2c7c194855f00e6019a07bc1390a8a0cb464140ad85fa1d7c17b406d8002039469d806d06d203dc07d850117e202b43a295ff0b16511c452885d14b602dc07c40ad815a00045e4832929c22ef409880fd17aa251c8e4885914b503f6000850117be16344e68bc9032e0ca432984db01fa09945f28775001a03fc3798683072e564a07fc3290d220aa41bf40fd889e03264cf86a10d3a1a3a056c00117920ca4a708bbd139a04c408582af015a1ccc3c180fd17ba03245ea910110120f2c00c94fb072e1934874828f010e3e6c171948b201503f60008bc9055e02b4a709501177903ee07d8bf115f903ee0008af70652233407d40f79a7603dc4e88ade81ef03dc4e88bf116a103de07289d1000203dc5a540fbabfe2bd207cc0010a8a2f1c5e68bb70b161deca9c839502164aac00693a50d062f3c3de804081ef1f9c9e7406d93a234ec072806d01ee03ec07c8ade81f703dc0368d3b01f6002c2808b0081f703dc03680e501f30cdca2b812b27a627b44c5951f2a36275207bc00100da27445a580770a022f32036c00117e2274469d80f716962f2457b8bc70b1a1514a23889b0c7601b43948bc280db000469d8af70b1a0394036928523c503de5f889d11a76039407c80fd0b1a03dc07d40fd81ee2bea07dcafd0a72000457e82a9072e2f9c26b8ebb021e3be45818af5073200643c1808681f32b7c07bc337072e3b62056cbe5066e15c47ff806d0d2202b42618bd481db0e943d783ea81d304c41d2819c81cb03945c18bf114e9039653a95ff00022dec0748b3b00162e1c5bc87ab1686039457440e993a229d2072c06f14e9036e29085330c8502e6000896e812f1f5477c4035847e07642f040318b0a0642001c0b901b5000600080030c6e00c44d1800302fe0394018867521b606448d180970c02121413e827700690396018895c81b7275c06d88fb1eed036e06d9546806b3c5478e8e9d1e163c9474281f3006a0ef206fc7690ede1cd4347403181ca00c406f81fd1ba9037e0188f2b042209e406f405ba1a607f4565403181ca54442e2805b038627dc018821080b703a402d83ef05c60e1400140e981ca176a073cac3157a50e454640e580020acc85e40e197e625ca056cc9317c9016e10883b10007000c02d81fd056602b41aa80de815b016c001951f15ce0054ab4800111ad000e056800300022832056c00100b6437ca49800380b6000c86f84ad2ad1000e001895c80b702b407080ad0006016c13c81c3272e1714a8889a2815b000420080010fd20d54000805b2a36268a02dc0e500060acc02d80ad094a434c24740e580020102070c0030de1037e000840081b709ac2b640d99376396a069cbf30cb6318a05cc0b92926283486f848508fe1a343459493141a06ec63280df06fa036406986a30c7e18748f340d9a8ca034a05cd493141a437c23f8485090e1a3434580d901722d940bf8a0d0376524c05086b3106e1a8c30e80db01ca038482f8f771b7a415c8368deb1f5d039680c8da91eb6406c7cf8deb203d03861318d831ef63e3c79b83dd0be5037e07d8d3281b706ec7268291049d0366a498a0d21be06ec242847f0d1a1a2c5b281ed0c3a034e0bf8836818f29948468a62818717bc3ea40b380021f4a058c775255502be02f80ce814f25cc126409ba51a50aa04bc9f707f9011e05881a5008e26a2047cb4d21062daa046c5f912b614ac1c4406f859601fa030c00d13c1016e77c805b1fea09d4705405b84ba2bc202bc3970815014e33a8053234644a2029c5ff21b5014611f81db0482071c2ef8236808302344ff402b95d6030a010c22b2a0d0006001804107ee00040108581015a43a417180608043000c0108c970002325405980a10056062c02083f7007e06ec2c395c30cfa027417789e11ce2121c2428ebf1d822c3c08b80db00a2014c36e868d1d86023c22185f51d11014e00180c72381014664a8c970d66468c2b090b1196e) (ReplayFast.packedGroup 6 0xabc5a191a52196213409a914081970004359806d0fb6485c60080e7073a0f4482940b982720e840ce409b896a0c1c8b792dc8117032c000806d01c6026c045817f032202e43cd80f11361032e08d80cb000203a405c80e3011605fc3cd89b1032201b4078810a81d302e4071811b0aae0484074877500da04343a14121811605fc0c783c911b9046e000806d0f3602e43e9872281c7000403680b90f362bfa065c011011502f684593cf164102e6045879b00da012c01380b88117000405e808b01961e6c3e9811b01c6048208dc0010f3602f404587d3019626c403684bd00e601b400580e71df1022e05e80cb0246022a074c59f0f3601b408d81b101d201ca045c0010aae017c5f894f3011601b403983a5026201b4086819d248a2ffa091c9d1024300040659453017a1e6c4d8859f00da06c454e839301ff121426e40cb80da0e5c06540e780da0e4c60040cb800202f43cd80fe817b032c00680bc819700043cd806d009604443ea812f180102f603680bd072e3aea05ec06d0096140404080cb17f6282c503858b017a4e94590964b16d5032e06581210a020d7403683df07320654093804b023e039a090c06d0096032c1ae83df073202dc073c0810a721e6c54e8b3f01ce478453440cb80da0aa453d89af0195044e35c8367005902d62808c4080230f0c4b48010815f1dd4031c397183d004603183490022537204dc001009602ba036c001013605e44f88191031e20a41cc80010226020405a8c1d059a306c04d8501224650e403640b58002026c4f8810481370004555800116be026c0908c1d0a0200040898081182a162489189f1274a4f5c5f58bc30e6e0f0c8c4834900c6091c05a87e08243000403b8c1a813700045af809b18320484aff8bea82430004089808100ee306c28095391829026e000811301022d7c03b8c1b00de2c4c39987bd01362fac8c98b42813700040898b5f00ee306c399809a823f4acc05b84d5174d046e26385ae822700045f88aaa80db47845e1404782364b9a015c2ad1359009e0408501004e51a48e7802b008e0204aff801c808f011c38282de808f4f3c44d9143072e4c02015cc43164e57245d1858b0a721f9c2d240278102044c08f8027014a2c9c50d8bdb0c62040c56180470329009e089806d005614041b5928d0742163c5938a19143a310c2a293cf003e0cb431880f7019a22640ba90cb004e57b2036cbdb138a08d40368a8c823f02040898501023e57fc546411f8e5a0e8ca1c81a70a722c82089c06f05961aa4561806f0a0200b4845889922da461454641118016006a04bc001012d0206040811317f90206000811116da05dc60b808118920e4c08f8c472b122c8c843811d17aa1cfc1a383d1082655e40089488823f2af40008c1707261dec0888b6d02ee0e74280806f187e2c8c2c68115a32e24dc9224111810231248e58abc81032af404089d116d902060008abd182e0204acc8c46810300040bb8abd0efa305c1cf879b141e0444591811f29c20e442ba8edf266614443868329173e0ab45ea884f058e0454062814506ee0bec17b808104861c3c229829e823f2c8c0818c4902262ff48cb8813239204c41d2923f0a16197c0aa833700d62e7c08ac11317fa31249998bd5232e206447c8f53188e432c42a83a5172a288c0624113abfe2af2088c06f1579018e1698349078607dc97f8063048e2c3a086c2ad157d01ce039810d16d9030600095c9058901ce1cb800100e6167c06080ff8fae3be2060c06700e62dbc00d8b7100562d3428090d116d62d6429c83fe80e7162c0158b4d00362dc40338a6900de2b8c9e7889b228601cca348b5915da21e2039c39716e22d340378ae3279e22648b68b730eea226c8a186b30b1626344c8911528ea1c142f6850116d61c1c16f8b59073e03cc3d087a3066e1cac34a869716824bdc415865503ae24547d6402b94d200ac5f88b6c8057006c5b880b724ee2d64aea806f15c5006e039801b01822dac000870916da00ac5b987452c2211d444d8b4d228601548868b588183006c534800100e6006c5b6812b018200ac5b9874501fe2d641cd850f169903fe0bf92a881832db40608ae306764f3c452885d28b903064c7801314d100ae16681a116d604ac1cf83a301fe2d645a687052b9a0b4c8aa90d305f9006e00080730e8a00ac3ea801b01823124088839f07462ff45ea915315790446591833b0a964b8c66288f311f230fc09588a710ba06549d183e7190a1c143c79627214a41d2060c02b00e6006c088952701810446384811101fe0b32088ca1b164e4f145ed8183158503fe2a1858b0d960f6ca1740c198862c845058a07279e02f4ac78bfb158a2f4a00dd12d257e54b41cc80c12c8e03fc0898709059a006c60140ff987e31245fe8393103d030695f8399225a03fc5ea8c3f0182312207fd2bf073244b407f811102270b346214111865e1134a0b40ff859a2f6a015c073005644b495f818d251654b41cc80ff02220e4c5dc851b17f504460888bd323162ee2088c32f022245ec5fd4111865e06d207fcbfd17aa2cd461f402b80e603fc8d0802a821f00043ed8ef880572f5457c833b021e2ee41e689c50055043e2a189c5036a0e64015c02b151903fe07f810f17fa0f34507802b1579043e5078725065e49f461f899d157903fe3a2961108ea)) (q (ReplayFast.packedGroup 6 0x15e42c2800d006a121c01280410e9d009601a868b0c02120401290d3008619547d18027125a01fc36a87170d1e438421890fb042e1892021c001006a121c0068021008a16142bc857f009610f4020c17f06b500d6000800d00420114025803526de379c2668609009210a428087d5008100d600689e10002011404f8483001a008402590d302fe435c92f853a804b06dc0dd8025006a00040db81bb037a008402285850b0615e42bf804b12ce3d243ea8771015900d624386e32905008600680250042434c03080250042434c02284870c021a2c01a874e804b01e424383108043008434580610002008434e868b008a00940f5879b0d6601240ac85e1009a076459e8ef31dea2c34747402582fe0112010c0210d1a18240304021808a00d401088d7090e1fa2010c6a70002011401a8021090e221c04f84830086196c2c286f3169208bc10c864121c2175c8ea871105920b748ef80230a3a148403480d1004900d605586a7014d008632d804510ae1d3c36986d50092008401a874f009215e42bf85e100fa3ee40ca84f921c1008624082ef0042085417182f1236624ec514806723564382033ca2921f501160c88045090e120c0258067036e1824869806d00de01cc2ef85ef001a00042bb857d0a7619dcaaa807f0faa1fa203fc65506ba219a039c6a300ce434c3208483090e0262037c001014202744ad800d0d4614ea036c06721a618240db804500da0284ae1895b0f0a19040ed89db145101b60338fa321a618240db8045090e012c006806d0002190406187e880db000400680671f4618240db8045090e120c02586f90de61a8c0614067890e0182022c48700ce0184272804521c1019e23e8587008f0004149403f868a0bfa01dca6320c62992013c35d01bd006e000804b1361004e01f801b0026009c4e491cb1581009e088806c802700ec0098ae3004e2d6400d803f00da0e4c03993fb01021514aea83d3169a1c1443c8b710e122dac01d801315c601b401f801b00e64fec040802716b215141c983d30e0a04ac8d5851d219100ee00d8013007e009c036808300ee020401d8b5916e2150c1c9804716d6401c8a64047807e020c040801b00ee004c01d8b710a86009c5ac806d0726462a01dd653007d006e023803b00da004c00d8c4a808f00ec036801316de009c5ff803f008e0e6c8d0810a808f01b401f9541010200ec0138bff008e042c03395d5019d019e01d80132c962dba023c06d007e5504040801300762dbc0138bff029206340678545036a0cdc62b8ba0802700fc013803b00da004c5ff80470102233426b8329054e019c08583d107bd019e009803b00da011c040800b1896009c5ff8177073a4ee405a40478002004c01d806d004e2ffc01f954100be312cac480ce8027004c037804b00da011c0058066802701b401f80770016004a03bc2cb0d51004e0098ac080df004c0138a9c80270004036804b010200fc013801313ba01dc60086a906ea14045838b8d0fce02f2009c0010096004c023807700cf01b41ce804b010200fc26b8b43164a0dd41548aee808f01b41ce80811686258a009c00100ee004c1658a148027011c009811e807f00ec0458c4d007e012c040403f8116009c601803f00da2c5450d8b4300162c9c627807f158500fe045806d16e62b0c01f8b27004e300c79e95d517b500fe045912d1886162429c85a51136450c01f964b189d00fe045806d225a310c07d802780ce00fc0368111004e57fc560403fabfe00fa033c0670002012c01d808b189a024c5b7954100ee312a033c04b007f00ec55f4027804e01b201dc03b007e02241fc89dc807700ec0478067007e2d64044806d00de01cca878b70811f022401f92bf079a274454e403b8076023c044806d007e032c051832d01f9028e01d808f011200fc05180fd960e1fac08c40a3807601b4044954101020ab41cb8acf00d9023e03680892a82020415680cb00ce2b8c19693cf072e493201dc06700762dc4037c06d00ce00fc5ac817f01121e0c03780730d120e5c69a808e8077000401f80890d66022c0498c01160e00ec853924f01461f6c10f895c807705e4044859b0d6601b401d8689072e03f201fc089020e514ca18803f08da0224083810101025504041806d12c62854b0c803a820301b4083810101960224aea965314a5041e080806714d10406083810d0102019c044808315c655045b880cb00da58640808b6a821b019c083898f019601b4aea807315c6004c02384c0819701bc0338b4d0196041e8e58088819701bc5464067811201bc03680cb151a019c04095412b322f62033c00100de032c546808900da01dc5ec873301c62ee403394fa81d30e84b2c40e7855a03da065c0b900d90226045808916e62744561408980da022c03780b917b501be00086b300de02243eb872300d90226037808b17e22b0a037c06d00de002c036801b00df01b439f806f234201cc065806f011246845b8806d01020e4c68c8ae30a8a4b22065d50116b10226aa091a116e101be036806f0106550459290d118020ab4922406f8e7e0c0403680810196038c03783c700cf1a4403695010112019a037c0e7160e01bc54e40e781ce0e6404080e91539018e3b9806281d30d2403693cf114a21744ee8a5b020e2e32073c06d00ae0202071c4d7073a05dc1c9877b119a) (q (ReplayFast.packedGroup 6 0xce419d81190016579453040c385e60bbc51340bf86720cbc53a40ab809600043a280bf015640cc01a814f023a030c8a68e690e4a00b429e95a911a2450c06382e3204a03d488c85911fca00cc3bb95df21d60b3a055c001017e012c3a280ab006a0bc406180c780c21a0c52b802d004a3262061c14f152600740058a992ca6298a05fc339065e0392055c04b206a00347fe800103c601847ae86dd205e08140728475150102360258c0d2bf22a8c3b988b680030164000804b00de150c02e8c0d07a601ca000c069010201643a280670c56000403c8333011a02ac0078035007a02cc814807f00da0e9c03940ab8102047418b408d80d2019c31587450cc602ac02f805c800301a4033862b00b21d1439f83d100fe01cc0468001017e02ac1a38caf199e55e4a3e8a330da102ae04a80ab1b7102fe02c873f00ce18ac04095210232003c19e877b163a10cc016400180b20f4439f8081017e198cab985f9000210cc94d408d80d2019c315874520ca198ca908119001e0cf499f877b163a00b203fc17f0d5a006403f87870116091c805808d2021030688e93e107cd001e00d802d0e120304a1881032c1e18ec44088d111ce001c05983f90102015449040b380760d32003c05f0232012c2cf801b000e06c4059833b0e9616b43148012818300b402f8119003601b406084c914e5030602f8119003601b419d804b14de00b4384854b007603048688a630e4a0ab41cb8c32818301b40948a6481371534020805f0232006c19d804b0b2e1a241cb8ef31a8605e4532906114e600ec094404180be0464025801b2b120104016854d10da2aa401d80b90d120e5c544866f1de5010602f811906761c2499b403b807a006c1ea83d100820e6402f81a30796067402f8119034600ec016854d018d00ee19d819d0075010602f8119009629bcac483cb154900f6025806700be046400d83d507a20f2c036807900e600ac00993872ba500ae02f81190aaa548c42f84d88037006c56e803d07a20104553802b00be04a403e404180362b74868803d952e00ac02f811900fa0cb400d8add009602f44a482ad007a2a9c1c883e3020a29c201ec02b00362b7402580bd00fa024c05c8a70803700ac02f8119009602f44a4807d055a010400d8a97065a4604538834d2752033a00dc02b23d200ac02580bd00362b24349807d055a29c401e962c8083252403e8399074a0d34538401b8f3600ac25e801a80572b5403e803d00822a5c0488add00562a9caea81192ca600ac553877b00822a5c01e8ad500fa29c49a689cb09ae204412a9143268900ae0159403023100ae03e8ad5007a010454b809115ba1e0c0bf802b15b21514196813327da4f3c538889d114a0f344fc91c910ba1a9c0ad8a5b07da4df4613806b150a0a9c39c828d0f0e08ca048cb090039010601e802b15b201045538c0d012d0106020807d15aa4f3c44c90cb232e4784538404180562b6456a807d023200740a08add031a29c46068aa7119a135c1949615134100ae359809100820124015404180fa0ab4048811900822a9c1c88869013629c2020c6b321a2010204dcad5012204642a286b300820124015921701810246359804115aa2b6403e8049012229c404d8aa7017703a4071409b808201240488a7115b201f490b80b9152d024603e928b0331010656e8ad500fa007456e804115aa2b6403e814f0056024456484b50136030c96e8aa70176226491b951714e10246020814f00562b7403e809101a60e940658a7081a7053c020809101a600ac56a854515b201f4af38a7102624b3a069c04100fa034c781828507c1034e03e83db0131032e05d8ad515b2034c90b8add0196030e25a85130185034e03e8ad50a8a2b6455380c115ba026c065c0dd15910306553807d22161dcc1c98689255500ae03e8a97018200ac553839b0722414a015ca970182037c08c807d065a2b542a28ad900562bcc56e40c182322a5c56a80c10196033e1e48aa681970e6403e832d0a8a06d2060c399023201f454b8ad515b2039c538409195b22b540658119019e22648b690cb0182034c54b80fb073203f453880912a162b741e58aa681fb321c1e48add24ca2a9a07dc11900fa2b542a280df190e00ac56e40df80fa29c41d08f0281a7046456c8ad5019e2264865807d01a626045388f03074a0e7456e9217154d034e08c83992bce0f0c538950b154d033e2b292dd002612d48518ac88183046456a80cf0182030e44c92dc818301f408c832d152e030c1cc90cb079e046403e832d152e29c406083e0819f2b5456c80cb896a12dc56490a300250306a8580c1154d030e78183db1df102f62cf81b12a822b6205ac0a321460282000c00101a5021e0008086815b00040d4403d800200f202fc00100bd005e0008016800f0004003405980020162014c00100510176000805c805f0004017400f8002003a055c00115c1029e000854e814700044bb40a18002166204fc0010895027600089b0813300045cc408f80024432045c00102110226000942a810700044934081800224a203dc00100f501fe00082c480fb000455a407980022a2a039c001153501be0008ab080db00045334069800229e2033c001156501360008aac809300043ed404580021f52021c0010fad010600087d8806b00041b4402780020f5a012c0450afe) (ReplayFast.packedGroup 6 0x2006c02100b200348688072801b012c0338689002a008400d808100b21dec1ca8ef31b5a15844c9800d0c0618042ff8cf7005a3374081803e8043005400d800300da016403c8021009600f40338689005201cc1ca83a700563bcc00985612b4a18a482640298042012c0338689002a020402c803d000601b403c81390036165404193eb058e0b6c01480330a4a33a2019c17f0b361ab424f402980be046419a854b0e4a178c0c0802d09c2163438494170b222eec01988cf11a2236442084032286202c18a879102b6185c3bc877725a2224a010c015003600a40074015800601b404080590e665504037858b002a01cc0bf818f02064344a01811927aa478c056806b00d253ec00c827d0d550056010804d002a019c02c954100de0e541ff868900ba3bcc29b853907a219bc016402180b255040378733000601b401080790a0200b402293ab00e50116a8080588043016439980212a0201ca010c01500b25504399802102820d4c14c806700de162c00980a11385008600a806700b25504037858b0fde046200ac0592a82467c014400380aa0c040018059010202ac014805d001e01f4010808100b205e49168015072a01cc3c1812d01ad008602c8081015601bc180964b023215140998501005a1ccc01480670b1601740bc8103024e045c01093bd1136227444f863b2392230c27a878f0e0a011403983cd10421e0c4fc937d1e6a31b4172867b0d22055c0aa86cd015a01ac153883f00d101161808059010202ac1ca805c8043028c06a80b48007000c0109541017d008602a8021008a50c4551911707260e6c081811d191a0462022c0930005008600180550b3e011408c802107f20144052801b278a02240164051800600841fc89f9079a015402281190c62040c2cf80a70cf60184016805101110186001802113f2167c1e680a70cf6011408c80550c62040c9e2801b00a31ccc1fc89f9079a05e491680150ed6164a010c045023201549e7889d113e230c4538631020657540018021154a321c1ea8a9f00a2006c280802d00c62cc434894de80a34f1484795d3013200b2010c119279e227445386310206272400d93c5211e00b438280210a090116b29800380aa000c08c805f225a4afc0168399008a592c00d4045865e1c24662847515ad000e1cb805510e6000c0308ad680070154099832d012215149e795d5129e22744528aa9239221740ad83e707da01ac1cc82a71a16338c543804500364f14001802c808b0d7432a8050800701543188103025a4f3c44e859f0a02006c022847520b2000c38285211e9e1b12030c04b28a6027407f8ada80ab478403c80550e8a0184025945301f202f2030d1e100f20e5c05991e100f22a4c02a8501005a422c452885d2c96046448c817900c2042c47580e5015e302c3448a9907323bcc3998be3014e1dac450947901b606aa030c0790a0200b484588a510ba592c08c806114b60392030c65506ba07ac280802d2116226c8a180a515321ec438387052c96046429f80b10bda1a0c35987451232245c0bc859d000a1a1c03081c709661c0c3b68519093e183406140b3a3c201e454980550a0200b4845889922da592c08c853f0b1a1d1448b800515120e4c95c83d30bda1c1ca9c810b01662a64966911101e647c43348213066e1cac063c65501874bdc77840b38a0200b4a9c89c9021502260bc859d0f0627e4428867f0112147cad0865a80ab006c8f080bf1526584444d9143016601e40bc93b11df200b4022805501262a2205fc179032e4ec400340b3a3c20e5c03c40abaa8202ca04cc70521aa004a04bc1a114e501fe3a2807f0e8a002c536915723422a8c022812e80ff586403f408ba80604640bf874527624344049802d04724f14077807f8016001a01ac00b03bd000600680010e8a025a000c00d00021c143a28709005a453477c8049026e00ba006c71f00031d1400680350002017cb2980988003030c055800d0002031c0008119018600342a5808b194500d60618001015602fc006874500fe00d406388c514de25ec1d080c5036200ec814407f818602ac006800100fe031e462810a80ff017c061800d0002031c03f80c514da0e842ec407f8186003400085432bd229bc539862b07ca0e641cd807f14c9031e3cd83a30bb206c44bd8a6e818702ac0008a7501862a1c0638a6112f61fdc540805f0231031e0618a87015629d400080bf018e017c8dd8a8114ee150c9f740c7815629d400080c3150e0e8c05f8745023200d49f89029079229da061c001001a2a0c0558a7512221d140618a610166594c6438a81023229f425a908f223e4b72061ca75017e1d144bd83a11502017c01d8035205102ae00080ab00be47a408c80c314c2581c6f18a7721a22a1a061c0ab0b3e003400080c307320f442ec81b081870004055859f001a030c46281b0818702ac8f4805f001a00043a2812921a22a940208a64815700343a2810e811b2a0453b8a87167e2982006c0ab001a0004063808d068e57947fe82a900162982046c001009602ac06380c3001a1d1408c854b01963ff4808901305e20b9c02280611ff230341e890df200a3efc1b9808c819704642a580ab009600041548b550d960f4c0468a86818702ac006804b00021d1406380cb01860652065c00d1402053481a86d515ce0114a4495be818f)))) (q (q (ReplayFast.packedGroup 5 0xcb4109801b0336042a00ac02d0a7e053c0088001000a005c00a802106760cb410983370036245c54c810b0caa1dd40258a93116e4aac0d391631de21c1c38586e08043005c008800122f60f9c0d8885500962a4c9898ad6802b005c0988014802f004400083a1074a2a6200ac19d0001004600a87370002000c00b85010692346401681190b1a0084536893d0046004476c833715020094551877b073a05dc08a402582fe0b4cae6857303ba02a2008c0150042005c000839300222a8a011c001072e008c38280151a3204640018017004229b40988501005a14fc2c6834900023b646b38151191e13d456b887d21a2432c8a08aa28047005c01080150a0200b42c687051a3204640018a6d026201ac40381030052011c39b800100461d743914023927a08040c74021802a1404016858d1a3204641a487450002000c02580bd004201ac011890b25e2383c09881031335008e014855725aa34641a48737004602540128e548053049c01b8194804b399c0a2804703aa1fc42bf898905da063a011d65f0aae4b5468c8349008e1cdc011875b045e118417f930b1f7215fc07881908047155c96a83490e6e0092010c001002a012c3a280bd2cbe155c96a80230041009666c80f1032206540be8cb9161d008e1a480230e6e0e5c078868903220654779817d161e014c0ee82e92451008e11e8e0e804300040258397013e01ec75d4017804200542808d190232008c008800314e62424000802d2116226c8a1889922da14e43a28005002e29940da8cf1034e37f41c983d325720cdc089872b0e4e1c2c3348a61018e29ba011c0010006005468c8501005a422c44c90cb0232011c01091970052005c93f817100460b5c5548001072e327437b850700e1008e00a8d190232000c280802d2116226486580210052005c93f8171004a162c1a48539113618ec7e181450e6e326c0ee821f00ca008a014c0110029009600a8d19023214040168349004200440988001211622648659197113a47242cf80031552023419b8947254a03b477493d5002601ac10780430206194c06c402180020e5c00080150a0200b484588992196346408c8021232e162c1a48539113618ec7e190d10e6e3be476c87bd066e2a9453b8c5705b2148416b864f102e307a010c001002a140401690d1000629941c98ef90f7a54e453740158002006c03f800f8002006c0058003001e022c532877b006a167c77c912b00921c14384802d004a4552007c0010016000c04b8a73005a0b349e98016801b012c00d80010676000c0068aa529c229ba006c0410136001a000c01500360164010800d001e023c0398395010a) (ReplayFast.packedGroup 4 0x214400e954100761534ab093eb0cfe0b6cad080e0803b0024000800314da063c0818630800f003c006800300120004276800714da484c3184007aa82001a006c0090002000c53295d514da5504006400f80120004196800f0eea0e8c3968678801f0004004832d000629cc4078aa902fe005c008814f0017068c00587050049002e00493b1001d002608c94030232002c02f8011000647fc08c800b00220004001801d153229cc554897b0582002400d400b801600a400d400b80420004001800b0056022c532402b8022000c000800b14c61c94197877b072649f437a88d480530084280802d00ee422c452885d0abe1ccc08e835f085a00041cb8029183e1a2460587731de60e648798b3080530044000800314de042ca0182c115490086001805f14da00445498029003601dc01080c48053000c02f8a6d00160002012c3970181003e0008397001d007e19683a10a7e16549dc908b01ee506c318801f02ea226442290cb009e054a007c02d0022000400a800f0042009454495890176006caa08a92804b003c00080192a82008e005801a80331e0c0008ef90796006415680871d75008605c8000801f04c40a7858d00220004010800f27da1cbc384801b2a8203140cd802e801f0044085804b005e2a4c0cd800e8043053c00880010676)) (q (ReplayFast.packedGroup 3 0x298c004800100162a4c9e7889902ba0034085800f019a15bc0098501072e0052009c919089e1a940648691151e37b4009400f80220014005800d0216001c0018a6307322d3c00b400d802200145498001000e000c531800d002e0e5c00c400d80020044001800500ae298a005c011000a000c5318009029e068c000859f009655040d880170339001e0088003000a298c004814f00022a24ac491970036432c44c93cf152655040138128800b000400380230016001c007800900020cb4002954129c22a8c00f91ae80170024001814f0002001c1d0817f065a00440054007801e166c001890b001a05fc3c18007005a) (q (ReplayFast.packedGroup 2 0x15e42bf80310002002c02d8ad28003000c0c8817d24ee001418891cd000e000400181b70071001e00380090329000603a800080170ad40004005800a0642004c117024e0344000400781d60002002c17f02fa06548e6821f15ce072caa58856800702dc000c0110002000c0028a630046001c00880050006) (ReplayFast.packedGroup 0 0x192770322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33709 : (runProg 6 (evenMask 217) (s33709,get4 s33709 0) p33709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h80 h87 h90 h94 h102 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7648,(R u1 Z3 1)⟩,⟨Z1000,Z4588,Z1000,Z1000⟩,⟨(R (R Z1677 u80 80) u94 94),Z5722,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2554 113),Z6961,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z179,Z3710,Z7846,Z179⟩,⟨(R u87 Z1180 87),(R Z4794 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 Z1981 102),(R Z6134 u94 94),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2731,(R (R Z7304 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z455,(R Z3973 u8 8),Z455,Z455⟩,⟨Z1360,Z4999,Z1360,Z1360⟩,⟨(R Z2204 u110 110),Z6482,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2937 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4192,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1509,Z5357,Z1509,Z1509⟩,⟨(R u109 Z2325 109),Z6791,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),Z7475,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7687 u64 64),(R u65 Z32 65)⟩,⟨Z1023,Z4652,Z1023,Z1023⟩,⟨Z1772,Z5771,Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z6998,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1198 87),(R Z4853 u8 8),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2021,(R (R Z6264 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2818,(R (R Z7321 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u90 Z499 90),(R Z4006 u8 8),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1409,Z5023,Z1409,Z1409⟩,⟨(R u107 Z2230 107),(R Z6577 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R (R Z7393 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z749 u16 16),Z4244,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,Z5386,Z1578,Z1578⟩,⟨(R Z2456 u64 64),(R Z6820 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3234 u64 64),(R Z7522 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7759,(R u65 Z67 65)⟩,⟨Z1041,Z4708,Z1041,Z1041⟩,⟨Z1847,Z5803,Z1847,Z1847⟩,⟨Z2661,Z7069,Z2661,Z2661⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3828,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1246,(R Z4873 u8 8),Z1246,Z1246⟩,⟨(R u102 Z2079 102),(R Z6316 u94 94),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2852,(R (R Z7337 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z548 107),(R Z4032 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1437 u26 26),Z5199,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2247 43),Z6674,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),Z7417,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u22 Z895 22),Z4474,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1608,Z5662,Z1608,Z1608⟩,⟨(R u49 Z2505 49),(R Z6862 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3297,Z7570,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7787 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1105 22),(R Z4768 u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1882,Z5976,Z1882,Z1882⟩,⟨Z2678,(R Z7193 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z380,Z3873,Z380,Z380⟩,⟨Z1306,Z4927,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6400 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2880,(R (R Z7357 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,⟨Z1456,Z5270,Z1456,Z1456⟩,⟨Z2294,(R (R Z6764 u16 16) u80 80),Z2294,Z2294⟩,⟨Z3096,Z7447,Z3096,Z3096⟩⟩,⟨⟨Z972,Z4528,Z972,Z972⟩,⟨Z1636,Z5694,Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3321,(R Z7601 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3434,(R Z7654 u94 94),(R u1 Z16 1)⟩,⟨Z1004,Z4598,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5738,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2558 113),Z6967,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z3716,Z186,Z186⟩,⟨(R u87 Z1184 87),(R Z4838 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R u102 Z1990 102) u110 110),Z6218,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R Z7308 u16 16) u80 80),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z3981 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1365,Z5005,Z1365,Z1365⟩,⟨(R u43 Z2212 43),(R Z6498 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 Z2958 62),(R (R Z7379 u16 16) u80 80),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u109 Z664 109),Z4214,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1515 u94 94),Z5362,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),(R Z6797 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3153 u126 126),(R Z7482 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7733 u94 94),(R u1 Z38 1)⟩,⟨Z1028,Z4672,Z1028,Z1028⟩,⟨Z1781,Z5776,Z1781,Z1781⟩,⟨Z2645,(R Z7007 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1212 22),(R Z4858 u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2046,(R (R Z6276 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R (R Z7325 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4010 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,Z5036,Z1413,Z1413⟩,⟨(R u107 Z2235 107),(R Z6586 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3015 43),Z7398,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z774 u80 80),Z4272,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1585,Z5404,Z1585,Z1585⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6828 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3241,(R Z7531 u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R Z7769 u94 94),(R u65 Z71 65)⟩,⟨(R u87 Z1083 87),(R Z4734 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1856,Z5810,Z1856,Z1856⟩,⟨Z2666,Z7103,Z2666,Z2666⟩⟩,⟨⟨Z331,Z3842,Z331,Z331⟩,⟨(R Z1275 u26 26),(R Z4886 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2085,Z6340,Z2085,Z2085⟩,⟨(R Z2861 u64 64),(R (R Z7341 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4038 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1443 90),Z5247,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2251 43),Z6694,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3073 u64 64),(R Z7422 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z929 90),Z4488,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u87 Z1612 87),Z5667,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),Z6876,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3307,Z7575,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R Z7791 u94 94),Z139⟩,⟨(R u22 Z1109 22),(R Z4775 u8 8),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1887,Z6014,Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R Z7263 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z395,Z3878,Z395,Z395⟩,⟨(R u90 Z1341 90),Z4940,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6428,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2884,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z614 u80 80),Z4098,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1464,Z5278,Z1464,Z1464⟩,⟨(R u45 Z2301 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3100,(R Z7453 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z986,Z4540,Z986,Z986⟩,⟨(R (R Z1649 u16 16) u64 64),Z5704,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6936,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,(R Z7611 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7658 u94 94),(R u65 Z21 65)⟩,⟨Z1009,Z4604,Z1009,Z1009⟩,⟨Z1731,Z5746,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6978,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z3735,Z190,Z190⟩,⟨(R u87 Z1188 87),(R Z4843 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R u102 Z1995 102) u110 110),(R (R Z6242 u16 16) u80 80),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2787,(R (R Z7312 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z3986 u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1382,Z5011,Z1382,Z1382⟩,⟨(R u43 Z2221 43),(R Z6534 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u90 Z2982 90),(R (R Z7385 u16 16) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),Z4219,(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨(R u22 Z1521 22),Z5369,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6805 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7489,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R Z7737 u94 94),(R u1 Z43 1)⟩,⟨Z1032,Z4684,Z1032,Z1032⟩,⟨(R u107 Z1818 107),Z5783,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2649,(R (R Z7053 u16 16) u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z275 78),Z3794,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4863 u8 8),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2054,(R (R Z6288 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2834,(R (R Z7329 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z519 43),(R Z4016 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1421,Z5046,Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R (R Z6597 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),Z7406,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4280,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1600 87),Z5411,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6844,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3252,Z7542,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z7773 u94 94),(R u1 Z91 1)⟩,⟨(R u22 Z1097 22),(R Z4741 u8 8),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1867,Z5843,Z1867,Z1867⟩,⟨Z2670,Z7148,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z336 87),Z3859,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1280,(R Z4893 u8 8),Z1280,Z1280⟩,⟨(R u102 Z2089 102),Z6354,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2866 u64 64),(R (R Z7345 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z579,(R Z4047 u8 8),Z579,Z579⟩,⟨Z1448,Z5253,Z1448,Z1448⟩,⟨(R u107 Z2271 107),(R Z6710 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3077 u64 64),Z7428,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4498,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1616 87),Z5673,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3311 u126 126),Z7591,(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩⟩,⟨⟨⟨Z165,Z3660,Z7804,Z165⟩,⟨(R u22 Z1113 22),(R Z4781 u8 8),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6054,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2712 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3882,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1348 90),Z4946,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,Z6450,Z2176,Z2176⟩,⟨Z2888,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2888,Z2888⟩⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,⟨Z1471,Z5282,Z1471,Z1471⟩,⟨(R u45 Z2311 45),Z6779,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3104,(R Z7457 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z992,Z4554,Z992,Z992⟩,⟨Z1658,Z5712,Z1658,Z1658⟩,⟨(R u49 Z2529 49),Z6942,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,(R Z7626 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R Z7672 u64 64),(R u65 Z26 65)⟩,⟨Z1019,Z4617,Z1019,Z1019⟩,⟨Z1755,Z5757,Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z6994,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1193 87),(R Z4848 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2012,(R (R Z6252 u16 16) u80 80),Z2012,Z2012⟩,⟨(R Z2809 u23 23),(R (R Z7317 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4002 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,Z5017,Z1394,Z1394⟩,⟨(R u107 Z2226 107),Z6560,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2992 90),(R (R Z7389 u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z738,Z4232,Z738,Z738⟩,⟨Z1572,Z5381,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6813,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7500 u64 64),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,Z7750,(R u65 Z63 65)⟩,⟨Z1037,Z4695,Z1037,Z1037⟩,⟨Z1833,Z5798,Z1833,Z1833⟩,⟨Z2653,(R (R Z7062 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3823,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u87 Z1235 87),(R Z4869 u8 8),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R (R Z2072 u8 8) u38 38),Z6300,(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨Z2844,(R (R Z7333 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z531 43),(R Z4026 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1431,Z5053,Z1431,Z1431⟩,⟨(R u43 Z2243 43),Z6616,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),Z7411,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4296,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,Z5654,Z1604,Z1604⟩,⟨(R u49 Z2495 49),(R Z6851 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3262,Z7558,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7782 u94 94),(R u65 Z116 65)⟩,⟨(R u22 Z1101 22),(R Z4746 u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1878,Z5863,Z1878,Z1878⟩,⟨Z2674,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2674,Z2674⟩⟩,⟨⟨Z344,Z3863,Z344,Z344⟩,⟨(R u90 Z1286 90),(R Z4898 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2093,Z6384,Z2093,Z2093⟩,⟨Z2873,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2873,Z2873⟩⟩,⟨⟨Z589,Z4060,Z589,Z589⟩,⟨(R u90 Z1452 90),Z5259,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2275 107),Z6733,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3087,Z7432,Z3087,Z3087⟩⟩,⟨⟨(R u87 Z968 87),Z4514,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1625,Z5677,Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3315,(R Z7596 u64 64),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z175,Z3686,(R Z7829 u64 64),Z175⟩,⟨(R u87 Z1176 87),(R Z4789 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u102 Z1973 102),Z6094,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2719 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4993,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2196,Z6464,Z2196,Z2196⟩,⟨Z2892,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4117,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1503,Z5352,Z1503,Z1503⟩,⟨(R u109 Z2321 109),(R Z6784 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7464,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z996,Z4574,Z996,Z996⟩,⟨(R Z1673 u94 94),Z5718,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2550 113),Z6949,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R Z7634 u94 94),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R Z7651 u64 64),(R u1 Z8 1)⟩,⟨Z1001,Z4594,Z1001,Z1001⟩,⟨Z1678,Z5724,Z1678,Z1678⟩,⟨(R u113 Z2555 113),(R Z6962 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z181,Z3712,(R Z7848 u64 64),Z181⟩,⟨(R u87 Z1181 87),(R Z4795 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u102 Z1982 102),(R Z6136 u94 94),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2734,(R (R Z7305 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z459,(R Z3974 u8 8),Z459,Z459⟩,⟨Z1361,Z5001,Z1361,Z1361⟩,⟨Z2205,Z6486,Z2205,Z2205⟩,⟨Z2942,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),Z4206,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1510,Z5358,Z1510,Z1510⟩,⟨(R u109 Z2326 109),(R Z6792 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3147 109),(R Z7478 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7693,(R u65 Z34 65)⟩,⟨Z1024,Z4656,Z1024,Z1024⟩,⟨(R u102 Z1774 102),Z5773,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2617 113),(R Z7003 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1199 87),(R Z4854 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2022,(R (R Z6265 u16 16) u80 80),Z2022,Z2022⟩,⟨(R u87 Z2820 87),(R (R Z7322 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z500,(R Z4007 u8 8),Z500,Z500⟩,⟨Z1410,Z5024,Z1410,Z1410⟩,⟨(R u107 Z2232 107),(R Z6581 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3007 43),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z750,Z4252,Z750,Z750⟩,⟨Z1579,Z5389,Z1579,Z1579⟩,⟨(R Z2457 u16 16),Z6821,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3235 u64 64),Z7526,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7762 u64 64),(R u65 Z68 65)⟩,⟨Z1042,Z4712,Z1042,Z1042⟩,⟨Z1849,Z5806,Z1849,Z1849⟩,⟨Z2663,(R Z7073 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z328,Z3829,Z328,Z328⟩,⟨Z1247,(R Z4875 u8 8),Z1247,Z1247⟩,⟨Z2082,Z6320,Z2082,Z2082⟩,⟨Z2853,(R (R Z7338 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z551 107),(R Z4034 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1440 90),Z5204,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2248 43),Z6680,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3047,Z7418,Z3047,Z3047⟩⟩,⟨⟨(R Z907 u26 26),Z4476,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u87 Z1609 87),Z5663,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2506 113),Z6869,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3298,Z7572,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7788 u94 94),(R u65 Z127 65)⟩,⟨(R u22 Z1106 22),(R Z4772 u8 8),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1884,(R Z5994 u94 94),Z1884,Z1884⟩,⟨Z2679,(R Z7201 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z383,Z3874,Z383,Z383⟩,⟨(R u90 Z1335 90),Z4928,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6404,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2881,(R (R Z7358 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z606,Z4086,Z606,Z606⟩,⟨Z1457,Z5271,Z1457,Z1457⟩,⟨(R u45 Z2297 45),(R (R Z6766 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3097,Z7448,Z3097,Z3097⟩⟩,⟨⟨(R u87 Z979 87),Z4529,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1646 u16 16),Z5698,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2522,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2522,Z2522⟩,⟨Z3322,(R Z7602 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R Z7655 u94 94),(R u1 Z18 1)⟩,⟨Z1005,Z4599,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5739,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,(R Z6970 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z187,Z3719,Z187,Z187⟩,⟨(R u87 Z1185 87),(R Z4839 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R Z6234 u16 16) u80 80),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u102 Z2763 102),(R (R Z7309 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z3982 u8 8),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1367,Z5006,Z1367,Z1367⟩,⟨(R u43 Z2213 43),Z6513,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 Z2963 62),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u78 Z702 78),Z4216,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1516 u94 94),Z5363,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6801,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 Z3163 62),Z7483,(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z7734 u94 94),(R u1 Z39 1)⟩,⟨Z1029,Z4674,Z1029,Z1029⟩,⟨(R u43 Z1789 43),Z5778,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2646,(R (R Z7008 u64 64) u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1214 22),(R Z4859 u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2047,(R (R Z6278 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R (R Z7326 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4011 u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1418,Z5042,Z1418,Z1418⟩,⟨(R u107 Z2236 107),(R Z6590 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3016 43),Z7399,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z775 u80 80),Z4274,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1588,Z5405,Z1588,Z1588⟩,⟨Z2478,(R Z6839 u94 94),Z2478,Z2478⟩,⟨Z3242,(R Z7533 u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z87,Z3585,(R Z7770 u94 94),Z87⟩,⟨(R u87 Z1084 87),(R Z4735 u8 8),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1858,Z5811,Z1858,Z1858⟩,⟨Z2667,(R Z7136 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z332 87),Z3847,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1276 u26 26),(R Z4889 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u102 Z2086 102),Z6342,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2862 u64 64),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4039 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1445,Z5248,Z1445,Z1445⟩,⟨(R u43 Z2252 43),(R Z6698 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3074 u64 64),Z7424,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z932 u86 86),Z4492,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u87 Z1613 87),Z5668,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),(R Z6877 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3308,(R Z7577 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z141,Z3652,(R (R Z7793 u64 64) u94 94),Z141⟩,⟨(R u22 Z1110 22),(R Z4778 u8 8),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1888,Z6020,Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z7289 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3879,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u90 Z1342 90),Z4941,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6434,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2885,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z615,Z4100,Z615,Z615⟩,⟨Z1466,Z5279,Z1466,Z1466⟩,⟨(R u45 Z2308 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3101,(R Z7454 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z989,Z4544,Z989,Z989⟩,⟨(R (R Z1650 u16 16) u64 64),Z5708,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6937 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3326,(R Z7617 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R (R Z7659 u64 64) u94 94),(R u65 Z23 65)⟩,⟨Z1016,Z4608,Z1016,Z1016⟩,⟨Z1745,Z5754,Z1745,Z1745⟩,⟨(R u49 Z2588 49),Z6980,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z191,Z3737,Z191,Z191⟩,⟨(R u87 Z1189 87),(R Z4844 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1996,(R (R Z6244 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2795,(R (R Z7314 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z486 78),(R Z3987 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1383,Z5012,Z1383,Z1383⟩,⟨(R u43 Z2222 43),Z6550,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,(R (R Z7386 u16 16) u80 80),Z2986,Z2986⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4220,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u62 Z1523 62),Z5372,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6806,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7492 u94 94),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R Z7739 u94 94),(R u1 Z44 1)⟩,⟨Z1033,Z4692,Z1033,Z1033⟩,⟨(R u107 Z1819 107),Z5785,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,(R (R Z7056 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z3799,(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨(R u87 Z1232 87),(R Z4864 u8 8),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2055,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2055,Z2055⟩,⟨Z2840,(R (R Z7330 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),(R Z4022 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1422,Z5047,Z1422,Z1422⟩,⟨(R u107 Z2240 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),Z7407,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4286,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,Z5412,Z1601,Z1601⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6847 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3258,Z7552,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R (R Z7775 u64 64) u94 94),(R u1 Z100 1)⟩,⟨(R u22 Z1098 22),(R Z4742 u8 8),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1870,Z5853,Z1870,Z1870⟩,⟨Z2671,(R Z7169 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u87 Z340 87),Z3860,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1281 90),(R Z4894 u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u102 Z2090 102),Z6356,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2867,(R (R Z7348 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),(R Z4048 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1449,Z5254,Z1449,Z1449⟩,⟨(R u107 Z2272 107),(R Z6712 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3078 u64 64),Z7429,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z960,Z4500,Z960,Z960⟩,⟨Z1617,Z5674,Z1617,Z1617⟩,⟨(R u113 Z2514 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3312 u126 126),Z7592,(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩⟩,⟨⟨⟨Z172,Z3680,Z7812,Z172⟩,⟨(R u22 Z1114 22),(R Z4783 u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6062,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2713 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1349 90),Z4949,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,Z6454,Z2177,Z2177⟩,⟨Z2889,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u45 Z631 45),Z4106,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1477,Z5284,Z1477,Z1477⟩,⟨(R u45 Z2312 45),Z6780,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R Z7458 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z993,Z4556,Z993,Z993⟩,⟨Z1660,Z5713,Z1660,Z1660⟩,⟨(R u49 Z2530 49),Z6944,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,Z7627,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7677 u64 64),(R u65 Z27 65)⟩,⟨Z1020,Z4618,Z1020,Z1020⟩,⟨(R Z1756 u38 38),Z5758,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2603 113),Z6995,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3759,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1194 87),(R Z4849 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2017,(R (R Z6256 u16 16) u80 80),Z2017,Z2017⟩,⟨(R Z2810 u23 23),(R (R Z7318 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4003 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1395,Z5018,Z1395,Z1395⟩,⟨(R u107 Z2227 107),(R Z6568 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2993 u126 126),(R (R Z7390 u16 16) u80 80),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4236,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,Z5383,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6814,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3211,(R Z7503 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R Z7753 u64 64),(R u65 Z64 65)⟩,⟨Z1038,Z4696,Z1038,Z1038⟩,⟨Z1837,Z5799,Z1837,Z1837⟩,⟨Z2654,(R (R Z7064 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,⟨(R u87 Z1236 87),(R Z4870 u8 8),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u102 Z2076 102),Z6302,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2846,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z542 107),(R Z4028 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1432,Z5196,Z1432,Z1432⟩,⟨(R u43 Z2244 43),(R Z6628 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),Z7413,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4300,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,Z5657,Z1605,Z1605⟩,⟨(R u49 Z2496 49),(R Z6852 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3263,(R Z7563 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7783 u94 94),(R u65 Z117 65)⟩,⟨(R u22 Z1102 22),(R Z4747 u8 8),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1879,Z5865,Z1879,Z1879⟩,⟨Z2675,(R (R Z7183 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨(R u87 Z345 87),Z3864,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1287 90),(R Z4900 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2094,Z6386,Z2094,Z2094⟩,⟨Z2875,(R (R Z7354 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z590 u16 16),Z4076,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1453 90),Z5261,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2276 107),Z6734,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,(R Z7433 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u87 Z969 87),Z4516,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1626,Z5679,Z1626,Z1626⟩,⟨(R u113 Z2518 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3316 u126 126),(R Z7597 u94 94),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z176,Z3691,Z7834,Z176⟩,⟨(R u87 Z1177 87),(R Z4790 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z1975 102),(R Z6098 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2720 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3894 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4996,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2201,Z6470,Z2201,Z2201⟩,⟨(R u49 Z2902 49),(R (R Z7371 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4119,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1505,Z5353,Z1505,Z1505⟩,⟨(R u109 Z2322 109),Z6788,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7467 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z997,Z4576,Z997,Z997⟩,⟨(R (R Z1674 u80 80) u94 94),Z5719,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),Z6955,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,(R Z7642 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3432,(R Z7652 u94 94),(R u1 Z11 1)⟩,⟨Z1002,Z4596,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5732,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),Z6965,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z3713,(R Z7851 u64 64),Z184⟩,⟨(R u87 Z1182 87),(R Z4796 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u102 Z1985 102),(R (R Z6172 u16 16) u80 80),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u62 Z2736 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z463,(R Z3975 u8 8),Z463,Z463⟩,⟨Z1362,Z5002,Z1362,Z1362⟩,⟨(R Z2206 u110 110),(R Z6490 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2946,(R (R Z7377 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z660 109),Z4208,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1513 u94 94),Z5359,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2327 109),Z6793,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),Z7479,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z7703 u94 94),Z35⟩,⟨Z1026,Z4660,Z1026,Z1026⟩,⟨(R u102 Z1775 102),Z5774,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2626,(R Z7004 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),Z3764,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1200 87),(R Z4855 u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2043,(R (R Z6268 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2821,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u90 Z501 90),(R Z4008 u8 8),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1411,Z5026,Z1411,Z1411⟩,⟨(R u107 Z2233 107),(R Z6582 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z772 u80 80),Z4266,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1582,Z5400,Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),Z6824,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),Z7527,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R Z7765 u64 64),(R u65 Z69 65)⟩,⟨(R Z1068 u23 23),Z4720,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1850,Z5807,Z1850,Z1850⟩,⟨Z2664,Z7078,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z329 87),Z3830,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1253 u86 86),(R Z4883 u8 8),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2083,Z6332,Z2083,Z2083⟩,⟨Z2856,(R (R Z7339 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z554 107),(R Z4035 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1441 90),Z5205,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2249 43),(R Z6688 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3052,Z7419,Z3052,Z3052⟩⟩,⟨⟨(R u90 Z923 90),Z4478,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1610,Z5665,Z1610,Z1610⟩,⟨(R u113 Z2507 113),Z6874,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3299,Z7573,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7789 u94 94),(R u65 Z128 65)⟩,⟨(R u22 Z1107 22),(R Z4773 u8 8),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1885,(R Z5996 u94 94),Z1885,Z1885⟩,⟨Z2680,(R Z7229 u94 94),Z2680,Z2680⟩⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,⟨(R u90 Z1336 90),Z4933,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6416 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,(R (R Z7359 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z612 u80 80),Z4088,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1458,Z5273,Z1458,Z1458⟩,⟨(R u45 Z2299 45),(R (R Z6767 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3098,Z7449,Z3098,Z3098⟩⟩,⟨⟨(R u87 Z980 87),Z4532,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1647 u64 64),Z5701,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2523 49),Z6933,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3323,(R (R Z7604 u64 64) u94 94),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R Z7656 u94 94),(R u65 Z19 65)⟩,⟨Z1007,Z4600,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5742,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z6972,Z2575,Z2575⟩⟩,⟨⟨Z188,Z3722,Z188,Z188⟩,⟨(R u87 Z1186 87),(R Z4840 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R u102 Z1993 102) u110 110),(R (R Z6236 u16 16) u80 80),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u102 Z2772 102),(R (R Z7310 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z483 u26 26),(R Z3983 u8 8),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1371,Z5007,Z1371,Z1371⟩,⟨(R u43 Z2214 43),Z6518,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2970 u26 26),(R (R Z7383 u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4217,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R Z1517 u94 94),Z5364,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6802,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 Z3165 62),(R Z7485 u64 64),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z7735 u94 94),(R u1 Z40 1)⟩,⟨Z1030,Z4676,Z1030,Z1030⟩,⟨(R u43 Z1801 43),Z5779,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2647,Z7027,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1216 22),(R Z4861 u8 8),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2048,(R (R Z6280 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u87 Z2831 87),(R (R Z7327 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4012 u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1419,Z5043,Z1419,Z1419⟩,⟨(R u107 Z2237 107),(R Z6594 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),Z7401,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z776,Z4276,Z776,Z776⟩,⟨Z1591,Z5407,Z1591,Z1591⟩,⟨(R Z2482 u110 110),Z6841,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3244,(R Z7534 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7771 u94 94),Z88⟩,⟨(R Z1093 u86 86),(R Z4739 u8 8),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1859,Z5813,Z1859,Z1859⟩,⟨Z2668,(R Z7141 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,⟨(R Z1278 u26 26),(R Z4890 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u102 Z2087 102),(R Z6346 u64 64),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2864 u64 64),(R (R Z7343 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z559,(R Z4040 u8 8),Z559,Z559⟩,⟨Z1446,Z5249,Z1446,Z1446⟩,⟨(R u107 Z2269 107),(R Z6700 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3075 u64 64),(R Z7425 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4494,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1614,Z5669,Z1614,Z1614⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3309,(R Z7588 u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z161,Z3654,(R (R Z7795 u64 64) u94 94),Z161⟩,⟨(R u22 Z1111 22),(R Z4779 u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1889,(R Z6028 u64 64),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3880,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 Z1343 90),Z4942,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2155,Z6440,Z2155,Z2155⟩,⟨Z2886,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R Z616 u80 80),Z4101,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1467,Z5280,Z1467,Z1467⟩,⟨(R u45 Z2309 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3102,(R Z7455 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z990,Z4550,Z990,Z990⟩,⟨(R (R Z1651 u16 16) u64 64),Z5710,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6940,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3328,Z7619,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7663,(R u65 Z24 65)⟩,⟨Z1017,Z4610,Z1017,Z1017⟩,⟨Z1746,Z5755,Z1746,Z1746⟩,⟨(R u49 Z2590 49),(R Z6981 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z192,Z3739,Z192,Z192⟩,⟨(R u87 Z1190 87),(R Z4845 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,(R (R Z6246 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2801,(R (R Z7315 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u90 Z488 90),(R Z3988 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1384,Z5015,Z1384,Z1384⟩,⟨(R u43 Z2224 43),Z6554,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2987 90),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),Z4226,(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5376,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6808,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7496,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R (R Z7740 u64 64) u94 94),(R u1 Z45 1)⟩,⟨Z1034,Z4693,Z1034,Z1034⟩,⟨(R u107 Z1828 107),Z5796,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,(R (R Z7058 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z284 78),Z3800,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1233 87),(R Z4865 u8 8),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2057,Z6296,Z2057,Z2057⟩,⟨Z2841,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z525 43),(R Z4023 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1423,Z5050,Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3033 107),Z7408,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4288,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1602,Z5416,Z1602,Z1602⟩,⟨(R Z2486 u80 80),(R Z6848 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3260,Z7553,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R Z7777 u94 94),(R u1 Z101 1)⟩,⟨(R u22 Z1099 22),(R Z4744 u8 8),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1875,Z5854,Z1875,Z1875⟩,⟨Z2672,(R (R Z7175 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨Z341,Z3861,Z341,Z341⟩,⟨(R u90 Z1283 90),(R Z4895 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u102 Z2091 102),(R Z6366 u94 94),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2868,(R (R Z7349 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z587 u16 16),Z4056,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1450 90),Z5257,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2273 107),Z6716,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3083,Z7430,Z3083,Z3083⟩⟩,⟨⟨(R Z962 u23 23),Z4504,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1618 87),Z5675,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3313 u126 126),Z7593,(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩⟩,⟨⟨⟨Z173,Z3683,(R Z7814 u64 64),Z173⟩,⟨(R u22 Z1115 22),(R Z4787 u8 8),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6066 u94 94),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1353 90),Z4991,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R Z6458 u94 94),Z2178,Z2178⟩,⟨Z2890,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u45 Z633 45),Z4108,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1489,Z5303,Z1489,Z1489⟩,⟨(R u109 Z2319 109),Z6781,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7459 u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z994,Z4564,Z994,Z994⟩,⟨Z1669,Z5714,Z1669,Z1669⟩,⟨(R u49 Z2532 49),(R Z6945 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3352,(R Z7629 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7684 u64 64),(R u65 Z29 65)⟩,⟨Z1021,Z4619,Z1021,Z1021⟩,⟨(R u102 Z1768 102),Z5760,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2605 113),Z6996,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1196 87),(R Z4850 u8 8),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2018,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2018,Z2018⟩,⟨Z2815,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4004 u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1407,Z5020,Z1407,Z1407⟩,⟨(R u107 Z2228 107),(R Z6569 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4238,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,Z5384,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6815,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3229,Z7507,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,Z7755,(R u65 Z65 65)⟩,⟨Z1039,Z4700,Z1039,Z1039⟩,⟨Z1840,Z5801,Z1840,Z1840⟩,⟨Z2659,(R (R Z7065 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨Z315,Z3826,Z315,Z315⟩,⟨(R u87 Z1237 87),(R Z4871 u8 8),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u102 Z2077 102),Z6304,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2847,(R (R Z7335 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z545 107),(R Z4030 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1433,Z5197,Z1433,Z1433⟩,⟨(R u43 Z2245 43),Z6658,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),(R Z7414 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1606 87),Z5658,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2500 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3295,Z7568,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R Z7784 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1103 22),(R Z4748 u8 8),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1880,(R (R Z5968 u16 16) u80 80),Z1880,Z1880⟩,⟨Z2676,(R (R Z7184 u16 16) u80 80),Z2676,Z2676⟩⟩,⟨⟨(R u87 Z346 87),Z3866,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1290 90),(R Z4902 u8 8),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2095,Z6392,Z2095,Z2095⟩,⟨Z2877,(R (R Z7355 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z591 u16 16),Z4078,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1454 90),Z5267,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2277 107),Z6735,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3090,(R Z7444 u94 94),Z3090,Z3090⟩⟩,⟨⟨Z970,Z4518,Z970,Z970⟩,⟨Z1627,Z5688,Z1627,Z1627⟩,⟨(R u113 Z2519 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R Z7599 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z177,Z3707,(R Z7839 u64 64),Z177⟩,⟨(R u87 Z1178 87),(R Z4792 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z1976 102),(R (R Z6108 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2725 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3895 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4997,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R Z2202 u110 110),Z6476,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2924 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4120,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1506,Z5354,Z1506,Z1506⟩,⟨(R u109 Z2323 109),Z6789,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),(R Z7473 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z998,Z4578,Z998,Z998⟩,⟨(R (R Z1675 u80 80) u94 94),Z5720,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2552 113),(R Z6958 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z7643 u94 94),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3433,(R Z7653 u94 94),(R u1 Z14 1)⟩,⟨Z1003,Z4597,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5737,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),Z6966,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3715,Z185,Z185⟩,⟨(R u87 Z1183 87),(R Z4798 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u102 Z1988 102),(R Z6198 u94 94),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R Z7307 u16 16) u80 80),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨Z474,(R Z3976 u8 8),Z474,Z474⟩,⟨Z1364,Z5003,Z1364,Z1364⟩,⟨(R u43 Z2211 43),(R Z6492 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u62 Z2952 62),(R (R Z7378 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u109 Z663 109),Z4212,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1514 u94 94),Z5360,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6794,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u109 Z3151 109),Z7480,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z7723,(R u1 Z37 1)⟩,⟨Z1027,Z4664,Z1027,Z1027⟩,⟨(R u102 Z1776 102),Z5775,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2628,(R Z7005 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R Z4856 u8 8),Z1201,Z1201⟩,⟨Z2044,(R (R Z6272 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u87 Z2822 87),(R (R Z7324 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4009 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1412,Z5028,Z1412,Z1412⟩,⟨(R u107 Z2234 107),(R Z6584 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3011 43),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z773 u80 80),Z4268,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1584,Z5403,Z1584,Z1584⟩,⟨(R (R Z2459 u16 16) u64 64),Z6825,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,(R Z7530 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R Z7767 u64 64),(R u65 Z70 65)⟩,⟨(R u87 Z1082 87),Z4728,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1853,Z5808,Z1853,Z1853⟩,⟨Z2665,(R Z7098 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z330,Z3831,Z330,Z330⟩,⟨Z1254,(R Z4885 u8 8),Z1254,Z1254⟩,⟨Z2084,Z6334,Z2084,Z2084⟩,⟨Z2859,(R (R Z7340 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z556 107),(R Z4036 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1442 90),Z5207,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2250 43),Z6690,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3067,Z7420,Z3067,Z3067⟩⟩,⟨⟨(R u90 Z924 90),Z4480,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1611,Z5666,Z1611,Z1611⟩,⟨(R u113 Z2508 113),Z6875,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3300,Z7574,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R (R Z7790 u64 64) u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z1108 22),(R Z4774 u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1886,Z6012,Z1886,Z1886⟩,⟨Z2681,(R Z7258 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z392,Z3876,Z392,Z392⟩,⟨(R u90 Z1337 90),Z4936,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6420,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2883,(R (R Z7360 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z613 u80 80),Z4096,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1459,Z5276,Z1459,Z1459⟩,⟨(R u45 Z2300 45),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3099,(R Z7452 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u87 Z981 87),Z4536,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5702,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6934,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z7608,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7657 u94 94),(R u65 Z20 65)⟩,⟨Z1008,Z4602,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5743,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6973 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z3733,Z189,Z189⟩,⟨(R u87 Z1187 87),(R Z4842 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R u102 Z1994 102) u110 110),(R (R Z6240 u16 16) u80 80),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (R Z7311 u16 16) u80 80) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z3984 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1381,Z5008,Z1381,Z1381⟩,⟨(R u43 Z2218 43),(R Z6533 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2976 90),(R (R Z7384 u16 16) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4218,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1518,Z5367,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6803,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u62 Z3176 62),(R Z7487 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R Z7736 u94 94),(R u1 Z41 1)⟩,⟨Z1031,Z4680,Z1031,Z1031⟩,⟨(R u107 Z1815 107),Z5782,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z7033 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨Z1219,(R Z4862 u8 8),Z1219,Z1219⟩,⟨Z2049,(R (R Z6284 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u87 Z2833 87),(R (R Z7328 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z512,(R Z4015 u8 8),Z512,Z512⟩,⟨Z1420,Z5044,Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R Z6596 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3019 43),(R Z7402 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4278,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1599,Z5408,Z1599,Z1599⟩,⟨(R (R Z2483 u80 80) u110 110),Z6843,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3250,(R (R Z7538 u64 64) u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7772 u94 94),(R u1 Z89 1)⟩,⟨(R u22 Z1096 22),(R Z4740 u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1862,Z5815,Z1862,Z1862⟩,⟨Z2669,(R (R Z7144 u64 64) u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u87 Z334 87),Z3858,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1279 u26 26),(R Z4891 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u102 Z2088 102),(R Z6348 u64 64),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2865 u64 64),(R (R (R Z7344 u16 16) u80 80) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z565,(R Z4046 u8 8),Z565,Z565⟩,⟨Z1447,Z5251,Z1447,Z1447⟩,⟨(R u107 Z2270 107),(R Z6708 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3076,Z7426,Z3076,Z3076⟩⟩,⟨⟨(R Z958 u23 23),Z4496,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1615 87),Z5671,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),Z6891,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3310,Z7590,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3656,(R (R Z7796 u64 64) u94 94),(R Z164 u8 8)⟩,⟨(R u22 Z1112 22),(R Z4780 u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1890,(R (R Z6040 u16 16) u80 80),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3881,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1347 90),Z4943,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,(R Z6448 u64 64),Z2175,Z2175⟩,⟨Z2887,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R Z617 u80 80),Z4103,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1468,Z5281,Z1468,Z1468⟩,⟨(R u45 Z2310 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3103,(R Z7456 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z991,Z4552,Z991,Z991⟩,⟨Z1656,Z5711,Z1656,Z1656⟩,⟨(R u49 Z2528 49),Z6941,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3337,Z7623,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z7666 u64 64),(R u65 Z25 65)⟩,⟨Z1018,Z4612,Z1018,Z1018⟩,⟨(R Z1754 u38 38),Z5756,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2591 49),(R Z6992 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z193,Z3756,Z193,Z193⟩,⟨(R u87 Z1192 87),(R Z4846 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2009,(R (R Z6248 u16 16) u80 80),Z2009,Z2009⟩,⟨Z2804,(R (R Z7316 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4001 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1385,Z5016,Z1385,Z1385⟩,⟨(R u43 Z2225 43),Z6558,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2988 90),(R (R Z7388 u16 16) u80 80),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z724,Z4228,Z724,Z724⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5379,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7497,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,Z7744,(R u65 Z62 65)⟩,⟨Z1036,Z4694,Z1036,Z1036⟩,⟨(R u107 Z1830 107),Z5797,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2652,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3818,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u87 Z1234 87),(R Z4867 u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2066,Z6298,Z2066,Z2066⟩,⟨Z2843,(R (R Z7332 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z530 43),(R Z4024 u8 8),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1430,Z5051,Z1430,Z1430⟩,⟨Z2242,Z6609,Z2242,Z2242⟩,⟨(R u107 Z3035 107),(R Z7410 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4292,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1603 87),Z5653,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2490 49),(R Z6849 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3261,Z7557,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R (R Z7781 u64 64) u94 94),(R u65 Z115 65)⟩,⟨(R u22 Z1100 22),(R Z4745 u8 8),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1876,Z5856,Z1876,Z1876⟩,⟨Z2673,(R (R Z7176 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z343 87),Z3862,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1284 90),(R Z4897 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2092,(R Z6368 u94 94),Z2092,Z2092⟩,⟨Z2870,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z588 u16 16),Z4058,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1451 90),Z5258,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2274 107),Z6721,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3085,Z7431,Z3085,Z3085⟩⟩,⟨⟨(R u87 Z967 87),Z4512,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1621,Z5676,Z1621,Z1621⟩,⟨(R u113 Z2516 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3314 u126 126),Z7594,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨Z174,Z3684,(R Z7816 u64 64),Z174⟩,⟨(R u87 Z1175 87),(R Z4788 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1931 109),Z6086,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4992,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2179,(R Z6460 u94 94),Z2179,Z2179⟩,⟨Z2891,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u45 Z634 45),Z4112,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1490,Z5307,Z1490,Z1490⟩,⟨(R u109 Z2320 109),Z6783,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7460 u64 64) u94 94),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z995,Z4572,Z995,Z995⟩,⟨(R (R Z1672 u80 80) u94 94),Z5716,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2549 113),Z6946,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z7632 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3493,(R Z7686 u64 64),(R u65 Z30 65)⟩,⟨Z1022,Z4620,Z1022,Z1022⟩,⟨(R u102 Z1769 102),Z5768,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2614 113),Z6997,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1197 87),(R Z4852 u8 8),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2020,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R (R Z7320 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4005 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1408,Z5022,Z1408,Z1408⟩,⟨(R u107 Z2229 107),(R Z6572 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3002 43),(R (R Z7392 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4240,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,Z5385,Z1576,Z1576⟩,⟨Z2435,(R Z6817 u64 64),Z2435,Z2435⟩,⟨(R Z3232 u64 64),(R Z7511 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R Z7758 u64 64),(R u65 Z66 65)⟩,⟨Z1040,Z4706,Z1040,Z1040⟩,⟨Z1841,Z5802,Z1841,Z1841⟩,⟨Z2660,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z318,Z3827,Z318,Z318⟩,⟨Z1244,(R Z4872 u8 8),Z1244,Z1244⟩,⟨(R u102 Z2078 102),(R Z6314 u94 94),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2850,(R (R Z7336 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z547 107),(R Z4031 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1435 u26 26),Z5198,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2246 43),Z6662,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3044 107),Z7415,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z883,Z4472,Z883,Z883⟩,⟨(R u87 Z1607 87),Z5659,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2502 49),Z6859,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3296,(R Z7569 u94 94),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R (R Z7786 u64 64) u94 94),(R u65 Z125 65)⟩,⟨(R u22 Z1104 22),(R Z4750 u8 8),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1881,Z5972,Z1881,Z1881⟩,⟨Z2677,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z348,Z3868,Z348,Z348⟩,⟨Z1293,Z4925,Z1293,Z1293⟩,⟨Z2100,Z6394,Z2100,Z2100⟩,⟨Z2879,(R (R Z7356 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,⟨(R u90 Z1455 90),Z5268,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2278 107),Z6743,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3091,Z7445,Z3091,Z3091⟩⟩,⟨⟨Z971,Z4520,Z971,Z971⟩,⟨Z1630,Z5693,Z1630,Z1630⟩,⟨(R u113 Z2520 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3319,(R Z7600 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z178,Z3708,(R Z7845 u64 64),Z178⟩,⟨(R u87 Z1179 87),(R Z4793 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u102 Z1979 102),Z6120,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2726 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3906,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4998,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2203 u110 110),Z6478,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2928 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4190,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1507,Z5356,Z1507,Z1507⟩,⟨(R u109 Z2324 109),Z6790,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),Z7474,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z999,Z4580,Z999,Z999⟩,⟨(R Z1676 u80 80),Z5721,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2553 113),Z6959,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3412,Z7647,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33709 ok33709)
