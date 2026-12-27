import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s16660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100063880069148) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 8707908112678497615880) (lf 1433647) (lf 1433647)) (lf 15973605518) (lf 3359067)) (node (node (lf 81000834017453136196747268) (lf 774711499716657192) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816619602099) (lf 8707610890496253411364) (lf 102816619602099) (lf 102816619602099)) (lf 15638257831) (lf 878297595452440606)) (node (node (lf 1302559) (lf 810743595539005486) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 1062946276330930224) (lf 66524279021593) (lf 66524279021593)) (lf 8523817079) (lf 113254932381720)) (node (node (lf 57727649128457) (lf 105561438748736) (lf 57727649128457) (lf 57727649128457)) (lf 140200551866551) (lf 3522841) (lf 8053686296))) (node (node (node (lf 7158066364012550996100) (lf 5100863516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585063) (lf 765688906493804556) (lf 61027123585063) (lf 61027123585063)) (lf 778271) (lf 3260781)) (node (node (lf 13892968591) (lf 9371810772940340330536) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 1044925280483213348) (lf 33538661834773) (lf 33538661834773)) (lf 130857723322538) (lf 878301994975412276)) (node (node (lf 417827) (lf 1144009971320455214) (lf 417827) (lf 417827)) (node (lf 35738222026797) (lf 107757508788280) (lf 35738222026797) (lf 35738222026797)) (lf 70926889558077) (lf 819747494782369816)) (node (node (lf 90067113590792198824411146) (lf 8707493781512778776584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 70922862583857) (lf 3309873) (lf 810734797835190300))) (node (node (node (lf 11074117765) (lf 8322482204) (lf 11074117765) (lf 11074117765)) (node (lf 131404458746023) (lf 1098955282677465100) (lf 131404458746023) (lf 131404458746023)) (lf 1892547) (lf 3441021)) (node (node (lf 46730922074131) (lf 7084369473998944649260) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322573477) (lf 91263492096038) (lf 134702322573477) (lf 134702322573477)) (lf 16040911055) (lf 105558753935395)) (node (node (lf 8412526040113757855906) (lf 864791189650931766) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 95509714830349899919687708) (lf 127550328799292) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 2089150) (lf 95665565057048)) (node (node (lf 33538393350187) (lf 8560036922513145774088) (lf 33538393350187) (lf 33538393350187)) (lf 97926681115943859833552900) (lf 3244351) (lf 92367030124572))) (node (node (node (lf 9740205152083657170950) (lf 7084360459103108497438) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12953460911) (lf 9002749779680795328532) (lf 12953460911) (lf 12953460911)) (lf 15906709733) (lf 13086851096)) (node (node (lf 3691241495) (lf 1144008871808401452) (lf 3691241495) (lf 3691241495)) (node (lf 12752183462) (lf 1044928579018129450) (lf 12752183462) (lf 12752183462)) (lf 7852679219) (lf 1144027568137027662)) (node (node (lf 8486322021408760414342) (lf 105558754000960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672815) (lf 3547567) (lf 102260219002904)) (node (node (lf 59927477723173) (lf 1044909887320424456) (lf 59927477723173) (lf 59927477723173)) (lf 59928820162573) (lf 3440975) (lf 864786790262095900)))) (node (node (node (node (lf 155659) (lf 927843783054671900) (lf 155659) (lf 155659)) (node (lf 61026184060971) (lf 8559955859918876213260) (lf 61026184060971) (lf 61026184060971)) (lf 696403) (lf 3490139)) (node (node (lf 94567463469188) (lf 774711503206318120) (lf 94567463469188) (lf 94567463469188)) (node (lf 133603213598867) (lf 765702101975515172) (lf 133603213598867) (lf 133603213598867)) (lf 13282196222757368004648) (lf 107212987531294)) (node (node (lf 1302670) (lf 9371783754641110941742) (lf 1302670) (lf 1302670)) (node (lf 1531963) (lf 8707908134668730171440) (lf 1531963) (lf 1531963)) (lf 70926621122617) (lf 139646432673816)) (node (node (lf 128104447402149) (lf 113255335444556) (lf 128104447402149) (lf 128104447402149)) (lf 105015642808479) (lf 3309861) (lf 113257751363608))) (node (node (node (lf 2483101701) (lf 8322088988) (lf 2483101701) (lf 2483101701)) (node (lf 105015240155307) (lf 9002776796880513089548) (lf 105015240155307) (lf 105015240155307)) (lf 827427) (lf 3195253)) (node (node (lf 11879440521) (lf 6862972516317008347180) (lf 11879440521) (lf 11879440521)) (node (lf 64324987412501) (lf 90165322678308) (lf 64324987412501) (lf 64324987412501)) (lf 68726792233005) (lf 878307492667850806)) (node (node (lf 1466531) (lf 837768491838160948) (lf 1466531) (lf 1466531)) (node (lf 68723570860085) (lf 127550328799288) (lf 68723570860085) (lf 68723570860085)) (lf 14020102025499227619388) (lf 864785690750451736)) (node (node (lf 102816082665643) (lf 666607517010395144) (lf 102816082665643) (lf 102816082665643)) (lf 4362575921) (lf 3227955) (lf 86866250678300))) (node (node (node (lf 13221798021) (lf 7084306415907579953182) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 1062926485121794060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1990851) (lf 3408255)) (node (node (lf 46730922074117) (lf 837764093523214380) (lf 46730922074117) (lf 46730922074117)) (node (lf 134152566751380) (lf 1062940778772791334) (lf 134152566751380) (lf 134152566751380)) (lf 9372022478413690945710) (lf 107215269625920)) (node (node (lf 1368103) (lf 100061195894838) (lf 1368103) (lf 1368103)) (node (lf 35738356244527) (lf 1071986461069115452) (lf 35738356244527) (lf 35738356244527)) (lf 70927023841401) (lf 98964099989528)) (node (node (lf 24741897609229) (lf 765686707470549000) (lf 24741897609229) (lf 24741897609229)) (lf 5302198343) (lf 3195205) (lf 819749693805658140))) (node (node (node (lf 1138699) (lf 864777994706092062) (lf 1138699) (lf 1138699)) (node (lf 1450157) (lf 9002812830075578630164) (lf 1450157) (lf 1450157)) (lf 16443613413) (lf 13087244312)) (node (node (lf 3825410069) (lf 1144008871808434220) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558569) (lf 8560172049193664806954) (lf 35737953558569) (lf 35737953558569)) (lf 68727597867061) (lf 13087244408)) (node (node (lf 31338833174565) (lf 927847081589702720) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405495) (lf 3293449) (lf 105557948629016)) (node (node (lf 97318390292621) (lf 1044909887320457224) (lf 97318390292621) (lf 97318390292621)) (lf 12249124497688531337228) (lf 3244369) (lf 95663149137948)))) (node (node (node (node (lf 1204357) (lf 1144016568389681180) (lf 1204357) (lf 1204357)) (node (lf 34637904994319) (lf 738667308461096972) (lf 34637904994319) (lf 34637904994319)) (lf 1531287650685304852) (lf 3342691)) (node (node (lf 9961593105864873598986) (lf 819747499211669544) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8929061900174174208146) (lf 792723698397610020) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15638241449) (lf 89620801880094)) (node (node (lf 12751986830) (lf 864786791604420654) (lf 12751986830) (lf 12751986830)) (node (lf 94905178124558541550665754) (lf 1062947375842558002) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13872528070710259515448) (lf 864777994168942616)) (node (node (lf 97318121808009) (lf 792711605313208334) (lf 97318121808009) (lf 97318121808009)) (lf 7084410014100092207262) (lf 3326247) (lf 8322187288))) (node (node (node (lf 2483200005) (lf 8322121756) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 76969840934924) (lf 131403519221927) (lf 131403519221927)) (lf 942147) (lf 3408249)) (node (node (lf 11812323468) (lf 7600842279266732589100) (lf 11812323468) (lf 11812323468)) (node (lf 31339638464533) (lf 90168543903780) (lf 31339638464533) (lf 31339638464533)) (lf 13429788191944442740780) (lf 1144021519950659638)) (node (node (lf 99517413531813) (lf 7600923348458071916596) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977629) (lf 134149009473592) (lf 35738221977629) (lf 35738221977629)) (lf 2089087) (lf 94563637493784)) (node (node (lf 129205167055019) (lf 6493992579054663139336) (lf 129205167055019) (lf 129205167055019)) (lf 12953567408) (lf 3424567) (lf 86869471903772))) (node (node (node (lf 2617368583) (lf 774706002426953758) (lf 2617368583) (lf 2617368583)) (node (lf 11215908654132681343016) (lf 747675607495917582) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 7852597349) (lf 13086457880)) (node (node (lf 83418980840614172431630340) (lf 7600923344060025405484) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930803) (lf 8707655929791062081578) (lf 34638441930803) (lf 34638441930803)) (lf 15906709681) (lf 13087244360)) (node (node (lf 88859811120682653817520134) (lf 864793388137316410) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356146207) (lf 1098986069003206724) (lf 35738356146207) (lf 35738356146207)) (lf 3162371) (lf 100060658843672)) (node (node (lf 59926403964941) (lf 8707628889501600137224) (lf 59926403964941) (lf 59926403964941)) (lf 57729259970569) (lf 3424585) (lf 94563100622876))) (node (node (node (lf 9597722763) (lf 864777997927317534) (lf 9597722763) (lf 9597722763)) (node (lf 1581233) (lf 1062930883168141332) (lf 1581233) (lf 1581233)) (lf 16443547813) (lf 13086818332)) (node (node (lf 2080612379) (lf 94566053740588) (lf 2080612379) (lf 2080612379)) (node (lf 66524279136297) (lf 9003074050948594499626) (lf 66524279136297) (lf 66524279136297)) (lf 112434528969722038816768052) (lf 94560953008152)) (node (node (lf 26940786663433) (lf 1144019866924712000) (lf 26940786663433) (lf 26940786663433)) (lf 106115691372719) (lf 3244301) (lf 105561169854488)) (node (node (lf 130303739125901) (lf 855758701360300040) (lf 130303739125901) (lf 130303739125901)) (lf 100948774286038799349235726) (lf 3424597) (lf 98961147199516)))) (node (node (node (node (lf 1597575) (lf 105558753935388) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 738667313292935180) (lf 25841409253391) (lf 25841409253391)) (lf 679963) (lf 3342697)) (node (node (lf 10671480967) (lf 7600923341861002149928) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579237) (lf 801730897383931940) (lf 31339638579237) (lf 31339638579237)) (lf 7315742763) (lf 94568939356204)) (node (node (lf 4362313753) (lf 927837185985019950) (lf 4362313753) (lf 4362313753)) (node (lf 12752216242) (lf 129749620326456) (lf 12752216242) (lf 12752216242)) (lf 8523849851) (lf 86869471903768)) (node (node (lf 1044931881915957384) (lf 630578718649188360) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 35738356260921) (lf 3326251) (lf 139646433460248))) (node (node (node (lf 10000343173) (lf 113258019799068) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 1062926485121597452) (lf 131403384971431) (lf 131403384971431)) (lf 1990885) (lf 3219847)) (node (node (lf 3422724115) (lf 9371729710346070769708) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299813) (lf 9003074047650059616292) (lf 64325524299813) (lf 64325524299813)) (lf 1957999) (lf 1144021520219095098)) (node (node (lf 125906229469349) (lf 7084387493895012302902) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810909) (lf 107757508788284) (lf 68723570810909) (lf 68723570810909)) (lf 115457138711704186097745982) (lf 819750793317302296)) (node (node (lf 8633913990596238000266) (lf 8707601867903835865096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 565315) (lf 3178813) (lf 783718697226534940))) (node (node (node (lf 1122313) (lf 774706005648179230) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414440) (lf 1062927584633257998) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 7315693637) (lf 105557411520536)) (node (node (lf 98966046916740) (lf 9371810775139363586092) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730989123407757334) (lf 1062942977796014122) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15973843120) (lf 139651063988300)) (node (node (lf 100617059360903) (lf 864793391358541882) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823216705591) (lf 1062977062656868432) (lf 69823216705591) (lf 69823216705591)) (lf 3227907) (lf 1144014369366392856)) (node (node (lf 33538393350157) (lf 801715505831755784) (lf 33538393350157) (lf 33538393350157)) (lf 5302231115) (lf 3440973) (lf 94566321848348))) (node (node (node (lf 42334217805837) (lf 6420241649148895789096) (lf 42334217805837) (lf 42334217805837)) (node (lf 92484965266054652776169490) (lf 1098959681529741332) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7047274535) (lf 13086916636)) (node (node (lf 33537051025429) (lf 1144008871808794668) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279119897) (lf 96765613637680) (lf 66524279119897) (lf 66524279119897)) (lf 134706416615604) (lf 102258473926680)) (node (node (lf 57727112241161) (lf 9371873836529263165504) (lf 57727112241161) (lf 57727112241161)) (lf 140200686117039) (lf 3293455) (lf 8053653528)) (node (node (lf 1062946280693907620) (lf 1062924286098538504) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1949903) (lf 3359063) (lf 1144013269854748700))))) (node (node (node (node (node (lf 90117) (lf 864793387331960860) (lf 90117) (lf 90117)) (node (lf 26941189349415) (lf 9003074032256896827400) (lf 26941189349415) (lf 26941189349415)) (lf 44535523156041) (lf 3391835)) (node (node (lf 9887797121271134789636) (lf 774711499985092648) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 100617462112403) (lf 6494019616045590200356) (lf 100617462112403) (lf 100617462112403)) (lf 16040911015) (lf 878304192522305566)) (node (node (lf 4228112411) (lf 810743598760230958) (lf 4228112411) (lf 4228112411)) (node (lf 94298575369917379513745432) (lf 1098975073886765104) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 8121147447) (lf 5637373976)) (node (node (lf 57728185999369) (lf 1144019866925072448) (lf 57728185999369) (lf 57728185999369)) (lf 105015911243935) (lf 3408159) (lf 8322121752))) (node (node (node (lf 1089541) (lf 113254932742172) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 765688907835981836) (lf 61026049777679) (lf 61026049777679)) (lf 843877) (lf 3162479)) (node (node (lf 7600842271574514024582) (lf 1144006672785145896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64325524299827) (lf 1062939679261130788) (lf 64325524299827) (lf 64325524299827)) (lf 1941613) (lf 107214463893556)) (node (node (lf 1351843) (lf 7084369478396991160372) (lf 1351843) (lf 1351843)) (node (lf 35738222026781) (lf 1044942872669356088) (lf 35738222026781) (lf 35738222026781)) (lf 70926889492541) (lf 864783491727163416)) (node (node (lf 90068884532267570048622626) (lf 639585919246123016) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 35738222010417) (lf 3326257) (lf 819741997224149020))) (node (node (node (lf 13221601413) (lf 139646433427484) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 76974404370444) (lf 131403384938639) (lf 131403384938639)) (lf 1990891) (lf 3506557)) (node (node (lf 46731190509587) (lf 819749695282135084) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 91264834273318) (lf 134702322458773) (lf 134702322458773)) (lf 17114718415) (lf 105558753960000)) (node (node (lf 8412490009117514285188) (lf 864791192066850870) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714830349899516968988) (lf 129749620490300) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 17114710206) (lf 95665833492504)) (node (node (lf 26941055131661) (lf 8707610875103090622472) (lf 26941055131661) (lf 26941055131661)) (lf 15302435010) (lf 3350935) (lf 92367298560028))) (node (node (node (lf 9740205152083657170948) (lf 7084369466302363254814) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1450159) (lf 765693304271880212) (lf 1450159) (lf 1450159)) (lf 16443580645) (lf 113262784528408)) (node (node (lf 13745439023113) (lf 927836086473424940) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 1062942977796046890) (lf 35737953558581) (lf 35737953558581)) (lf 16443662515) (lf 13087211604)) (node (node (lf 8486322024707295297670) (lf 105561169920064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672799) (lf 3178761) (lf 102262634922008)) (node (node (lf 59926403915789) (lf 1062924286098341896) (lf 59926403915789) (lf 59926403915789)) (lf 59928551661581) (lf 3457359) (lf 95662343831580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102260219002908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 6125057699778824273932) (lf 34637904994343) (lf 34637904994343)) (lf 64327135043605) (lf 3318163)) (node (node (lf 1171471) (lf 9371720700947792756776) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 8560054952304818077732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 13282128667113555558440) (lf 927848736225869854)) (node (node (lf 1556639) (lf 864786790799114286) (lf 1556639) (lf 1556639)) (node (lf 34638710399027) (lf 9003074054247129382960) (lf 34638710399027) (lf 34638710399027)) (lf 66528306077753) (lf 783713199668314136)) (node (node (lf 97318121824393) (lf 8053751884) (lf 97318121824393) (lf 97318121824393)) (lf 140200551833775) (lf 3162407) (lf 113258019799064))) (node (node (node (lf 4630585349) (lf 139646433034268) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510351) (lf 792710504258076684) (lf 97318524510351) (lf 97318524510351)) (lf 876647) (lf 3228021)) (node (node (lf 11879424137) (lf 7084333445201925619756) (lf 11879424137) (lf 11879424137)) (node (lf 33538930286629) (lf 1044925280483246116) (lf 33538930286629) (lf 33538930286629)) (lf 13429788191944845590572) (lf 927848737836482614)) (node (node (lf 1351717) (lf 837768495059386420) (lf 1351717) (lf 1351717)) (node (lf 33539064438813) (lf 129749620490296) (lf 33539064438813) (lf 33539064438813)) (lf 14020102025499227553852) (lf 94562832187416)) (node (node (lf 96218878664843) (lf 8707529810309797806088) (lf 96218878664843) (lf 96218878664843)) (lf 4362543153) (lf 3309875) (lf 86866519113756))) (node (node (node (lf 1105927) (lf 6420241643651337650206) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 8707908114877520871436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8929278100447367282850) (lf 3441023)) (node (node (lf 46732801155093) (lf 837764096744439852) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 1044926379995037734) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16040960233) (lf 1144021520621748288)) (node (node (lf 88858040197222780681601030) (lf 1144014369366638646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956091) (lf 1099008059235991612) (lf 69823350956091) (lf 69823350956091)) (lf 70927023841345) (lf 837769590141796376)) (node (node (lf 59926403964965) (lf 7231889363602151653384) (lf 59926403964965) (lf 59926403964965)) (lf 57729259986953) (lf 3227973) (lf 837764092583575580))) (node (node (node (lf 1006739467) (lf 864777994974527518) (lf 1006739467) (lf 1006739467)) (node (lf 12953460905) (lf 81367887446036) (lf 12953460905) (lf 12953460905)) (lf 15906676933) (lf 139651063988248)) (node (node (lf 31337759285257) (lf 927836089292013612) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 1044928579018293290) (lf 35737953558553) (lf 35737953558553)) (lf 66528305913909) (lf 139651063988348)) (node (node (lf 22542605918217) (lf 105558754033728) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 3326217) (lf 105558217064472)) (node (node (lf 130304007577771) (lf 1062924286098374664) (lf 130304007577771) (lf 130304007577771)) (lf 61028331806735) (lf 3342673) (lf 1144009971319816220)))) (node (node (node (node (lf 1597573) (lf 105557948629020) (lf 1597573) (lf 1597573)) (node (lf 61027123601455) (lf 738667308729532428) (lf 61027123601455) (lf 61027123601455)) (lf 974871) (lf 3211625)) (node (node (lf 9961593105864873598982) (lf 7084387486198430908456) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8929061901273685835922) (lf 792723699739787300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 128108541542568) (lf 107212987924510)) (node (node (lf 2080612377) (lf 864786794020339758) (lf 2080612377) (lf 2080612377)) (node (lf 94905178124558541550600218) (lf 1098976173398392882) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13872496543863466164280) (lf 86866519113752)) (node (node (lf 128104984289445) (lf 5570691128) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751483038) (lf 3162411) (lf 139646433132568))) (node (node (node (lf 4630683653) (lf 139646433067036) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 882782497342423052) (lf 105015240155279) (lf 105015240155279)) (lf 106994141370981130044981282) (lf 3424633)) (node (node (lf 11812323464) (lf 783720898799976492) (lf 11812323464) (lf 11812323464)) (node (lf 64325255864357) (lf 8560172045895129923620) (lf 64325255864357) (lf 64325255864357)) (lf 15906726061) (lf 878307492936286266)) (node (node (lf 95119098552453) (lf 864790090139303988) (lf 95119098552453) (lf 95119098552453)) (node (lf 68723839311925) (lf 882809985133166652) (lf 68723839311925) (lf 68723839311925)) (lf 70927023726655) (lf 94566053412888)) (node (node (lf 6862972516324592599178) (lf 738665109437841416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12953567408) (lf 3178809) (lf 86869740339228))) (node (node (node (lf 9597689991) (lf 7600833264370896437278) (lf 9597689991) (lf 9597689991)) (node (lf 1369121227842879528) (lf 765690006005432334) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 7047258181) (lf 107212987154456)) (node (node (lf 98966046916740) (lf 864785692092792876) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772796967) (lf 9002803834970951778346) (lf 31339772796967) (lf 31339772796967)) (lf 15973843176) (lf 13086916684)) (node (node (lf 88859811120685952352403462) (lf 7600923351756606799930) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956079) (lf 107760730112068) (lf 69823350956079) (lf 69823350956079)) (lf 3187075) (lf 927841584031383576)) (node (node (lf 33538393350181) (lf 792708305234821128) (lf 33538393350181) (lf 33538393350181)) (lf 57729796874249) (lf 3457353) (lf 927836086473162780))) (node (node (node (lf 11476770955) (lf 864777998195752990) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1098959680723976212) (lf 1466419) (lf 1466419)) (lf 15369543845) (lf 13086851100)) (node (node (lf 3959660571) (lf 94566322176044) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136281) (lf 1062942979138617386) (lf 66524279136281) (lf 66524279136281)) (lf 112434676543674628493180980) (lf 95660598853656)) (node (node (lf 57727649128487) (lf 927847081992372288) (lf 57727649128487) (lf 57727649128487)) (lf 106115691372703) (lf 3293453) (lf 105561438289944)) (node (node (lf 97318390243469) (lf 882780299124572168) (lf 97318390243469) (lf 97318390243469)) (lf 100949364644900102929465358) (lf 3473749) (lf 98961684070428)))) (node (node (node (node (lf 1204363) (lf 105561169854492) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 8560036924712169029644) (lf 61026049810471) (lf 61026049810471)) (lf 12765696389844098957338) (lf 3178861)) (node (node (lf 13892706439) (lf 864783493069537320) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 801730897652367396) (lf 31339638579221) (lf 31339638579221)) (lf 7449960491) (lf 878300895061114926)) (node (node (lf 303139) (lf 927837185985052718) (lf 303139) (lf 303139)) (node (lf 12752216234) (lf 134148203708472) (lf 12752216234) (lf 12752216234)) (lf 8389615675) (lf 86869740339224)) (node (node (lf 1400875) (lf 7231754255613330292744) (lf 1400875) (lf 1400875)) (lf 35738356228145) (lf 3178801) (lf 756691601501437980))) (node (node (node (lf 11074084997) (lf 1144027563506122780) (lf 11074084997) (lf 11074084997)) (node (lf 105015105904783) (lf 76971183144972) (lf 105015105904783) (lf 105015105904783)) (lf 1876163) (lf 3375485)) (node (node (lf 12013707411) (lf 6862999537914772619308) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 1062939680603734052) (lf 64325524299797) (lf 64325524299797)) (lf 69826438094895) (lf 107215269199936)) (node (node (lf 99517413499013) (lf 864791188845625398) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723570745373) (lf 1044942872669356092) (lf 68723570745373) (lf 68723570745373)) (lf 115457138711701987074490430) (lf 837765192095219736)) (node (node (lf 8633913991695749628042) (lf 747672308692598792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1614019) (lf 3195197) (lf 819747494782369820))) (node (node (node (lf 40134926082057) (lf 9371720695450234617886) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 6567779561946705330196) (lf 11879702701) (lf 11879702701)) (lf 7852564549) (lf 105557613084696)) (node (node (lf 12080816260) (lf 94563637723180) (lf 12080816260) (lf 12080816260)) (node (lf 105015642841255) (lf 855777391849996330) (lf 105015642841255) (lf 105015642841255)) (lf 15973810352) (lf 113262784577614)) (node (node (lf 6715398561535624495238) (lf 9371810782835944980538) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576082975) (lf 134149009473616) (lf 34638576082975) (lf 34638576082975)) (lf 3252619) (lf 864793387331960856)) (node (node (lf 59927477755949) (lf 74770817679368) (lf 59927477755949) (lf 59927477755949)) (lf 59928551710789) (lf 3457357) (lf 1144008871808172060))) (node (node (node (lf 9887652997285959254020) (lf 6715389554328785485864) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92487031319406406334308386) (lf 747687701855387684) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 7449927751) (lf 13087211548)) (node (node (lf 4093878293) (lf 1144008871808827436) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 882802288551755824) (lf 35737953443865) (lf 35737953443865)) (lf 16443654324) (lf 105557411463192)) (node (node (lf 31338833158153) (lf 105561170018368) (lf 31338833158153) (lf 31338833158153)) (lf 140200686117023) (lf 3227925) (lf 8322088984)) (node (node (lf 1062946280693907596) (lf 1071931485487497224) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1695886) (lf 3408215) (lf 837769590141796380))))) (node (node (node (node (node (lf 90119) (lf 102259413696540) (lf 90119) (lf 90119)) (node (lf 34637904994347) (lf 1062924287440945160) (lf 34637904994347) (lf 34637904994347)) (lf 1513254010252525640) (lf 3440987)) (node (node (lf 11610988683) (lf 774711500521963560) (lf 11610988683) (lf 11610988683)) (node (lf 102816485367955) (lf 765702100364902436) (lf 102816485367955) (lf 102816485367955)) (lf 1908841) (lf 878307491057238046)) (node (node (lf 4228112399) (lf 7084369475098456277038) (lf 4228112399) (lf 4228112399)) (node (lf 94300641436780481776877608) (lf 96765613670448) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 8523800631) (lf 8053293080)) (node (node (lf 97318121824421) (lf 1144019866925105216) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 3522847) (lf 139646433067032))) (node (node (node (lf 872488965) (lf 5637734428) (lf 872488965) (lf 872488965)) (node (lf 61027123585039) (lf 8560054939110678544396) (lf 61027123585039) (lf 61027123585039)) (lf 876645) (lf 3482023)) (node (node (lf 9597722761) (lf 6641611587432091074604) (lf 9597722761) (lf 9597722761)) (node (lf 29140480991253) (lf 1098968476816965668) (lf 29140480991253) (lf 29140480991253)) (lf 68726792478797) (lf 107214463926324)) (node (node (lf 1368227) (lf 819754096281436212) (lf 1368227) (lf 1368227)) (node (lf 68723839311931) (lf 1062957271447273528) (lf 68723839311931) (lf 68723839311931)) (lf 68727329366077) (lf 92367030124568)) (node (node (lf 90068884478223274941366282) (lf 6272559592575707807752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 4362575929) (lf 3162419) (lf 837756396002066460))) (node (node (node (lf 11074183301) (lf 139646433460252) (lf 11074183301) (lf 11074183301)) (node (lf 131404458745999) (lf 8560172032700990390284) (lf 131404458745999) (lf 131404458745999)) (lf 1925315) (lf 3359103)) (node (node (lf 29139004497941) (lf 819749698503360556) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517749035156) (lf 1044926379994841126) (lf 99517749035156) (lf 99517749035156)) (lf 17114718383) (lf 107215269298240)) (node (node (lf 8412526037914533249156) (lf 864791192335286326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 8590590012) (lf 1564735) (lf 1564735)) (lf 17114710206) (lf 819754091852234776)) (node (node (lf 59926672416811) (lf 6494019600652427411464) (lf 59926672416811) (lf 59926672416811)) (lf 13222035588) (lf 3547567) (lf 1144006672784883740))) (node (node (node (lf 11342520453) (lf 7084387480700872769566) (lf 11342520453) (lf 11342520453)) (node (lf 106114751766697) (lf 801722101290909716) (lf 106114751766697) (lf 106114751766697)) (lf 15638241477) (lf 13086916632)) (node (node (lf 3825410071) (lf 94566053675052) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 1098971775351881770) (lf 31339772813337) (lf 31339772813337)) (lf 2007157) (lf 13087244372)) (node (node (lf 1384489) (lf 105561438355520) (lf 1384489) (lf 1384489)) (lf 69823216607263) (lf 3211529) (lf 102262903357464)) (node (node (lf 59927477723149) (lf 882780298319200264) (lf 59927477723149) (lf 59927477723149)) (lf 12249124497688531386436) (lf 3539279) (lf 95662612267036)))) (node (node (node (node (lf 1106053) (lf 102262634922012) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 6272631652368769122316) (lf 26941189316623) (lf 26941189316623)) (lf 1531287650685304900) (lf 3514795)) (node (node (lf 43433863667727) (lf 7084333443002902364200) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929061901273753084066) (lf 8707628904894762926116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 13282196222757367775272) (lf 107212987596830)) (node (node (lf 12751986830) (lf 864786791067549742) (lf 12751986830) (lf 12751986830)) (node (lf 34638710399019) (lf 97860561862706) (lf 34638710399019) (lf 34638710399019)) (lf 70926621024313) (lf 819741997224149016)) (node (node (lf 128104984289447) (lf 8322187340) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833759) (lf 3211559) (lf 1144027563506122776))) (node (node (node (lf 1409392645) (lf 5637767196) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221931) (lf 8707655913298387664908) (lf 131403519221931) (lf 131403519221931)) (lf 942183) (lf 3252619)) (node (node (lf 9530605704) (lf 783720897994670124) (lf 9530605704) (lf 9530605704)) (node (lf 33538930286613) (lf 1062939679261163556) (lf 33538930286613) (lf 33538930286613)) (lf 13429720636300764741676) (lf 107214598209590)) (node (node (lf 88255274378863047984037892) (lf 864790089333997620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860077) (lf 8590590008) (lf 68723570860077) (lf 68723570860077)) (lf 14020088513050675347516) (lf 94563100622872)) (node (node (lf 129204361732267) (lf 6125057697579801018376) (lf 129204361732267) (lf 129204361732267)) (lf 70922862534705) (lf 3359031) (lf 927828389891653660))) (node (node (node (lf 1006706695) (lf 7084324430306089467934) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 9003056020057410568204) (lf 1450033) (lf 1450033)) (lf 1876069) (lf 3473791)) (node (node (lf 46732801187861) (lf 864785691287486508) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566636692) (lf 792726996932493354) (lf 134152566636692) (lf 134152566636692)) (lf 16040960177) (lf 13086916680)) (node (node (lf 88859811120685952419553314) (lf 1144014369366966326) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356211759) (lf 129750962896956) (lf 35738356211759) (lf 35738356211759)) (lf 70927023808577) (lf 864791188308672536)) (node (node (lf 33538124898317) (lf 765686708812726280) (lf 33538124898317) (lf 33538124898317)) (lf 57729796874309) (lf 3375433) (lf 864785690750451740))) (node (node (node (lf 2885787659) (lf 7600923336363444011038) (lf 2885787659) (lf 2885787659)) (node (lf 12953460905) (lf 1062930883168108564) (lf 12953460905) (lf 12953460905)) (lf 15906676901) (lf 107212987154460)) (node (node (lf 3825410057) (lf 927836089560449068) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023607) (lf 1062942977796210730) (lf 66524816023607) (lf 66524816023607)) (lf 68727329169461) (lf 86863432089624)) (node (node (lf 57727112241189) (lf 105561169952832) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405471) (lf 3178765) (lf 927847081589604376)) (node (node (lf 95119232770189) (lf 1098953083654209544) (lf 95119232770189) (lf 95119232770189)) (lf 61028197556295) (lf 3375445) (lf 837768490630152220)))) (node (node (node (node (lf 1138823) (lf 105558217064476) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 8560027917512914272268) (lf 61026184060943) (lf 61026184060943)) (lf 12618104422855913029654) (lf 3228009)) (node (node (lf 10671480971) (lf 864783492264230952) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 8560081973902582349860) (lf 1482805) (lf 1482805)) (lf 1925227) (lf 1144021518340046878)) (node (node (lf 4362330141) (lf 864786794288775214) (lf 4362330141) (lf 4362330141)) (node (lf 105015911276715) (lf 104457765879864) (lf 105015911276715) (lf 105015911276715)) (lf 13872528070710259417144) (lf 927828389891653656)) (node (node (lf 128104447385737) (lf 8590614608) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588483047582) (lf 3195179) (lf 8322482200))) (node (node (node (lf 4630814725) (lf 113255335444508) (lf 4630814725) (lf 4630814725)) (node (lf 105015105904807) (lf 76971183112204) (lf 105015105904807) (lf 105015105904807)) (lf 1892581) (lf 3449251)) (node (node (lf 11812307080) (lf 783720901215895596) (lf 11812307080) (lf 11812307080)) (node (lf 64325255864341) (lf 1062939679261327396) (lf 64325255864341) (lf 64325255864341)) (lf 15906676909) (lf 107214866645050)) (node (node (lf 125905692598437) (lf 864790092555223092) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311917) (lf 1062953972912341052) (lf 68723839311917) (lf 68723839311917)) (lf 115457138711704186634747998) (lf 94566321848344)) (node (node (lf 8633913991695816810658) (lf 738665109706276872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 12953567408) (lf 3211577) (lf 1144001175226662940))) (node (node (node (lf 11208302727) (lf 774706002963824670) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381430828) (lf 792711603769704462) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 7047258149) (lf 107214597963800)) (node (node (lf 10000416900) (lf 864785694508711980) (lf 10000416900) (lf 10000416900)) (node (lf 34638441930791) (lf 93462515351594) (lf 34638441930791) (lf 34638441930791)) (lf 130857723297968) (lf 13087211596)) (node (node (lf 100617059377319) (lf 864793388674187322) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956063) (lf 8707908145663846449220) (lf 69823350956063) (lf 69823350956063)) (lf 3195139) (lf 100063611633688)) (node (node (lf 26941055082509) (lf 792708306576998408) (lf 26941055082509) (lf 26941055082509)) (lf 12101532530700077023300) (lf 3375437) (lf 94563637493788))) (node (node (node (lf 11476787339) (lf 9371810767442782191646) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 882786896194338836) (lf 32439284441139) (lf 32439284441139)) (lf 1892455) (lf 113262784528412)) (node (node (lf 3959676955) (lf 1144008871808499756) (lf 3959676955) (lf 3959676955)) (node (lf 35737953542169) (lf 1098971776157646890) (lf 35737953542169) (lf 35737953542169)) (lf 112434676557187076642734132) (lf 98959536390168)) (node (node (lf 31338833174537) (lf 927847084408291392) (lf 31338833174537) (lf 31338833174537)) (lf 140200686117047) (lf 3162383) (lf 1144019866924613656)) (node (node (lf 130304007577765) (lf 8707745983091911983112) (lf 130304007577765) (lf 130304007577765)) (lf 100949364644900102929432590) (lf 3490133) (lf 98964099989532)))) (node (node (node (node (lf 1597579) (lf 105561438289948) (lf 1597579) (lf 1597579)) (node (lf 61026049810447) (lf 6494019602851450667020) (lf 61026049810447) (lf 61026049810447)) (lf 778319) (lf 3195245)) (node (node (lf 11745353871) (lf 864783495485456424) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864371) (lf 9002812838871671652388) (lf 64325255864371) (lf 64325255864371)) (lf 15906726059) (lf 107214061338670)) (node (node (lf 319523) (lf 95663149383726) (lf 319523) (lf 319523)) (node (lf 12550815914) (lf 8590426168) (lf 12550815914) (lf 12550815914)) (lf 8523833403) (lf 1144001175226662936)) (node (node (lf 32438747504683) (lf 630578719991365640) (lf 32438747504683) (lf 32438747504683)) (lf 4362592313) (lf 3211569) (lf 774706000279355420))) (node (node (node (lf 13221568645) (lf 8053751836) (lf 13221568645) (lf 13221568645)) (node (lf 131404458746027) (lf 1044912086343712780) (lf 131404458746027) (lf 131404458746027)) (lf 1925351) (lf 3391869)) (node (node (lf 11946590355) (lf 7084360466799689891884) (lf 11946590355) (lf 11946590355)) (node (lf 64324987297813) (lf 765703200144965670) (lf 64324987297813) (lf 64324987297813)) (lf 13503516619794991923246) (lf 107215269232704)) (node (node (lf 125906229436549) (lf 864791189114060854) (lf 125906229436549) (lf 125906229436549)) (node (lf 95507501207548606221221916) (lf 1062957271447273532) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 115457101795695841518534718) (lf 864786790262095896)) (node (node (lf 1417261) (lf 747672308961034248) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 3244349) (lf 837761893560287260))) (node (node (node (lf 9740061028098481635332) (lf 6862972508620426952734) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879702697) (lf 738671706507608084) (lf 11879702697) (lf 11879702697)) (lf 7852564517) (lf 107215269134360)) (node (node (lf 2080579607) (lf 94566053642284) (lf 2080579607) (lf 2080579607)) (node (lf 104465887019174) (lf 882798990016872490) (lf 104465887019174) (lf 104465887019174)) (lf 15839592624) (lf 113262784872526)) (node (node (lf 8486322024707362447522) (lf 105558217130048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216705583) (lf 1099008060041363564) (lf 69823216705583) (lf 69823216705583)) (lf 3285391) (lf 102259413696536)) (node (node (lf 59926672416781) (lf 855758700152291336) (lf 59926672416781) (lf 59926672416781)) (lf 59928820162629) (lf 3359055) (lf 810743593928343580))) (node (node (node (lf 9887797112474035109892) (lf 6862963506918730334248) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 92487031301390908245950482) (lf 747687702123823140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7449927719) (lf 13087244316)) (node (node (lf 4093878285) (lf 6715425586424339398702) (lf 4093878285) (lf 4093878285)) (node (lf 66524816023593) (lf 96762392444976) (lf 66524816023593) (lf 66524816023593)) (lf 134706416615604) (lf 4832067608)) (node (node (lf 57728185999397) (lf 105561438453824) (lf 57728185999397) (lf 57728185999397)) (lf 105015911309487) (lf 3375385) (lf 139646433034264)) (node (node (lf 1062944631225090188) (lf 1098953083654373384) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15973605518) (lf 3424599) (lf 864791188308672540))))) (node (node (node (node (node (lf 155655) (lf 102259682131996) (lf 155655) (lf 155655)) (node (lf 26941189349391) (lf 1098953084459974664) (lf 26941189349391) (lf 26941189349391)) (lf 184723389907016) (lf 3473755)) (node (node (lf 11610988677) (lf 774711502937882664) (lf 11610988677) (lf 11610988677)) (node (lf 133603213631667) (lf 765702100633337892) (lf 133603213631667) (lf 133603213631667)) (lf 66527500509225) (lf 107212987498526)) (node (node (lf 86441664369572064459407374) (lf 7084387489496965791790) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94300641436780481776877592) (lf 1062946276331094064) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 70926621122665) (lf 8321728536)) (node (node (lf 92919941079177) (lf 5637767240) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866527) (lf 3195173) (lf 113255335444504))) (node (node (node (lf 1409359877) (lf 8053653532) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510375) (lf 8707628891700623392780) (lf 97318524510375) (lf 97318524510375)) (lf 942181) (lf 3178869)) (node (node (lf 11879440525) (lf 6715398563727063498796) (lf 11879440525) (lf 11879440525)) (node (lf 64324987412517) (lf 882795691481989156) (lf 64324987412517) (lf 64324987412517)) (lf 68726792429645) (lf 107214463991860)) (node (node (lf 1400995) (lf 7084387492795500675124) (lf 1400995) (lf 1400995)) (node (lf 33539064504349) (lf 107760730013752) (lf 33539064504349) (lf 33539064504349)) (lf 14020102025499227619436) (lf 783720896249823256)) (node (node (lf 90068884532266470469812234) (lf 666607515668217864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 70922862567481) (lf 3195187) (lf 864777994168942620))) (node (node (node (lf 13221666949) (lf 6346436652957855711262) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 1044912086343876620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1925283) (lf 3383707)) (node (node (lf 46731190542357) (lf 7084387488397454164012) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566751396) (lf 1062940778772758566) (lf 134152566751396) (lf 134152566751396)) (lf 16040714415) (lf 107215269593152)) (node (node (lf 8412526040113556504708) (lf 9371810780636921724982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244535) (lf 1062977062656868412) (lf 35738356244535) (lf 35738356244535)) (lf 17114710206) (lf 864790088797028376)) (node (node (lf 33538124898341) (lf 765686707202113544) (lf 33538124898341) (lf 33538124898341)) (lf 125357547602052) (lf 3178821) (lf 783720896249823260))) (node (node (node (lf 92368171745412) (lf 9371783745845017919518) (lf 92368171745412) (lf 92368171745412)) (node (lf 12953460909) (lf 801722101559345172) (lf 12953460909) (lf 12953460909)) (lf 15638241445) (lf 13087211544)) (node (node (lf 1677893641) (lf 94566322110508) (lf 1677893641) (lf 1677893641)) (node (lf 66524279136309) (lf 93467078787114) (lf 66524279136309) (lf 66524279136309)) (lf 68727597867093) (lf 139651063988308)) (node (node (lf 26940786663461) (lf 1144019866924679232) (lf 26940786663461) (lf 26940786663461)) (lf 96114251527134608856891438) (lf 3227913) (lf 1144016568389681176)) (node (node (lf 97318390292645) (lf 74772159889416) (lf 97318390292645) (lf 97318390292645)) (lf 12248998395249496195084) (lf 3211601) (lf 927837185984806940)))) (node (node (node (node (lf 1138821) (lf 102262903357468) (lf 1138821) (lf 1138821)) (node (lf 61026184060967) (lf 6493992581253686394892) (lf 61026184060967) (lf 61026184060967)) (lf 1531270608053633044) (lf 3162467)) (node (node (lf 9961448981879698046982) (lf 7084369471799921393704) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8929043885775664726162) (lf 765702105196740644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 13282196222757233557544) (lf 107212987891742)) (node (node (lf 12751986830) (lf 7600923345159537033262) (lf 12751986830) (lf 12751986830)) (node (lf 33539064487979) (lf 1098976173398360114) (lf 33539064487979) (lf 33539064487979)) (lf 13872528070710259515496) (lf 837756396002066456)) (node (node (lf 128104447402121) (lf 139646433132620) (lf 128104447402121) (lf 128104447402121)) (lf 140200551768223) (lf 3227943) (lf 8053751832))) (node (node (node (lf 4630618117) (lf 8053686300) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155303) (lf 9002803818478277361676) (lf 105015240155303) (lf 105015240155303)) (lf 942187) (lf 3375481)) (node (node (lf 96766553849992) (lf 783720898263105580) (lf 96766553849992) (lf 96766553849992)) (node (lf 64325524332597) (lf 1098968476816998436) (lf 64325524332597) (lf 64325524332597)) (lf 110016824868412175078228012) (lf 107214598537270)) (node (node (lf 88255274414891845003001860) (lf 864790089602433076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570860061) (lf 1099008059235991608) (lf 68723570860061) (lf 68723570860061)) (lf 14020102025498824900668) (lf 927836086473162776)) (node (node (lf 129205167038635) (lf 6272631650169745866760) (lf 129205167038635) (lf 129205167038635)) (lf 8657575993) (lf 3408183) (lf 86867055984668))) (node (node (node (lf 2617319431) (lf 774706002158518302) (lf 2617319431) (lf 2617319431)) (node (lf 11215908654132681343016) (lf 1062926486464200716) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 7315726437) (lf 3506559)) (node (node (lf 83417800140907063963435012) (lf 864785691555921964) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 792726998274670634) (lf 1499191) (lf 1499191)) (lf 16040927409) (lf 13087211592)) (node (node (lf 88859811084653856798556166) (lf 864793387868880954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956087) (lf 134149009473596) (lf 69823350956087) (lf 69823350956087)) (lf 70926889590849) (lf 100060390408216)) (node (node (lf 59927477723179) (lf 8560054936911655288840) (lf 59927477723179) (lf 59927477723179)) (lf 44535120437257) (lf 3408201) (lf 94562832187420))) (node (node (node (lf 2885804043) (lf 864777995511398430) (lf 2885804043) (lf 2885804043)) (node (lf 1450153) (lf 1098959680723943444) (lf 1450153) (lf 1450153)) (lf 16443547845) (lf 107214866432028)) (node (node (lf 10330428896601853558792) (lf 9371873825534146887724) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 8707908131370195288106) (lf 31339772715033) (lf 31339772715033)) (lf 112434676557187077582389300) (lf 92361661317144)) (node (node (lf 31339370061863) (lf 105561438388288) (lf 31339370061863) (lf 31339370061863)) (lf 140200686117051) (lf 3195149) (lf 105558753935384)) (node (node (lf 130303739125925) (lf 74775381114888) (lf 130303739125925) (lf 130303739125925)) (lf 100949364644900102929465414) (lf 3391829) (lf 864790088797028380)))) (node (node (node (node (lf 1204359) (lf 927847081589604380) (lf 1204359) (lf 1204359)) (node (lf 34637770743847) (lf 8707601870102859120652) (lf 34637770743847) (lf 34637770743847)) (lf 680011) (lf 3309929)) (node (node (lf 13892706443) (lf 864783492532666408) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286643) (lf 8707655926492527198244) (lf 33538930286643) (lf 33538930286643)) (lf 7449976939) (lf 878301994438541356)) (node (node (lf 4362330137) (lf 9371810776238875213870) (lf 4362330137) (lf 4362330137)) (node (lf 104466155454634) (lf 127550328635448) (lf 104466155454634) (lf 104466155454634)) (lf 13872528070710125199416) (lf 86867055984664)) (node (node (lf 8560081976655523119240) (lf 6051162634893771505672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 3244331) (lf 139646433427480))) (node (node (node (lf 9463472261) (lf 113257751363612) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 1044912086343680012) (lf 96218744414351) (lf 96218744414351)) (lf 1925349) (lf 3187075)) (node (node (lf 1204243) (lf 783720901484331052) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 8707908128071660404772) (lf 33538661720085) (lf 33538661720085)) (lf 130307833233580) (lf 107214866972730)) (node (node (lf 99517145063557) (lf 864790092823658548) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723839311901) (lf 104462195081276) (lf 68723839311901) (lf 68723839311901)) (lf 115457138711704186634616894) (lf 1144008871808172056)) (node (node (lf 8633859947400709554314) (lf 8560027915313891016712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1581232) (lf 3391803) (lf 774711497837576220))) (node (node (node (lf 11208351879) (lf 774706005379743774) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381430824) (lf 1044913185855307790) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 7852630117) (lf 107214866432024)) (node (node (lf 12080816274) (lf 864785694777147436) (lf 12080816274) (lf 12080816274)) (node (lf 93696104730989123407855638) (lf 1044928579018096682) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 130857723297968) (lf 13087244364)) (node (node (lf 96218610196615) (lf 864793391090106426) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638576148511) (lf 1098986069808808004) (lf 34638576148511) (lf 34638576148511)) (lf 3219847) (lf 100063880069144)) (node (node (lf 59926672416805) (lf 8707655911099364409352) (lf 59926672416805) (lf 59926672416805)) (lf 12101424440460528091144) (lf 3391821) (lf 94566053412892))) (node (node (node (lf 1155085) (lf 86867056361502) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 1098959680724140052) (lf 63225878470707) (lf 63225878470707)) (lf 7449944167) (lf 10939432988)) (node (node (lf 15944730714125) (lf 94566322470956) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023605) (lf 1062946276330897456) (lf 66524816023605) (lf 66524816023605)) (lf 16443654372) (lf 100059182235672)) (node (node (lf 57728185999399) (lf 927847084676726848) (lf 57728185999399) (lf 57728185999399)) (lf 106115691307167) (lf 3244303) (lf 5637734424)) (node (node (lf 130303739076749) (lf 1044909887320621064) (lf 130303739076749) (lf 130303739076749)) (lf 100949364644899552838074382) (lf 3539285) (lf 98964368424988)))) (node (node (node (node (lf 1597587) (lf 1144019866924613660) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 765688906225369100) (lf 34637770711055) (lf 34637770711055)) (lf 1040479) (lf 3244397)) (node (node (lf 13892837519) (lf 864783495753891880) (lf 13892837519) (lf 13892837519)) (node (lf 33538661834789) (lf 90163980468260) (lf 33538661834789) (lf 33538661834789)) (lf 16040943787) (lf 107214061666350)) (node (node (lf 352291) (lf 1144009971320422446) (lf 352291) (lf 352291)) (node (lf 35738222026805) (lf 104462195081272) (lf 35738222026805) (lf 35738222026805)) (lf 70926889558125) (lf 774711497837576216)) (node (node (lf 58827831894059) (lf 8559919828922833928200) (lf 58827831894059) (lf 58827831894059)) (lf 4362592305) (lf 3244337) (lf 783713199668314140))) (node (node (node (lf 10000375941) (lf 8322187292) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 1062926485121630220) (lf 131403384971407) (lf 131403384971407)) (lf 1990887) (lf 3416479)) (node (node (lf 1220629) (lf 810742496027377708) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 792724797909237798) (lf 99517816152213) (lf 99517816152213)) (lf 16040943823) (lf 927848738507571264)) (node (node (lf 6641602578041397330052) (lf 7600923349557583544374) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95509714830349899919687724) (lf 107760730013756) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 2089198) (lf 95663149137944)) (node (node (lf 26941055131685) (lf 747672310303211528) (lf 26941055131685) (lf 26941055131685)) (lf 97926681079912863791333380) (lf 3277117) (lf 864783491727163420))) (node (node (node (lf 9740205152082650513412) (lf 7084333437505344225310) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702697) (lf 738671706776043540) (lf 11879702697) (lf 11879702697)) (lf 6778560549) (lf 13086818328)) (node (node (lf 3691192343) (lf 94566322077740) (lf 3691192343) (lf 3691192343)) (node (lf 104465887019174) (lf 93463857561642) (lf 104465887019174) (lf 104465887019174)) (lf 1990771) (lf 113262784905294)) (node (node (lf 8486285992611741450374) (lf 927847081589669952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705567) (lf 3350935) (lf 102259682131992)) (node (node (lf 33538124849165) (lf 74772159856648) (lf 33538124849165) (lf 33538124849165)) (lf 44535388872717) (lf 3408207) (lf 837765192095219740))) (node (node (node (lf 9887797121270128132100) (lf 7084324435803647606824) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 92487031319405306755432466) (lf 8560036937906308562980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 16040927463) (lf 139651063988252)) (node (node (lf 33537050976269) (lf 7084360467899201519662) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524816023577) (lf 1044931877553012784) (lf 66524816023577) (lf 66524816023577)) (lf 16443539636) (lf 5100503064)) (node (node (lf 57727112224777) (lf 1144019866924777536) (lf 57727112224777) (lf 57727112224777)) (lf 105015911309471) (lf 3408153) (lf 5637767192)) (node (node (lf 1062946280693858444) (lf 74775381278728) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15973605518) (lf 3490135) (lf 100060390408220))))))
set_option maxRecDepth 524288 in
private def p16660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48c10b830d036226740208143028e05940c982c113ee276423c80b9029a086e12e8278836303fc03681cd067a02f60d08081895e16e2034c9bf023a04e44d4829113be086c4fc89e700d227340e780bd00460104024899d13e603fc036845907c622fc1e0808113b215b405c82d3061e154c2d28278817b15dc4fe821b13ce27e403489cd039e126423889bf023a04e44d4829113be048c0a382c113b202e4169830f04f216a42ad8597044a069a034c57713fa086c4f38471137e047409c89a90522277c09182290362050c0a3816503260b044fb89d901720b4c05e806900ea01cc4d1899d00a200b45b5858d0aae15542d3800b086209f205ec9a913b202e408e81b70366111418482790b4e155c2c68b6b009602f401041b193f2048c0078041009206dc4ce89f3093e0f8c0f281b113f5086e4f3821b0aee27f423889bf027226a414889df0246134426689f713fe0e9c4fd81770a1a1a644e6849d045206dc007807500e6050c4d1899d04da03fc11187e08d3315dc4fe8471137e047409c89a90522277c09181cd133a01040a382c113b202e4169830f04f20c142d286370b65086e2bb89fd08e226fc14889df074e134426689f713f605dc34c89cd0436097e3ee825f04c221fa3eec8ab04da21e234cc4cd13f60a44091849d045206dc00780750286268c1368223115515de4df81390522048c4f3857713ee064c23383fd0286010426884968aef279c22389df0a1611440bb84790912277c2858451027226a430985570c5213d4284c40b13e613be1dd804908e60f1a24bc99d135203fc24b89f2895f18dc2c9449793f20f8c0f287d084d714244ff41398522048c022813913f211b40a1814703260a5415f82c313ee279c4ec89fd08a209ac223c52113fd09762c686390b4d04e6022829113be048c09c899d04ba0a5415f82c313ce27644fe85250242138422b826b028610d421b846713ee142c27786270aa6162c2d28447137e125c13d8309061e273403981b8892f0b3c168815d045e27c2223c12102ee0b4c34c426b89c2048444189de84bb04e44ce80450522277c0918147027e119c238818513ee27f44df8447139a097414e89d90176036212ec47904ba059413580a7134601bc10c805116e21f7447f858f022a156c2bb808e888f0a440918045088e04fc09c899d00e6097c0db41398272125c0f289e6827312bc4e680450522277c14a82bf0586279c4ec89fd03ca149409084e108ae04e41fe888382ca06140c989bf13ee0b4c28584ef0c4e154c2c585a50d332dac003c00704f904e64fe829113be048c4f983e30272050c0c989f70a16239209cc29113be048c21a843708ce04e44fb888302ee26fc11385cb82be00540db44af80da074424b84af13cd125e022829113be048c0a3847308e227cc4fe83e313ce0abc45f4291852227cc23981f513f2279c0f9899d03ce273424b85c68ae7182c2b945c787760f1a257c2950932047c15f82c313be27644fe830f08ae149427081a70b26165c2a9855b0b72189c2d4833f09de0bb413d429183e626740f389cd00da07d44fc8499023e279c0de845907c600bc14883c113b20c3c0d385930aa615b430d8081095e03fc29289a9058627f21e0c02f07720afc16089a913fa03fc2058081078215c62b8862d0b950a460f9899d005e07d44fc83e308b20ee44f381e7139a125c0368499023e06f40918291028a10e423889fd0a4a12bc30d861f0aa6156c2c985cb034e0f04184830f081627645bf89a8852307cc4ce81f513f20f8c22c81e7139a12640de8123030a064c4df89df13ee11e41488553095b186c256429193f226741f18459077201b424c811f13ce164c30781a708660c2418784df13b20a4405d89a901fe0ab43f8449780da126408f81bd024600440118049027601144f989a9077211641f180ff010215b42b885530ab6164c2e581a707820c24187840b13b227f4147c4e3052104f602289a9008226740118011001e0ee4091843708721134233846d08e204f44fb89f913fa0f8c20583c10b8e172c2a9855b0b16183c2b8828f139a01b40e8808101fe279a147c1b7040208b4115822713f6268c4df849708ee014408e843302a61384167828f13b10ff6091804908e6050a112c06f134601b4053899c836322bc34c821b044627344d181b100ea06ca0d8c49f13f606c44578225137e08844f8831513b2238c1fe88c291c70b4c4ef43fd86d20dfc4678851022a1f42112c49f036222bc11289fb087a1a6402b816302be0ff44f8821304de27521fec36913ce277c1d288ce844b27ec4d183fd044a238c4f884bb011a23a41c38850970b277c5c1c2ad13cd2e0627182910022051a5bfc0bb05212df603a824d090a1a640a3843708da06dc11f84d696f708341078b79934627ec03a8b77893e06da5bac28b051a004421c814696e709340574b71823e014410c814e8e430bf417682ff0e412dbe17883010e990e9e4f389ff074e277a2e9c6250ba52db64df89d5040627325b5c47902a1123e31f85ee891b123c211848c96d30f641f34b67893e06ea5b2c3cf077e101c2e4c5c90c72179a5b1c24302c5249613a82d68e930bcc28842f588121042171c2e305ea250c172893485c71dc43aa82e30e910bd617a82eb12492d864d480e913bd111e2238437008a051a5afc11b0259) (ReplayFast.packedGroup 6 0x2620585c713e5000e01989d513ce0e8c02080b903ee008c4fe89f90a4a115c0f689cd0932047c1d380d902a612ac30d861f0aa6156c2c9857b0c56069427a800300120c040684153804627f44f389f90a4a115c24c803313aa04ee2558251042a1872067c03308ce137205cc0330246050c233846d09b9008e4f381b1004607bc0f6899d0276057405c844d03520a3a05cc0d90066275416182c11352277c4ec80ff005a0e8c09080b9067a16e42dd85bd0aa6155c2ad85a50b3a15ec0a9825105de033a147c99d13f2036418389f307c624a20aec1b1004607b4238803302460c240ae830b028a00441478290861700cc160829193b20c2c4f8823b015d057609d80330362008c0f781ed13aa048c13f807516ce06ec4fd843d086226fc08e847d089a0b044ef89d9074605bc0ae8290889b26744fc80d9060e27cc1f189008863015c0af427f806602ba10ac6390b3904ee0d8803313aa048c100813b06120f044df827f02be005402b8b67134608544fd43c1840200cc4ea8123041e08344fd89a300ea2d9a13fc20100662754091843d090606ec4fd8075042a268a0aec2cf05a626fc0ad815d002a10f40dd413b840206c401181ed133a00cc23881ef01b22754091813b028a0b0c16089a913be276407f802d0746048405c833d0b7216ec2de85530aae156c2d286130af6054c13f80cf059e0b4c213842d05de0bcc4df848902ba12044fb413b933a27e406c8049027601144f989a907c603fc3f84023836211c406c803313aa048c0a0814305860b040078023008226a44ef89d9133a03fc1d1812108620cf41e085b90402154c11685a5137e0b4c0a94431806627540918309061606cc4f8823b16e50f0609080b9067a16e42de85530ab616942bd8153019e0b4417789f110f221f41b5887e836311c406c803313aa048c4e6811f074e0f040a0814305860b0402089a913be27644f3899d07460c3c0d843c1874e273408f803313aa0f044f38431017a164c2a989df0b360e8c12a4431939a11c40198123061e07ec4ec8041058205121e0c9cd08e2048c4f383c106120c3c4ec82c1051e00440a243c183ee26744f383a7139a047c06c803313aa10c416183c113510e9e4e6803313aa2db410383a700ae268a218c1f7133a279c4e6811f08e2036401989d502460514006804513520e9c1e0c1b10746277a1d3c9cd00662754091820116da08240af848313f50e660918b7486cf062426e4291852209421a0c6370b150c1e091804908e60512148c59f029a156c2c742798246051c23989f308da27e401989d5133a0f8c5be8b7284bb10cc2af861081b303644ec89df052e279a117c5930453154c113c59b04a108861d18250817b06f401980bd13a906864e689d516da081416d89f081b32e1406c89a8830b094409ec58b0c6e166a06cc2950176011406c413983b2279a05ec0bd0346267424c81f713f102f603681c3034100ce4ef813913522e0c01940698c721652019c291024601a40c28217139a02f44f8822f0066050c006815b05b6276409e821f861e279a09ec29100d2085c4e68185017a27c411781230066050c006815f090627ec24d815b05b62764020899d00da0b3c09e81391352054c2d489e70ab607342cb81a6817b01a409e821f017900ce09c89a908e227f41488069030a0ff4233850913be27dc285844d086a085c4e6813d13e600cc1dc812302ba057c0258057134601bc113821b13e20b6c4ec80b909c2002c27882210aa1089e1678139135211c44fe806908ce14244ef89f70a16113409e80bd13e20b6c1144217830a048c113822d028610d421b85ca827b061409e82910246047c09089cd13b2089c1168143086a10dc0ae8281042d08b6006800f02be10f40db421f830a0a440918309043627341138217036610dc007814284370c344f34217844e06d209ec29107fa27cc0918141027a04fa05ec139052201a40c283fd13e6085c4fe89df0246086c020814308ce11b44fb89f90a1602f410f89e684532764270815309e21694110c6370c4d087e4d4840b08b6277c1cc852509ea18a42ab85b516c20c1a05ec46d13f210d410b89fd00d206144ef8123059e05840ae80570402089c4d189cd13ce01bc0e783990a4a02f419f421b933a04e44d4829100d206141fe89f3042e27f4205845b13be279c1cc849701fe111c1a085bd0ab618ac27a850b09a227da10bc069030a04e44d4829113be048c23881430282003c02082c1133a27644f380ff01720c2c168839904f216942a985b9067a07940e689f9139a127411381b680d301a44f34153817209e2034c06913e215dc4fe84710522048c0a98309061627641608b8082a7048c14889bf00d227c410b89cd043e277c1cc82d5023a04e44d48229133a03fc10d8221045a08ac4fd89a308fa01440a9858f0ab617041b3853313fd086e4df829113be01a44f882d50aee27f4238811d027226a4091800f00ea050c0a389a302ca064c160805113ee27645b580b90435088609189f1043e06dc24e89f903ca1f1a10fc2010442087c5bc4229937e0a444ef806913e20b542bb89fd08e2047409c89a9024601040398143028e05940c982c113ee276423c80b904f2169c2ab858d029a08041108225836e127c4fd42178522277c03489f1073226fc16a857713fa11c408e81391352)) (q (ReplayFast.packedGroup 6 0x8c0b28138829302e418e8023000e000c0c489f713be27fc28688ca826f00cc4ea800713be0e8c05c89cd0046036409188bd026e276418788bb062e0da41b580cf114904de01989d50006277c1d180b9139a047c0118165026e27c4102830d027308bc0d14137800e02e44e6802301b200cc4ea812302720b6c067c209040e27ec4d1848300ae2d8a003c03313be27540678007017200cc5b689bf139a008c001816513aa04dc4fc8499029104e609c88bc826f000c01981990996001c001803313be02e45b689bf139a008c0b289d513f6126c09b81498452047c2c58593029e00140d24139914a0dc41b58398826f00cc06789d481a318e42b740078066277c05c8b6d137e2754215847d13f6001c06882cf05a60b544ec89f10272164c2a9859b019e04da09cc003026202e44e6811f0046036409180bd034a0c24036806f051a26744d184e303ee09144fe89e713f214944814137800602e40198b6d0046059412889d481a3000c4df803313be02e45b689cd023e008c0b289d5026e00140a5858b0aa603444f341378856277c05c803316da273408f8023034a164c2a9859b017200cc5b68023000605944ea83ab049d001e4df847d13f610ac001803313be02e45b689cd023e008c0b280d913aa001c0208137133a09fc452806d048a06944f88593073608a2003c9e70272000c01989bf0856277c05c8b6d139a047c011816513aa0e8c00381a5000a06140a54007806627544ef83a30272048c001819908ce051c4df80b916da273408f816501b2164c2ca85530aae16cc2c683030296001400389d9057e2d8209cc0b900662db44ef842b137e11f44fd89e713aa0e8c16a89f1139a047c01181390aa6164c0d2806f134609141db88aa827300cc4ea89df0006279c1d180b916da008c0b28226800f02e40198b6d137e273408f80230006059406c842b085a06942ca85970aae156c4ef858d0b520b4c003814a81ff02e44e6811f043e02f2068c59b044102e601989d513be02e4067c3a313cd02e60198139017227c406789bf046a000c0c480ff0066048c0a440cf817227c406880ff13be008c001816500662754091814d05a6276418a82c113ce0f044fe80cf0372125424e89f908ae149409d40cf817227c44ef814d05a6276418a83c1059e047407f80230006059401989d50246006c03a82931346110c06781b4829b00cc09c811d017227c44ef80230006059401989d5029a080411d89a3019f0614067414d817227c407f80230066275409181b3036e127c4fd820f11560da445340b9806602e409cc07300ea02ba05cc1390aa6162c0a683450006034409b80ff13be008c0b280d90066275409181b9036e0c2410080b904a226fc2ce815702aa155c2dd815305a2276416089e713fa111c19f41538d2e00841428318829b277c00181650066275424e849f13f6135c1098189137e047416a847d029904e607f80230006059401989d50246166c09c82510402084c11241398046000c0b2803313aa01d44d18211049d034607f812301a204e42338147008209fc11d89f1000604e40c489bf01a208044ef802302ca00cc4ea839b02b904e606880030066066411c84da81a303fc0018033024603444df818913ee04e40a4c1b7093a127c26b413981fe008c0a940ff800600cc0f7813101fe052403a81390361052601981ef000605240d8c367137d052607f803313aa277c4f383a303de27e401180d9024606c45b383090292082c4f8831513b227fc291833f0b7216fc2a9855d0b4a18841358427085e12aa0a4c9df000604d40f7813113ce03fc0198149033206c424f847f13aa0e8c06c81230d3623fc225827913b20b4c47e836905bd09e618a828713e20b5447e426b823a0b4c13d41b18066136207fc03313aa277c4f383a30046000c0b2820101fe08dc11d89bf13e20576128813d0171033e10080b900a227c4067814e82a7003c039827882831554005413981a203fe0f6827e81a3008c06c803313aa048c5bd88a4819f11f411e89fa804706f44f3803313aa07044e681d90046267205cc201023a0b540a6814b08fa01444fd823f13450206020808880f704f412b4003806627540918003037a01ec0a180410272267203dc003037a00cc4ea846d13f207740e2899d139a008e0208073011100262b085808007277c4f3802313fa000c4ce80cf00121094214845b13e60ff418381ef139a0e9c03681a50b26154c2b6807b13520afc223808080f7267403689e701fe00b403d400993ce008c4fe8447019e11b4001899d006627544f383a3004627f406c81230102034405c814503de0afc4e683a71352047c03680ff068616e42de85530ab6164c31581a5085e002427940d18006267401989d513ce0e8c01189fd01b2012402289f3135203fc20583430b7a156c315826b09e90206067846d0046048c4ec80810172050402282c881030484067803313aa279c1d180d903de27341d38080819f034402483bb019e0f1a068c9e7004627f44fc852508ae000c4ce89f307c603442ae862109610346001899d13f2008c4fe803313aa279c1d1852501b216fc07e8342800700cc4ea89e70746008c4fe80d90246010405c81ed03ee27341d389f9023e14940678145000626a415f89d901030c3c05e8081067d000e02080b903ee008c4fe80cf0006) (ReplayFast.packedGroup 6 0xe3e1de838f06190fd628085190935039639483f511a6102407288d505e623043e68113109a057446388cd0212042c04f809d068a0e3446888ab11b210741e484bb0a021474205864b091113c61de8a7487eb1ca446a83f50e52234c06387cc87eb235c46984e705ea17b418187cd0452044c46c884d042a14fc08488cd11a212e404583c907e9138e27f843909f5033e5af80cf04b106660cc83d689c309ac2f644cb8a360cbc29444b387b20fba16ec28105b912c62328382844f089c3e644ab87ca0fbc18185d487330ee45b2412d85760e6208ec45f025902e608e80b884fb0bf45b7422d824e08b20a5c11d02950486090827c829f04740a743bf87720efa1f8c41d07e11036204840c8937107c29b41078842041a24bc41f0a71125620f85348913107c29e43f7883a0fda1fac41d07e90fbe20e83ee87e710741f9412f823604ba209c60d08250f1e30683c6801718b400544738c5a159a0a0c6390281116e31c858688b318942ed440b8c6a102a227c6350c65103e31f840e889b18fc2eb44118c8e1042223c5c30c3110ce2e185ea8863182c2bc442f8c1615a2212c637084910b631b8622884f18dc2ba44258c1e10ca20dc60708351056302841a8827182420d44118c02106a207c6030835102e2fe8414878f17fc20a43c58bf61052005c5590015054608e81508787107c29d43c18a061d2205ec11f017900ce0938032874f04942184139824e04e21d1c12716cd051e0918146828b048c0a2438387760f0a0a1c123028504fe091813e82c304940b041b3824e06ca0afc12502bd056e092815a86ff0eec1e241bb824e06ea0dac127036906de09381b6852704a4149411186fe044210bc1e7042d043604e838302190e6e13d851087330ad415e8a9e833f13b42048339033d0c161828642830b0f245b483d7030a175a0cfc529019a067a1c7c19907a9089e46b822711aa1ca446988cd0602016c24380c705220e3c2f784130c7e15fc077438f89ce0a441bdc28d0a250db616a852886d30a0416242298a02152428c84e70a2218c431f85ef0c7a08a21b3c6350ba10d0e28e841f06b2141429b433f8a061452188c38d0a810c3e18185cc861b1024207430b82460b1a164c2c7059201140a143058c1a17d2181c6470bb906c609381b085ab0b5431e42df8812031c273841105b70a3428842918812031c14842d58c7e18c2168c4090523139c208428f87021502146c48f0c6108ae13883b6844f1edc11587b7044e221c0dc810b110a222443f8345071a0cdc273888b0a02054a145c3110b5e0a1e31f85b6850b10241de840c834714640d1427f8c8e16b213dc1a70c5d09e61e4826b8c8e17e420a424f8c9a08ee31285e2844f1edc113822b8456211a117c50305ce2492115c1130e3d08a620484e70a5203ec20842278f6e21ec113887f044221f4440871f110a102406382290426222a114c88705e6037c281841f0a3a0d6411485370c8a192c32386350c5e15f42fe851501de0f2c20a4229910e1524444422782321c7a112c387021508861b6810a843f17142c2421b8c6a16c210ac4c307f1084e1bd85408423006c044420b871e08262628544840b146c192852883730dcc0854095812a04220a6c14d0bdd06c624e81b6834f191c3224149866e05220d2c41f0a0a0d3c29b41a3883e14141b18536834318fc31e419f8c82058c20841998bde061631f85ce82c718d42f8415d86fe042a0a9c41f0a32152c0a485370c7a053631f86488293152c09dc5190a5104b601a812c827301cc11c8b76826f017c2c586370ac503fe01f808881b3161c31c859d04a5033e10a8586817b126c10e806f034902e60378219034901b601f80d4806701d411581b68047138c27e40078966112a001c03313aa000c0b280230172273408f89df026e033c4f383a3000e27c4186822f0179001e01989d50006001c4ef89e70746033c09b8131031227dc05c89cd023e008c0b2812300da26740fb89f90932113c09d82510a4a166c4fe85530b2603fc05e89d906120b6c271828c80db00cc4ea800313be279c1d180cf01722734011816500da08bc0678003026e04c400380b9139a047c011812301fe02f40d289d90612126c16d828b051a27ec00b843f0482058a067c0b9139a00cc06781a113b2087c09c80330172033c0d089d9000e27341678003026e04c409a818913ee277c08f816501b20524217827b0b4a154c2d983050a1613fc4fe4149827200cc05c80cf034227641678003026e04c409a8007031227dc4ef89cd023e008c0b280d9029207dc4ce806d034e164c2cb85530ab616cc2d4830504f6142c26f84f913f90526019800306ce001a09cc03313aa0eac4ef4137826e02e44e680330272067c06781a1029104e64f3803313aa277c1d18007026e10ac2128003031227dc4ef802302ca00cc4ea82510b3e27fc2ad850d0c2a122209bc003000e06244fb815d08ee27ec4f38137029a04e4160815313e105764f38003000e06244fb89df0046059401989d5074604dc0a682c113fa1144285813913e20b6c06782510912167c0abc62d0c29054e00382db019e000c4ef818913ee27f42858023048222d2067c0070172273401989d50246033a09cc0b9139a00cc4ea8205043604e20a6c0b9139a276418781488273000c01989d513be0e8c05c89cd023e))) (q (q (ReplayFast.packedGroup 6 0x45417b852f0c92068438184e702a6081437c43898b2e045c08a86f705da140c08b81150dfe1c0c1c486fc8b2f045c08a8709022e045414786f90dfe176c2cb86fc8a4f00a409744e9907e20a41de8830870b010403981ed0b8206da1bec4e704090da61c281a882a714bc325844f0c92123c28084e705a2144408a81530b7a02fc17e83350dee0da437881310ddd09d61be8274895b0ef42938331880612b2038c07101690c6e198880e85ef0c6c30484e305ee04543f942f785ee13a4303431b8636182608a81170dea138c08a81170e0e139c17b860786662c6a2edc1170e050c6e08a883e835306a418d454785da0bdc17f87448a4f149c20643818702151a235c46b070515d628185748a5f0d541fa43d586ce0f52244c4890a5d170e281838884130e1410442dd85f20bcc491415582aa0b721c5c38b0411160e20785828b7b140c17685108b730f64031458d850209d2294c4e70a51150e18e85c30635149e11d85f28a1f2c6c15b8aa489e7163454f8b0d054a29aa252c42101ea146c1ed4415877a1d821dbc40b0829068e25281a284cb09941db447b8a3211ea25ec793077a1df2253c437088613da252c0e901da26aa23dc5eb07e9068e2798a6c8137149c0d14097812e026a216c16308290cf613883b48277146428080dd0842102427382d10aae176c2f6848f02c60c0425384a9094a069c13586310c820fd424a847b0a1e04ec1b2833d0b7a16e40ab842d09160f2425e453588e20512293c3db0c9111a623484f684970dbc2a1424989ce14d416841598496056412444fb89ce12a427d43db8342123c273840d00c60f6c293451785aa145a16ec37d05b9181654b82c315a1180e5788b4b038e2ae2300c5030a02251a2ffc5ff09d2139c49945ff926e13ac4be4085810a021c01045fd886e10f424945fb8bf60e941d58b048bf72be41d48b1c80c7102420740618cee19e4010400180c20004031428b849e0a2a2fcc6910d2600822fbc34b064a17d20a9c50106aa054a2fac50109ce054a1c4c3bd05b5043e1c4810e8b2f139c1de820509130c1420643cb8a02122215ac2b50b2d0b0e0df83ca834b15342fa411d8a320692040c0730101046e08d811c81df0b0c07745f58a3a0d2c2f8c50109350b6e27382db081912ae1ec84aa8a27140c17985128bdf17bc2f882af05722a8a2f8cb1916960acc55645ef965e2ae41558b4a8bd719240d085268bc719240d0813a8bbb19a4089867c86f30de41da45db89ce14522ebc191028504ae095857703c215fa2a9c267076d0b2620185528327064c16445d1832616fa2c7c6bd077a1b1228ac51505e9135625c848509a906962a581a4867f01d424f858e81b7036c19f45cf913a226c273889e8b97260c25d897483e301cc0f845c5822e1bf22e1c281072915e602085788b8310dc0a145bf88ce16ee02081428b67119c0ca803b0285063e0c785b28b13017c21785888357045c3ce4161890605820acc1ab02b116de40f81130ee916d643783bd10d116ce240805502c116c61b2895a82b701540ad406980d209522d7c48102bd11f6027847c8b5b120c0af447788ee122a23ec47d029d16a603a83a28b4f227c19788928b4b11cc2cf459d89060e9a2cbc2ad05622aba2cac075046e06da2b8c02f077e15c403e4593893a07ac019458f847e06da2c6c58d14ca0adc54c458d85420a7c52e44978976125a2c5c4c107f10fd62a483f48b0f28ac54881e3160100f601e84650b8d02060f680808b0b16145508a7f02ea26da2c2c58502d205ec4e0458593c205ac5624581893e0daa01cc03900cd15de2c085771442072c509457783a215da2c0ca3f155a0724571457f8afe07340ef8a8c8aff289c0e38a168afb07445a14017801a005c06a457b803a004c044457988da050a2bbc1e3150d06d624f81b48ac314c42ad85608913152428c851104f612521f7c4bb07920f641f78488845f03d4194851b045d15d628882d50a5d0fce245805f062f10bc30b428b87b20fca13ac1a9062d08be13a8357051608ba1bbc377013a043a2b7c4b90a7d09e620e827886f70dec17a422f81c208ba1f4c3bd07d108be1ab822e8adb12a429545698a0614044a64567837e075c0e98ae28797071c0e58b00828f2c0c51781cd15a503be0228471028d002620482f50bda17dc247826b001218c407783cb0a25158628287548abf0ef4186439b8a320e6c24d455d8a02140c4a5455b8a02140c3ac455982c619042964551877a15420f8c1f10361155e273853687830f0406dc27b068501a6034859c81af036c00880d68aab139c28843b1893e08e40db436b80e606da130c26106d60ec22a9c3bd167105660ac802089eb15c41df43e9881a13d41f4455196d213d42064545881a0a36146850e8a7b13b4066833914e514ee2e683d48a730f6420844b380860dfa256c3c90965026e04d8020884b1094256453785b60bd229ac0e90a2114ce02185c68a2b0c1429343c7883e037c28283c70c9e125212fc25f09461352069c01701a5143628c84948a1719240d084ca8a131464280849489ff10fc27b433f85e60cfa113c3c907e1039601e837e80cb233c07282270e5209bc3e688cd08062344089884d013e02cc0588065012a022227ec071011113ee28c852687df093c1f744f9877a0c341f284f588b217ca279c0e713c5) (ReplayFast.packedGroup 6 0x19d436e84950d56140c17982df0db512563318675022606e4345447d84261b820a2c1950289001e25a8006848f0acc12343f183ce110a187c7e30fca0ef43f440f187920ef41ec80f1061e0fc21fac54905e60e6a1e2c54907ea139c285414b88060f2420483bd078a09ac22685cd029511662a4839a86f30de453580ed134d0de607480e713b50dd607e80fb14110dbe3e5810d0f8d0d5e326823b0661097e12f88c508fa216439a87d9023206e4032425f8e6a13ec39a88f705e603d4046837311da239c114c403165903d639580f500ca04643e7421189ce15d201fc03f0422035207ac72b0f9e132c42788df11b6031c046822111ba0adc464408d8452023447080f50452152446f422986ea097c07a808d0452130c1b984a50a920d5a12fc0f5011a1f6c2a487d88453023412f87db06ea04641b7808d04be1f6c47a8375061a17cc22c85d300ca09c41148403029703c402c814a84bf0dd41b780f50a9215343ec822911e6100c1ec83c9018e0664181838f09f2016c25c84bb090a097a1bac0f5011a1cdc2a4873486df03d4046836f11ea1524479436f877a08a21abc11310b508a607a808d11d21524473419983320c3207ac08d095e019407a873311e2023447c837711ba239411483730fae23ac063849a867b146413dc50506c20b72083c3d908220d5a046c08d00ca0cf43eb827b11e2031c29f84b9042a12f446e8303020d0cf6046806504f6153c24a427b811a0194399854f0e69041e046806511ca153c473408d820e085404641078426213c3e781130e55023628881070426023442c885110aa14fc273827a811b14440838271067a0de41a2836f06ea08a429f84b90a4e044c3e487d10a060232293c7350e5a14dc39845118426149c3e9421f84d617b41424107842603d642b85110fad02361ec841d011a038410f88df11b62324204851b01ea160c083421f8792087c198453789ce12b210ccac514ae086456b45278e5e044c429419383260b1a288c1130e650f562f0850707a9143e15489bc89f712943ec44eb957e295410c8acc830b0ef40c24047808e0dfa21fc46309ee10fc24944cb82261f3a261c8ef0a9223b223ec47d0e6912f6476854f11d512be257854b0a9a23da257c8f90a9e23ea252c11310b1126e25d8302892b04643ec447d82261f62237c46b059111762328532846308c42d6444f809e11e40bc8150888700ec2eb442b888612da210c785023220ca181c3030abd043e04e810e8297052c5b4439b89ce14041cd4419867615b2186c0c706190c0e2f683030661104e273855086cf146c20484e70826190c1024305868212bc5b8842b01710b9e2a6850107850b0e27582f90a6d0af62c786ba857717fc4c0897b09da24d2123c45d0a4d049e0928127048d08a611488b4836b0a3c0da853e85730ae42b382c315990ae65488aad038a2a1a15bc4e709960c1416842a982f605d453e412d85ce04b428742a785722a62151c2a307dd0a76153829d05662a6a153ca9f054e2c320c6c18d0b5d087e21085e10bca102c10f8366846708cc12284da854b2d3455881cb15cd0a8611b8481074d054e2a78152853f0a8415282b705720a7c53442a1857a0a8455782a915350a8615082bb15390af652d8a5f0546298215bc2a514ce0a9c53942a5857a0adc1528b12882b15dc2bf81e5039e28321fbc169025d0d5e2f6855e850311bc29941bb80ea06ea0a2c03b08ce05120d9c0750365041e07a80e106ae041a0eac1d505010fbe1f78a9d16260aac58743ef87de2abc14c8b1a87df0a5c14f8aa487db2c641698b10829f00540af407f80d601fa028c051041a053a0eac3ed07de074c0ea8a3e87df0fb451681df0b0d0fb60f081e303ae28aa140c3ed0502283c0f285868503076c14043ed952e285c0ec8aac87af0e5c2a382e2874712f43c24399872e153404d4373813e0fea1b3c419020d093e1e1824f07ed0bd618a83a285cf29ac53782b914b908a645788b3116e139c11488b9115a085429f88b104f712e42564229916e22cc13d806504e21f1c114872705e6044c1da88a706e6212a13dc8b70a92139c0a985f7109622a40ae88a70b7a09ec08e42dd88060fba0c2c40303090a36015839885030774509427585ba1d1c173874c84930bfc3a541a7851a0bd20cfc5e106ce03c20a5c077016904f6129813d029505c6022813e82ab10543af413b850209d206ec17108f9026e04d82f701ba1dca081c26903fd026e06e82f701361daa078c3c908060f5a04dc0dd05ee1dbc27382f701ba1bec07881030e9a026c3ba87690a7e12e426184ad0ed9026e21085190135040e27382f701ba040c20683bd0ed1040e27386fb0bda058c0d3864109961d6c14787750a320fd41b284fb033e0d1439e80650b1a1d1a06ec2f701ba044c40e40dd82260bdc40c80dd0ffa205440982f30b85037617b81131032139c06e8421089e0c24147881f0a32140412483f5092a040c1b283ed0a220be418080e902aa04ec48643ed89721024317863104d610441ed83ed07f225a2227c2f702262064401851b094a207c280835f09360926324864b091e113c12444a59032205440984a5042a14fc2ef881709720cc21c8c5410a7e13141c841558f7e05543f7435b86b6245a297c3f5029a0b421c4c26f01690bde0a98117022a1c1a0a9c389022e)) (q (ReplayFast.packedGroup 6 0xb740dc40b981b602e41f381190171086e145823c81b7027408440b98172082c1e540b9845602e44bd897f0a9225f205cc22b12f61dbc1f983cb021e250408682f301be08ac4bf8501083e25541a183590782147406d86490c96086c16b82d904ee11e40d0828708a208ac4aa80f30d861b04100897d064614ac189849904ba168c2cc8373013a098c4b983f506ce02e412a83d91322103a1fac41903710fce1058212879708ac1e5886e87df04641f3c1150e2d0f8608c878e8797044c3b7407180e202ca1dbc2f313260eda1acc359068e25fa191c32f064625f21e3c34906ba25fa1dfc40101a90dde25d823c849f0d3458f4213822621ba0dcc1b906ee21dc4c6824f12d6084c4c785491315093e0dc898d0a9e262a0dcc37710ee0dcc4c48987131620b41e4877f021604241a2808b013a24740dc811912d506e61bb8877131a084c0dc898f0aba252428c84bb078e105c12743778efe044c416416d82da26ea199c2b306ed0b9e26083fe856b0ccc15a42b385661fdc191892a818b031417386fa86ef249c49b832f0fdd0ae61f0821e80f7125403d81c7057101ee1bb8aa880a305cc106807b00a10ed6006801501110ece027847907e50e9e4e981c713890c16182859a873710c42d04377892a070454942b995be06fc57e429d87f20352149c2b905260a740e081db15190a7654b81cf15050a4e15c856703c2181201bc073006d07761fc81d9867e0fea0aac1550eb9070e26c847f09b9051e20e85b881db051c0768a4103862b92076c1d9038228a200dc293003603b40e1829c81db006c57181d9144d006e0ed81dd038a2882008c01b002100de01b808881d3083455e40e781da039c07489c681db26940768a6280230044044413f807604fa1b8c43509fd0db628c85e30be10d9e22b8424863f14642a582ff0a02139c1b6855485d30bac39082fb05d21d5218cc38706310b06160853485d70bac39187210e490bae175888f05e62272175c2eb0e42224218dc45502fe2d7a17ac1890365034e4f689ef0a3e27aa066c00d01a5031606680c50edd0b9e065881885ab045c38242cb8f960d243e342b782321c6a15ac31f06350ace19b83250fd90abe0b98050854f15cc2d540dd86820372028c47900a1083e22a816d08f2122a06ec20f01b90a8e026805e853f0efc2e48404853b070451f429385260a7450e81cf14550a760f281d115990a4e5168ad1039a2c02132c42112e1087e51a8265147104b6096821f056a297c1598a7284cf25941de897c848f091c14e83ee84cb0f74519424785460a9a10fc12d056a0aac1578a608317062c10f424389ce0a1211fc17b048d08f62a48508846f08f417a423183e617420fbc1f70af1056611b83a7087a1652093c12702b108862a4847a843f015411841b3848616720a5caa102f229ea083c09d0365040611f85a881c321cc43784e710e10356224843b09ee0354070810708fa044c08040d5820e11f433986710ca2004c224801f003a10ec00c84f701aa018207bc409083a0f2410f40d581aa052a070c22101c2041c07b82650d7219bc32b80130892007c21d86b70a921ad427b80d509ce031c53c42658cde195c10981190d65088607b815d0441098627383ca848b1524365422181ee089407b8107048a0884085865d0d921aa436286cb068a0fd2122c10701ee11f4086810b068a09842a782450d5a195435882ff073509161a28397048a0bb42a78013003e007400c839b0cca04640304261883a19a437286af0d3e15a436886eb0812037c25d83c90816192c173424b89760d4c1e142458d960d9c33f40f781ee1a1433681190ca508be1a985f48293139c2a7850105aa052207bc68d01c21a0c083847d0d1203dc34384ad09ce1a4a07bc4b904961a5425d82610d01018e19885df089a0f6420e83bd0606018c07b83e6840b044c333410788fa19ec36a86cf0806199c1dd8013003e1b8c06a80c709e1038607086e90cf611f4371840901e6146c20e8667018e1b5408386ce81c3081423e80130892007c21d80e109ee0354080822f0ce61a2436986d7018e084c15b82338a921b62117c22f0d1a1b34372821306ee06e4085851b0dce1a742ae834505b908be1ec841d0812052c36886710a360a44079842c82970eec20183bd16a229d427380c70cf904061dd86610cbe19a4332840309ce0ef45a840e1840a09c40a582050026007c06a8101061211f4224801d0876006405880b509ee028c03383b506e208cc149819505960a7c07086a0829704042bd820504ce004c00e84410876006413283b30926019c26d80b3048a028a070c41d0a060384252822f0dae1b940a586d0894b107435386a502961a8a24acadf159e074c544440d86fa0b5616a855486cf04643354205881a11f424a83670776112421d867b0ca219e417f867d09ee153c2738b5b16ae08141e6851686cf0d9c08c866086cf03cc20e83d9094a046433483670cc9129608c866686cf153c1b34495881a19c408c865e881b11f435d840d0d79105606382b6881b1b1c1dd84490876100c36486c50b1e13dc2738b50825704ac20a42a787de1034153829c881b0fbc157829c87cb17542f683e50a3e10320cfc3bd06060cc4073819e88fb11f435f8663023219d223ec67508fa1a2c089866288fb1b7c36e84950a9211f224ac6630dbe) (ReplayFast.packedGroup 6 0x1f5216fc22b00c90a9615282df1576073c54742df838e078457942ad92ae04544064299911a04543dc41a38fc2207c1b287a681cf039c0d181cf06f10a5e27384ed0fe903262798299055a0a5c52d40c181920304005417995862ca40bc89de8443139c1104213859a02ec163411184260e040d98110854f0a44273851b065e156210dc523140506be280854905bd048625d821a80ff01fc153812081f303e42944007800e06bc21c430b8606135412e412982520c2a21cc13508950c9e1938958886304543ad832f0ee5105e08a85a68803098c0ea432b822a0cec1958958823b100c08e42ab8806105a13ec2fb04f909d61eb8274802b045400a429985560a6215bc115056d0c8e0c08322877f08ac200414f8472053a093c3bf024d0ece0bc83b286bf1ed408a887486970d2c1af442d930a0454422442b8a060bcc2ab4425895214b2210c1130ed9106e0898746823b0ef41e4811c882f0ef420b44118a3603cc208441982261daa0a3c079028d0f0608a80c70781105e1e484aa8827210408a8980881f20e408a8976881b21cc08a87b2881702e441f436d8a920db2202c1130ee1100643781150f5d0bbe08a87a485c721a408a87a884eb09d4171427d84fa0bbc4a143f5913a026c424435f86be0d7442f43638e220d8c3a643f390e60d8c4a243ef82261dca1a7c11506aa0d3c3d1436b86d61c1a1f4c27d05d50f9e1aa879e87c302e41b3422f822a08bc3f143b18b96244a117c1151056209c414822f1049072e5aa8ab303962ba218dc3d30b120c6a1d1c3a31682279c1e88b3880bb0b9402e41c9955628f40e48ae083c7078c521414f8906053c1d840eb81d629c21eacadf0afa28ea074c0e909d50d0e0278342878f05d458c43c1818a1d1a1dbcad51632072c54f42a98552143c56042a9876e05ac1548a9e876f26d40b489da87470e8c59d83d313c90e8e1e683cf13d10e761ce8b46856326d44f581cb13910a6e14c8a9b0536297a14cc2990562299a1c7c38f16850e7655581cb15c10e3e56f81cb15510df625383710991005600a854f0a96210a00ac8410a9a2112007c015001e019a1b5c1170f6503a60748a5304062942074c20701d10d5e23f846709250d0e012805e866f075c5a3432387a20c8a0f4c1e906d50c8e015845305460c5e18b847683eb11b40fa8442862701ac18941e783ce0cfa041c02f07be13d40414313879a0f7c229857085b7123c14242b7856e0d241a98810856f1f7c1a587ea856b026c382428b9062116441742779036139c1b3424b9302026c43942498b6a21aa114c95512ae139c4ac421194622a7c0e48ad4834b044c4384155887210aa0a4caad05322c420a3c4a907d1047625683d5066104661768248822b04540a482b702920844086811906e602e408e81550f161d94079851d034a19240a38782829304740aa80b9066e0522108c211045204643a1422982aa047410885010a9a046438d83730f161dec12587828423055419b811d017204642fa8353064609dc0ae870a829305241ce85f482ab0454114821102aa0adc1b98155023a02e429f81090972022c08c878b0ef61e0c1e48227095a0ef420183d4845308440aa822902320c4438d422982aa047415b81190eae0bb41b9878b0f0608a43bd42118516055608a80b9056a08440aa8119023a1024188870f01e6146c1ab863b042a1c5416c871282ab046408e815506261c341a1850306b1055608e811906e6139c29f84b906fa153c28182ed05b60d640aa437d8ea61d44256874e84230ad405c828f066e046408e854f044a1c341a1850304220b6c38983dd16890ad61be80b90232047420482b50ece0dcc079851b06ae1e3431d82d908410df605c837d023a04642a787590ab60bb41d182da86fb057415ac1190e390ace15a82b285d30e5c17441498292047218dc02906350d9e115881886b3153c20640638806018a1abc54f06f90b0e20184128197032c161434385da0bfc386432386a60d2c39d4313822a1c3a125c4bb06ae092a08ec11d017106be25f81af0941089e1ec822685bb12e426c42278806089a11dc4bb06ae125a08ec11d047604643cb854b0f29047616e811c81e3100c078411d822a046418987190ec60dcc079851d06961e2408e87410646125a08ec1190626045438c83730f121d8c28e80f30f2a043c3aa811d064719240a3878085bb0c8c08a811906261c643a0879506e605741a985190f1215843c082dd0ef10c8e08a8119021a1c62189c23b02321e5a16cc41d0a710a2e08c8798850f125c0a3864884ef0d4c1a7873884bb0f24201838e8477046411d8795044a1d8c28d82150f121e043bc84030ade018a11dc1150e31084e1c682e0817302e41f782128173084c1f0823b042602e4143825d044a1e4a12ec7910a021cfc1a9851904b908ee10983e1042602e413b82870ec21e44079854f0a3608543c3841d03721ddc1ec8403132a042420d808b0476089a143c119042509de08c87930a021d8439f87930a3a0d4c12ec3730f0e06e416e8776842708ac3b7821304ba0894115895501e60974115895512fa146c10a8973083a25ec3b7831112c206e44a083c907b2100c06f8503076d097605c822b12f60974115897f12fa1464488837302ba25cc4a081b904f6258212ec22b12fe255428e8911078e14041b9897312c2)))) (q (q (q (ReplayFast.packedGroup 6 0x8ac3b781150e0505ae0b581cd03bd02ee09682130176091c0d141c185d2074c0e089b0859b06fc4e4412d859a04b40d1416b82d628c21a8c3d3079e291219fcb1903a228c2187ca0113d2073c4e742e5963205dc56442db871e0b6c0e781e115110b6e57681c715690aee4d781cf13710aa652481cd15d90a5e236804502850a2e1458a2503ca2bba145c1cf039a292a0e4cad7162e07340e38a3703ee2a8200cc1c90032073414541df950a287c0ef8ad48517071c50a41fd83fa0e7211dc06508d1081623084da82d7287c0e38a1082d305a41544019803228920b4c20502d205aa0d1c1a3045608ec43087ef06e624bc499893109c60aec06b83c1125a100c53b423b834608ac20d87ee846701d40d841a3822a1bd408a81a3022e1e820d1c233034604541cb87f309c60b943fb8297166108ce08a87f50a9e1fda0d1c115012a0c443fc412f80b204ba0c9c33f034505560158154825304a40c9422f88d613bc259817881970ef416d40958a6204541a8801501960dcc06d80950212042c1a2810306a613a41878233047608bc05485fa845f02d41178335048908ee05283a5045d08ce08a84e90a3214c400a828b046608ec1de8834845f0054117835b968a0f3c4f7410388d613bc2598383086e040a1a9c531002a2cfc1d28b26851704541cb828b0371032e08a80cb0dd90d461cc81d5822a0b520bcc1d502f10d3e4b3896512c614bc4b042eb92be045441142e9874e26c213ec3e905d209f4175434b8172202a13ec27d0ee10d1e4b18115104d0b46271812c84370edc10d8a8503c22b6210dc1c7039e2a8a069c0d305a2086c50342d18a42149450240f981f20b420a9c1530f810bf61b9821505690bee17e82fb0e0908ce1198824856b005408a83970569032e08a839701960d7a19fc115067e0f9c3f54133826605e215ac2b5068e0d7c04d8842856b0ad43764347822e0454065c0cb0f610cfe1cb835106a60d7a145c28b04c908ce119882a866f131c05083fe86630cc45834321866e0cfc19089b0867f075c0ed89b4866f275c4dc81d313d50cc60f08a92864307844e942f785ee0d9a18fc46d064104ee08a87e4819704543d983310f3e0efc28082ff0a9e045418f845901960d6419a834f0f4204ec3d2433185fe04543d9835308b20efa16dc40316a50a7e12f80b081ab0f34017845307be0a7a041c3cd08a6020a046c0d501190aae19882ab0bbe147c16d430b87b213e4251830a865710c437d42e587ae1bec3f782e50ff906f619581bc865b127c0db432188ce135a0dec1bd10060cb440e42f790362074110881e837b0cd4190880e82ab114c1e883b280cb06f40aa4007800e019216fc55300c9053e0de814e806f06f401b42cb837a16ea0b8c1bd02e100fe0de803e836306f40d842bd837a13f209fc1bd027d0a760de83b483b306f40ec41dd837a0772008c1bd002105660de8158820f06f4083429b837a110a0c9c1bd032506d60de81b4835306a4032429386d2019209dc13b00c9049e0938064810b02140324279837a16ca136c1bd0b7d09a60de858084bf06f419f40ef837a03ba019c1bd006503fe0de80fe827306f409c425b837a0ff2116c1bd045904ce099806483db07b403241ef83de01920f5c1eb00c906b60d68064826304c40324143837a050a122c26900c908f612d806483ff06f425b4089837a02220dbc1bd036d05e60ff8064826b04d40324087810e0192071c403077a10240c28b690baa176413c816301c6157a097c17902ea060c56540cd96862aa40eb8afc807316240974013819a00e2003c013000d025e0098096810b004c04242358026112a010c013004108ce4138459105105ee063842a82d707945518a8102ea26e20b4c1e102d6278c0b489c282d705ec0b58ac6840b08140f089a102f628e2102c997141605d450841fd83fa2adc0e38aee83fb07840e78a8a83f32d040f28a4683e707cc555833715fd07ce0f981d303c22c220f9cab703b62a520e0c1c1135d078e11a815e820703d40818065080206da0a6c86b022a1eaa06ac34b06b621d2064c1f307f901860308ab11432079455d406180c2078c5a6406183c2077c527401f81920a6a00ec1f90526019200cc1df1515004e06a829d0972085410281fd022a004c00f801d003219ec33886730cfe053403041fd83fa081606a8013003e007400c83730bba17e20fec23301aa0dcc0fe83e109ce08143474233847a08cc06a829d098e112421d84f7088a007435e855300ca06dc25b8b4f15ea073c5ae4233847a035410a82330da908f6224843b09ee0354009844504be085411e855300ca12dc0ee84a915e2180c5a581c1028609b4585423d848a1b1a0a6c23d029a090a12fc449087613dc1dd844516ae2d6c1ee8b5d096e154c15e41fd8026007c00e80190cfa19ec2738060835706ac1d481fb87562c620d5cb01074a2bda00dc01b03f60192095c955129e0ef44a840f583fa04ac032408d811a21744848355120d023604683510b610236433835310c90196032811505bd0196378822b00ca06ac1158065011a03d43e4834d068e0dba07ac22b00ca02340ae810f05950236115806504be03d43eb8365011a1f6c22c82ff0de1023612f808d168a0c943e5822505ee1e7207ac3790f3a0dcc07a87d308061f421bcc08d01361f5a1b2c2df022a) (ReplayFast.packedGroup 6 0x28fc10e81e915c5002e00289eb001a2cf4008802b0772008c0928001049a005c52c80af009a006c2d78201169a13641208239166a2b8c00e83a1023e01bc1368255010a167c05b800a803727ac026824d167a2d0c1e7802b168e135c0c085ad054608041208239098a158c59a8ae31146109c037805d06aa023a00bc24d004600040d984d88023008c02b800501660914138800513d6003459e8b43079e008c02b8a5900960ee400b829d14e228fc1ef806b0372101c14685e90bce10a4060802c801b00144f58023000200340088b470036098c12280c9014e2ab452c8b43005205fc22a804d07a6017c2b58447091611d414e815e803700144f58011168e2c040c0800d0046006c0258b4309de2ab400e82470561006e021812509de00740398021050202ea008c45d001b0014011800100222d1c232801b04c6063400685c68037006c15080ae802312140118001002229640d984d7048a096c0ac80f4802300144f58b4307a628fc01280230002022c02680af048a096c55680f502fe11540a7805f062e2d22002c02300020154002826301560914054818b031a057c51f8a5916922d1c5a1843507d60a6c07a822d01aa00e2002c0270046015409280011686135c240803d0b5e063c59e82cf000a28fc0bc801b07be00bc01d831f04f205140f182a1035a08d409382950506296426f80b700fe2c42002c02300aa000401384d70b5e08042408b4316922c040528a5907d6004401881e3166a0e7c082825507360012018ca5904022d245808ae3017a06ac034401184f20042013cb010046015400081b30b5a058452c82410472131c59a801d021e2d0c013827909b9009e082839f05be21b4435840305c5008e564802313d6009c0728b3c804f2b2401189eb0002009c5a3803104e202ac0548a3f14b22d0c1ef8313022a0b9444b4031968e008c4f58001160205cc0188a59014a28fc00d82231686020c1ef82df022a225a018c17308a611e41578591088e122c1e68b42804f2b2401189eb004e2ab40188b01003a05e40b380a514b200dc10680d9023500c65a1802313d6098c05580a9099e28fc52c8b4907be0ffc0e640279592008c4f5800104f209145808027147e02940f68a5901d22b8c58c81ab02de0c14128402784f20b7c5a183df169a2c640b783ad112d008e1e38001004e008c0238b3d09622d1c1e98b42804f013c0158029004e009459e8aad14e228fc183825b057e02040648b1916222b8c58082d3040604f2011c04f0002017c2b5844700462d1c0aa820f076604dc59e8aad08a201245a582c107d9008e027805f085e16842b5843300022d0c203802309de119c59e83df147e0b2c118808116022b8c1018252804708ac027805f0aca116c2b1834100022ab458c823f1696118c58c8aad00460fdc13e8423059e0542011c295163217bc0118148800309bc00081ab0061004601b801c8003000401a8b46800301444f5800104de004400d8a3f160205940c484ef15922cf45a180af079e097c1a18b4901ba158a01ac051000209bc008801b090a02bc137803480a30004137801100362c040c3819515922d1c0d5805114b200d612f84d6800309bc00089eb032a1372000c131034604d41378133002228fc5808165006a09642cf815708e62c640008b47031213bc5648b3d0686011e1e78b428003011c00082f9091900d613781fb160100461378011035600d2008c01104de137202ec207018900461378b01163200441d68b4c8023117459e8b1904f227ac5a18011079e08ac3b4806d01d500d6018808115c609bc580816504b204c42cf81a308e600d40ca818908ba27ac5648b19167a080c027802b00ba04f201ac26f1602059412c859f08e6055c0188131034604d40208b47006a27ac023848d00020be458c404787a200e62e38b3c806b02940c3829e806309bc5808165155a00e45a3845501fe033c01a8031167a011c53840ff80722d1c137801d02f201cc5808037011204bc4f581970086296409c8b3d06462d2201cc26f003a05e40398aad160205942488533167a117c01a80cf006e03fc4f5812f14b2013401c40c584ae1694151403994e200d422f822b168603141e78038825f09bc097801c848f00a45a18b4709ae0f4c22a83b302722b22102c20503fd05de266853e80c30a94134806080fb0ccc159807c82db24544898549122d05061238140829705dc069805b06c61dd2068c0d10b0a052c0b689b2829705fc0a5407d80fa0c9c40e42b180520c6a154c3ef103907960398088825f097c26c409387aa0aa40f281cf144502464f083cf1645000e0978002800b02440028092853f2c045a38a5900a22b22111c29f09ad084610f83df05722c920bec9cb03a2266a068c58502fa034209bc04f026e113a0f0c83d022a25ea099c0870265076e4b68115105d074e489895706ba260a0e6c3eb0446246a066c0cd0662076c0e98ab4838f13741ab84d8803f007c16281a283070ac415d81e1038e27420b5c27d02d505de1f98984828f1efc44d8895113e225c2e7814682d705ac1084141858e068a068c177030626b2061c0c301a207440f28ad481a3287c0e7833e81872b6451c81cd1631007e00f84f280fb0ca419c8802805b00b4068807d022a030c32d865902810d4e4a282f30ee5084e4b78115106104a6233812883bf)) (q (ReplayFast.packedGroup 6 0x8ac09541358456064a099c22b06bd04be115840e825b08ac2064127845609d203ec22b00f904961158264823f08ac1c8409b8456026a08ec22b0a85046e1158600823308ac4a34111845625c2086c22b10d50416115893c81ff08ac40b40f9845625ca07bc22b12f103ce115890e81d708ac3b640e9845621b2070c22b127d037e115897e81bb08ac4a040d9845625f206ac22b12dd0346115876a819f08ac3b940cb84561d32064c22b0ee903161158802818308ac4a840bd84561d6a05dc22b102902de11586fa815f08ac40e408f8456207a046c22b072502161158914810708ac486407f84562442037c22b120901b6115873c80d708ac431406984562192032c22b10bd0186115887280bf08ac388405d84560e5202bc22b122d0156115895a800f048c18e8289000d014617481c1059a26d2027c50109ce14642f5850c800b08ac1b984a3042a00f417e83e1000a013c2db822b0a920aa2027c22b06be15242064005845600f404d824b06be1e9c12480e10a32001407d8514809708ac025809b10bd013605283fa809708ac0b680951242153c48f404984c60914137800f0659011e1158809022a254a01ec047022a0b5402381150f6200c401e40478456013c40d877100ae015411584130096013402489131036260c28c8113008e21c40ae82ad03a601440f040578456013c3b884130096013402481e100ae0ec402382ab0051015e115881b00ab0c440d2405181e60a1a027c22b0826250c023822b009601340248913005200e419e8982809708ac1b9804a809308ac02787710456013c40d804904160692027c049022a075410587b0809b08ac41b811512e9012606d80490456012e43884051035012608a803c808f08ac0ed403d812a210a01cc22b042a00f40048029017214fc25c8047084208ac20c822b0a7e12e401c8303018e1dc2023c22b10d621b407084ac807b08ac004802910361e9c10a8815102e0d9c01cc22b013615bc08e4009806200e40148215007a0024023822b017201243b6841512e90126115832f0172012c4b684150ed5011e115803d042a00c4014896f081e0f24201897d04ce1dcc06381990616016c01a4009845600f410a8031005200244c0896f081e10741e4897d04ce0c444a285030ee6102406f84e1061900261158039007a03cc10a80310052146c004897512da078420183d908120ef416c83e4801308ac004803d0072146c07980310052011c188893c808f08ac10a80b90812090c2f682d9062224fa004c22b007a00e4197851b01e608540188029001202e420484e7048617b4247816305b218c4320876d0a2614b421284850946091426e4009845608540dc896909ce1074004876a807b08ac10a80310052207440a881706221ff4115881b0a0609dc1b380f701be1bea018c115006200f42a7804d04560454018803d0a9e1c1c10a840f0a06037c01483c9083a20c4201883f09d2102407b826b0a0e14ea01ec039009e0c940248115008e1bdc1c6838b007a2cda023c03105fe00e4023804f80920454026c311100101261158039061201340de8115009220fc01482151062103c122822f019501361158049022a00a410a8831081e012e2018b44809300c41768039008f0c9458e403d86921bca01cc225006f00e408a8037101d00e61158037044a256201bc225005200dc115837312a6107440182ad06220f84114875b1272002606380df0a060bcc004403784560ab408a854f0622201c1a581190b861fea018c22b006208941564031822a00c419280290e0a0dcc41b882f107a00dc2378000806f128c254819f048a0b72018c115108100a61158037005204541a38031105100de01481150b8900a6115876904562584115803710d2204c063802912ce00e41a740298456204c204895d006e21a41b9802907b210744b28347052217b42088225129d00e6115803906ba0d8401e4037845600da01fc48f034203e41ed403d929e057449d40398456242c115803901b621a201cc22b0ed200de0898812806b09bc00640318456045417186fd022a20940188095105500c608a803106221ffa018c2ff09ce04542a7850301be16f41ac862f100a09fc18c827305ae0d3408687e2805308ac175401184560d4a006c22b001a045444f8011112e00a411581151136227c28c889d0b9e0fd41b98899006203cc449815d0e4609f40d740318456102408a82d90bda0a1444a40298456152444e40118456003408a88a1112a225c10a889908061c8c44d8147018e0914185400d84561efc3e187c10a9e00340088b1d05fe1bba006c22b0f7e003411587c30f7e1f042a780310f360e1c088802904fa08241278298806308ac3df81530f8500461158011082e1efc19287c2805f2bf44e983cf15f500b64f283e3133100ae1ad8b3e805308ac3dd8115111d009e115803f053a02ac131826f025a10fc1b884a709a6057c0f4806101a2039c10d83af0e4500960328469007e04b2011cb2116560f8c10f4021856e023200dc01710360c0437d4017822a0bea008c893022a1ef2006c115012a1f12005c27d163900162738488800300144f5800d167a2d0c1e7800b160209c400080a7147e0f7c4ae81151041000601180010022002c58082630b5a2d240af843d001a00140c68b4713d62cf45a183cf14b20b9c1f580d51232) (ReplayFast.packedGroup 6 0x5401e8003001e022c0588077058602e2007c0090806006400a803d022a089c09085df091e090c06f400b82260072004c015000604540dc800909ba136c25184b90072044401e8549009d002624281b9002a045401480390222048c01e4007822a001c00c80050012002c07b4009800e006408a80090222002e00a8549007900260078019001200a408a84030006037c063830a8013045400484bb001600a403180dc801f006400281150196032400e80eb0017002413d80288013146400a40078016001c08a8009023203240078014800f005408a8007000a0384075800f807a05ec05c4007883e045425d8007019614141b083c3003a192400a803d0172146401f4007883e04540078105002a146401e80b9000e0dda007c015097600f405c82f304c1002e00a803d022a002c007805f02f60efa00bc33b0059005600d8147002a0454002812f019e0364063801701b2035406d8085093600a200dc0150033045401c4017822604b200ac0af007602bc3838117006204b2009c03d002a023c2a48501025e033c07180d4801f1e8c08a806a8017026c01e4003802609bc0018245001e0454005833506d5002e01e81150016153c1b5400f802609bc0a2803d000600341318245005200e42438017015602a4007815b0096052413c8218802f098c02e803d001a00a42438145005a006402d89e113ba134421f814a8027000c1318245002e004c00d801900420cec0898060804304d405780bb0952053a00dc115012a0cd44224019816e0cec0674013802e000c131824504de00b400782b5007a012c00c811d034604fc00982d0803300b40728021011a2b6c599819d0255005e137800d04c6091414781b5026e00b405580170a7e05dc26780510001000e122800300360094013801b09a2000c137800d048a005c00c40278036098c122823303e2003c056401b8036000c137800d048a042405380a902b205a200dc003048a009c07a400384de003400180770462013400bc029090e00f2001c01b021202a40208003048a00b4137800d0186039c0a2801702ba04e2001c0030212091413785fd0065000e08480a900360264122826f04b60034131802f087a00a40af80930006041c0ae803d028a121c048401b848a0424054802d008209bc26885930052003401e848703920dd400d4041848a09bc12d8171052e0afc02280ef028604a421b8109005f02a40198093005100b60178043005a01041188052808700b40178049004d00d63f3811501e500b6020802f008600bc0208001005a001401a802900b600740ef84a9059204ba028cae103a228f2024c041005e010e2688052805b00bc01684d1008500b60178001008200b44ed80490069010e0298041805e11ac259826f04b603d40568075020500be05a802f00860142017c0b5005e0104028c071011100be033805308c200a4017849d03fd00be017805100f601f41e781bf154d019e00080b50052019c02084ef005e07140f2807d1391019e01480b50642033403383d308ba07ca033c3210002019c017407d95ba0f3c56f40738276020a033c0cd03ae0f3c5534053874600a2026c24504b6013405581f700520e8c0338073079e2d540e7805315d101ce122825b009a02ac01483a303ee2d640e7805315d5019e122804d015607dc187805384c60e12026c24504b628f45228053144a01344cf83f103ea11c452581f9149a0f74292814c809b014c5128217009a286a029ca3d048a096c0cd828b03ea267c52383510051013651b81750019007e07481150f59007637f811501a1003e00e800f03e202ac26c400f803a003a008c83b022a03da007c01109b2134c1378245001e17f40db4011893a00440d8820504de003a008c49d0a7e00a401e800503d607bc05884db00a601d40dd84850146057408583150282007c27280bf009a00541f0811b06f600442a4812504ba03da026c03d0bf60f8408d80d2804708440114049807a005c18080d0803b007424f8005009202c4029807504be04040518225021613241be8237038607bc0a0401d893e00140f8808100e607a401e84dd038600a424284c90072150408a82370bf6007c2a780bf025e102c12e8830800f00fc3244005800a001c033801d048a01340bc401d800a001c03381dd003a02ac07a406780520bf410a803d07c2019c2428373011e048c03e406780ce001426e412389ce14042a480d280fb04b403e80ae80cf0fe403381d90489034e2a281a7077a034406380ba812f00f4297808f811e0324089813280cf001c00280f50966019c0148007000a007404b82db03060f4c137843f03f9025e0038005048a0072033c029000e001400e806701a60914003800501ea007416d80a707a60f3c1ff84cf0395019e03380af06e604b403ec113019d019e10a803b812a051a003c03b000e0e2400281c7048a00ec014800709de00141fc80ad099e079c049403b87f6014c01d800500ce06540c884dc800f0cdc040804102460dcc1fd82bd014e025c2c58005042a0fe426e81c705ea001c098808d00420b8403e81271629024e1d1809305160f341e9817d13e9052e115814a82a308ac0b640218456008200dc22b0035002e115800a829f08ac17b414d8456084a0a4c22b02d5051e115842c828b08ac13e413d8456053209cc22b065504de11581bc8257))) (q (q (ReplayFast.packedGroup 4 0x139c000823b1481003e014823d016a0164058808b001e003400c81150796045400d811300230454068801f0021006e07480f102190066072837f010e02d2006c00d00ee02e401e801501b6001400381150035003601280190042001c08a802f00de020c0018179007a04c4277800d05e2008a017c23d013a02c2012c0b9002a00f4012810a805b03c401440258006001c08a8025016602d404e809f00ee006e041801b004f0b0c014402589460d141108007022a0094058809d00ae089400582a700d90096052810880330424001803d003208ec00a801d005a001c08a809d014a08cc03f84e701d9006600a801d022a000425480190372042c10584e7068a0db40924021821e001c08a802106220542010c015007a0454003806d00fe10540ae800a803b0cec00a401b800e00d200cc0bb000e01ca007c23d014202c2005c005008e007400c800f0036025400180c50696031c0058028803300dc00d80190042044c00d4021822e031200fc2c901fa061200ec0c1022a201a00dc0bd022a1be200cc2ef00d1004607581150e01003e02a81151021002e201830a8013002c09e4007801204540038005022603aa003c0070012001400f40078012001c002800f02ba011a007c01500120014003831100220d7408a803d078a03e2004c0090052) (ReplayFast.packedGroup 2 0x1940038115022601b2000c0090002005400b8087047a02cc050800f065e002c0068115017203ec14981a9068a025a007c077001a02e4014837f0056004c1c58209023d00260008015001a01dc00480a5007a02e402c811500520fec07282c30022044c0744001802a0034007803d003a002405c80790952)) (q (ReplayFast.packedGroup 1 0x401383e08013001c0018005000202d405883e100b2022c0164001800203fa003c0bb0003000427180150346035c29e80b88003003400381150002) (ReplayFast.packedGroup 0 0xc000803d0a9e0052001c001000617ea000c00900ee001c002803d002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16660 : (runProg 6 (evenMask 217) (s16660,get4 s16660 0) p16660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h72 h78 h92 h94 h102 h112 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u104 := (R u120 (R u112 (R u72 Z2095 72) 112) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have good : Claims4 f s16660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5136 u78 78) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z6874,Z1148,Z1148⟩,(R (R (R Z2048 u99 99) u101 101) u111 111),Z3733⟩,⟨⟨Z272,(R Z5318 u100 100),Z272,Z272⟩,⟨Z1281,Z7407,Z1281,Z1281⟩,(R u113 Z2605 113),Z4200⟩,⟨⟨Z724,(R Z5513 u102 102),Z724,Z724⟩,⟨Z1433,(R Z7656 u94 94),Z1433,Z1433⟩,(R u43 Z3005 43),(R (R Z4914 u76 76) u78 78)⟩,⟨⟨Z1008,(R (R Z5786 u124 124) u126 126),Z1008,Z1008⟩,Z1611,Z3439,(R (R (R Z5033 u76 76) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5157 u78 78) u100 100) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1166,(R Z6962 u94 94),Z1166,Z1166⟩,(R u45 (R u43 Z2395 43) 45),Z3814⟩,⟨⟨(R u72 Z336 72),Z5381,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1313,(R Z7448 u92 92),Z1313,Z1313⟩,(R (R Z2731 u101 101) u125 125),Z4424⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5586 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1521,(R (R Z7748 u92 92) u104 104),Z1521,Z1521⟩,Z3171,(R Z4940 u76 76)⟩,⟨⟨Z1063,Z6727,Z1063,Z1063⟩,Z1634,Z3550,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5190 u78 78) u124 124) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,(R Z7007 u94 94),Z1192,Z1192⟩,(R u113 Z2513 113),Z3876⟩,⟨⟨Z463,Z5444,Z463,Z463⟩,⟨Z1342,(R (R Z7522 u92 92) u94 94),Z1342,Z1342⟩,(R u120 Z2819 120),(R Z4565 u106 106)⟩,⟨⟨Z931,(R Z5666 u106 106),Z931,Z931⟩,⟨Z1542,(R (R Z7782 u94 94) u104 104),Z1542,Z1542⟩,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R Z4976 u76 76) u124 124)⟩,⟨⟨Z1097,Z6801,Z1097,Z1097⟩,Z1756,Z3609,(R (R Z5085 u78 78) u124 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5237,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u120 Z1236 120),Z7200,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u113 Z2549 113),(R (R Z4092 u76 76) u102 102)⟩,⟨⟨(R u43 Z531 43),(R Z5480 u100 100),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z7600 u94 94),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u49 Z2902 49),Z4672⟩,⟨⟨Z986,(R (R Z5755 u100 100) u106 106),Z986,Z986⟩,Z1590,Z3339,(R (R Z5006 u76 76) u106 106)⟩,⟨⟨Z1113,(R Z6843 u92 92),Z1113,Z1113⟩,Z1959,Z3683,(R Z5105 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5141 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1152,Z6912,Z1152,Z1152⟩,(R u45 (R u43 Z2103 43) 45),Z3739⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5325 u126 126),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1299,(R Z7417 u104 104),Z1299,Z1299⟩,(R Z2650 u56 56),(R Z4224 u102 102)⟩,⟨⟨(R (R (R (R Z772 u75 75) u77 77) u80 80) u111 111),Z5541,(R (R (R (R Z772 u75 75) u77 77) u80 80) u111 111),(R (R (R (R Z772 u75 75) u77 77) u80 80) u111 111)⟩,⟨Z1466,Z7678,Z1466,Z1466⟩,Z3065,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z1019,(R (R Z5817 u102 102) u106 106),Z1019,Z1019⟩,Z1615,Z3495,(R (R Z5039 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5163 u78 78) u100 100) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1176,Z6969,Z1176,Z1176⟩,(R u49 Z2494 49),Z3843⟩,⟨⟨(R u72 Z385 72),Z5420,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1317,(R (R Z7455 u94 94) u104 104),Z1317,Z1317⟩,Z2754,Z4476⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5600 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1526,(R (R Z7754 u92 92) u104 104),Z1526,Z1526⟩,(R Z3181 u46 46),(R Z4956 u76 76)⟩,⟨⟨Z1070,(R Z6758 u104 104),Z1070,Z1070⟩,(R u16 Z1639 16),Z3557,(R (R Z5064 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,(R Z7023 u104 104),Z1198,Z1198⟩,(R u113 Z2518 113),Z3882⟩,⟨⟨Z474,(R Z5455 u100 100),Z474,Z474⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z7535 u94 94),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,Z2839,(R Z4584 u126 126)⟩,⟨⟨Z936,(R (R Z5681 u102 102) u106 106),Z936,Z936⟩,⟨Z1574,(R Z7791 u94 94),Z1574,Z1574⟩,Z3265,(R (R Z4988 u76 76) u124 124)⟩,⟨⟨Z1101,(R Z6809 u94 94),Z1101,Z1101⟩,(R u43 Z1789 43),Z3633,(R Z5090 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5268 u100 100),Z194,Z194⟩,⟨(R u120 (R u72 Z1243 72) 120),Z7246,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,(R u113 Z2553 113),(R (R Z4116 u76 76) u126 126)⟩,⟨⟨(R u16 Z577 16),(R Z5487 u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1418,Z7613,Z1418,Z1418⟩,Z2959,(R (R Z4724 u124 124) u126 126)⟩,⟨⟨Z991,(R Z5761 u102 102),Z991,Z991⟩,Z1599,Z3357,(R (R Z5012 u76 76) u100 100)⟩,⟨⟨Z1124,(R Z6851 u94 94),Z1124,Z1124⟩,(R Z1969 u46 46),Z3691,(R (R Z5109 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5147 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1156,(R Z6936 u92 92),Z1156,Z1156⟩,(R (R Z2178 u44 44) u46 46),Z3774⟩,⟨⟨(R Z324 u8 8),(R Z5360 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1305,(R Z7425 u94 94),Z1305,Z1305⟩,(R u120 Z2667 120),(R Z4246 u126 126)⟩,⟨⟨(R (R (R Z776 u75 75) u77 77) u111 111),(R Z5545 u106 106),(R (R (R Z776 u75 75) u77 77) u111 111),(R (R (R Z776 u75 75) u77 77) u111 111)⟩,⟨Z1489,(R Z7701 u94 94),Z1489,Z1489⟩,(R Z3075 u44 44),(R Z4927 u76 76)⟩,⟨⟨Z1027,Z6121,Z1027,Z1027⟩,Z1619,Z3506,(R (R (R Z5045 u76 76) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5170 u78 78) u102 102) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,(R (R Z6992 u92 92) u94 94),Z1181,Z1181⟩,(R u49 Z2502 49),Z3859⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z5424,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1321,(R (R Z7460 u94 94) u128 128),Z1321,Z1321⟩,(R Z2760 u56 56),Z4512⟩,⟨⟨Z920,Z5610,Z920,Z920⟩,⟨Z1531,(R (R Z7768 u92 92) u128 128),Z1531,Z1531⟩,Z3211,(R (R Z4960 u76 76) u106 106)⟩,⟨⟨Z1083,Z6781,Z1083,Z1083⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),Z3575,(R (R Z5070 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5214 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1223 u56 56),(R Z7086 u94 94),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u49 Z2524 49),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z483,Z5466,Z483,Z483⟩,⟨Z1361,Z7574,Z1361,Z1361⟩,(R u120 Z2879 120),(R (R Z4616 u100 100) u126 126)⟩,⟨⟨Z960,(R Z5709 u102 102),Z960,Z960⟩,⟨Z1580,(R Z7821 u104 104),Z1580,Z1580⟩,Z3317,(R (R Z4994 u76 76) u102 102)⟩,⟨⟨Z1105,Z6814,Z1105,Z1105⟩,Z1853,Z3654,(R (R Z5094 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5274 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z7261 u94 94),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,(R u113 Z2557 113),(R (R Z4156 u78 78) u100 100)⟩,⟨⟨(R u45 Z622 45),(R (R Z5496 u106 106) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1422,Z7628,Z1422,Z1422⟩,Z2970,(R (R Z4906 u76 76) u78 78)⟩,⟨⟨Z995,(R Z5767 u102 102),Z995,Z995⟩,Z1603,Z3375,(R (R Z5018 u76 76) u124 124)⟩,⟨⟨Z1131,(R Z6857 u104 104),Z1131,Z1131⟩,Z2018,Z3710,(R (R Z5119 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5151 u78 78) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1160,(R Z6945 u128 128),Z1160,Z1160⟩,(R u45 Z2308 45),Z3800⟩,⟨⟨(R u72 Z331 72),Z5375,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1309,(R Z7434 u92 92),Z1309,Z1309⟩,(R u49 Z2688 49),(R Z4338 u102 102)⟩,⟨⟨(R u16 Z789 16),(R Z5552 u100 100),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R Z7737 u92 92) u94 94),(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,(R u45 Z3108 45),(R (R Z4934 u76 76) u124 124)⟩,⟨⟨(R Z1040 u92 92),(R Z6722 u94 94),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1626,Z3525,(R (R Z5056 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5176 u78 78) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R Z6997 u92 92),Z1187,Z1187⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R u1 Z414 1),Z5430,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1325,Z7484,Z1325,Z1325⟩,Z2787,Z4552⟩,⟨⟨Z924,Z5653,Z924,Z924⟩,⟨Z1538,(R (R Z7776 u94 94) u104 104),Z1538,Z1538⟩,Z3235,(R Z4967 u76 76)⟩,⟨⟨Z1093,Z6789,Z1093,Z1093⟩,(R u49 (R u1 Z1688 1) 49),Z3598,(R Z5074 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5220 u126 126),Z141,Z141⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7141 u94 94),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u49 Z2528 49),(R Z4081 u76 76)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z5472,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1385,(R Z7593 u92 92),Z1385,Z1385⟩,(R (R u120 (R Z2890 u104 104) 120) u128 128),(R Z4648 u102 102)⟩,⟨⟨Z979,(R Z5715 u126 126),Z979,Z979⟩,⟨Z1585,(R Z7833 u104 104),Z1585,Z1585⟩,Z3321,(R Z5001 u76 76)⟩,⟨⟨Z1109,(R Z6833 u104 104),Z1109,Z1109⟩,(R u45 Z1892 45),Z3674,(R (R Z5100 u78 78) u126 126)⟩⟩,⟨⟨⟨Z267,Z5313,Z267,Z267⟩,⟨Z1275,(R Z7292 u128 128),Z1275,Z1275⟩,(R u49 Z2579 49),(R (R Z4168 u78 78) u106 106)⟩,⟨⟨Z677,(R Z5507 u124 124),Z677,Z677⟩,⟨Z1429,(R (R Z7651 u92 92) u128 128),Z1429,Z1429⟩,(R (R Z2994 u124 124) u126 126),(R (R Z4910 u76 76) u78 78)⟩,⟨⟨Z999,Z5773,Z999,Z999⟩,Z1607,Z3388,(R (R (R Z5026 u76 76) u100 100) u124 124)⟩,⟨⟨(R Z1143 u94 94),(R Z6870 u104 104),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R (R (R (R Z2043 u99 99) u101 101) u104 104) u111 111),Z3716,(R Z5126 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5138 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1149,Z6879,Z1149,Z1149⟩,Z2050,Z3735⟩,⟨⟨(R Z273 u8 8),(R Z5319 u102 102),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1283,Z7411,Z1283,Z1283⟩,(R u113 Z2614 113),Z4212⟩,⟨⟨(R u16 Z727 16),(R Z5519 u126 126),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1434,(R Z7658 u94 94),Z1434,Z1434⟩,(R u43 Z3009 43),(R (R (R Z4915 u76 76) u78 78) u106 106)⟩,⟨⟨Z1009,(R Z5787 u124 124),Z1009,Z1009⟩,Z1612,Z3462,(R (R (R Z5034 u76 76) u102 102) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5158 u78 78) u100 100),Z35,Z35⟩,⟨Z1167,(R Z6965 u104 104),Z1167,Z1167⟩,(R u49 Z2490 49),Z3818⟩,⟨⟨Z352,(R Z5389 u100 100),Z352,Z352⟩,⟨Z1314,(R Z7449 u92 92),Z1314,Z1314⟩,Z2734,(R Z4436 u100 100)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5588,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1522,(R Z7749 u92 92),Z1522,Z1522⟩,Z3173,(R Z4942 u76 76)⟩,⟨⟨Z1064,(R Z6742 u104 104),Z1064,Z1064⟩,Z1636,Z3551,(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5191 u78 78) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R (R Z7008 u94 94) u128 128),Z1193,Z1193⟩,(R u113 Z2515 113),Z3878⟩,⟨⟨Z466,(R Z5446 u102 102),Z466,Z466⟩,⟨Z1353,(R (R Z7525 u92 92) u104 104),Z1353,Z1353⟩,(R u120 Z2821 120),(R Z4567 u106 106)⟩,⟨⟨Z932,(R Z5669 u124 124),Z932,Z932⟩,⟨Z1545,(R (R Z7783 u94 94) u104 104),Z1545,Z1545⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z4977 u76 76) u126 126)⟩,⟨⟨Z1098,Z6802,Z1098,Z1098⟩,(R (R (R Z1778 u100 100) u102 102) u106 106),Z3613,(R (R Z5086 u78 78) u126 126)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5248,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u120 (R u72 Z1237 72) 120),(R Z7217 u92 92),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,(R u113 Z2550 113),(R Z4096 u76 76)⟩,⟨⟨Z567,(R Z5481 u102 102),Z567,Z567⟩,⟨Z1414,(R Z7601 u94 94),Z1414,Z1414⟩,(R u113 Z2928 113),(R (R Z4684 u106 106) u124 124)⟩,⟨⟨Z988,(R (R Z5758 u100 100) u124 124),Z988,Z988⟩,Z1591,Z3351,(R (R Z5009 u76 76) u124 124)⟩,⟨⟨Z1114,(R Z6844 u92 92),Z1114,Z1114⟩,Z1962,Z3684,(R (R Z5106 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5142 u78 78) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1153,Z6932,Z1153,Z1153⟩,Z2175,Z3756⟩,⟨⟨Z300,Z5326,Z300,Z300⟩,⟨Z1301,Z7418,Z1301,Z1301⟩,(R Z2651 u56 56),Z4228⟩,⟨⟨(R (R (R (R Z773 u75 75) u77 77) u80 80) u111 111),(R Z5542 u100 100),(R (R (R (R Z773 u75 75) u77 77) u80 80) u111 111),(R (R (R (R Z773 u75 75) u77 77) u80 80) u111 111)⟩,⟨Z1467,Z7683,Z1467,Z1467⟩,Z3067,(R Z4923 u76 76)⟩,⟨⟨Z1021,(R (R (R Z5825 u102 102) u106 106) u124 124),Z1021,Z1021⟩,Z1616,Z3498,(R (R Z5040 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5164 u78 78) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1177,(R Z6973 u94 94),Z1177,Z1177⟩,(R u49 Z2495 49),Z3845⟩,⟨⟨(R u72 Z391 72),Z5421,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1318,(R Z7456 u94 94),Z1318,Z1318⟩,(R Z2756 u56 56),Z4488⟩,⟨⟨Z883,(R Z5606 u126 126),Z883,Z883⟩,⟨Z1527,(R (R Z7755 u92 92) u104 104),Z1527,Z1527⟩,(R Z3182 u46 46),(R (R Z4957 u76 76) u100 100)⟩,⟨⟨Z1071,Z6760,Z1071,Z1071⟩,(R u16 Z1642 16),Z3560,(R (R Z5065 u78 78) u102 102)⟩⟩,⟨⟨⟨Z88,Z5208,Z88,Z88⟩,⟨Z1199,Z7027,Z1199,Z1199⟩,(R u113 Z2521 113),Z3883⟩,⟨⟨Z475,(R Z5461 u124 124),Z475,Z475⟩,⟨(R Z1357 u92 92),(R Z7552 u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u120 Z2867 120),Z4588⟩,⟨⟨Z957,(R Z5697 u106 106),Z957,Z957⟩,⟨Z1576,(R Z7792 u94 94),Z1576,Z1576⟩,Z3268,(R Z4991 u76 76)⟩,⟨⟨Z1102,Z6811,Z1102,Z1102⟩,Z1847,Z3635,(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5269 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1244 72),(R (R Z7248 u92 92) u94 94),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u113 Z2554 113),(R Z4120 u76 76)⟩,⟨⟨Z579,(R Z5491 u124 124),Z579,Z579⟩,⟨Z1419,(R Z7618 u104 104),Z1419,Z1419⟩,Z2962,(R Z4732 u126 126)⟩,⟨⟨Z992,(R (R Z5762 u102 102) u106 106),Z992,Z992⟩,Z1600,Z3359,(R (R Z5013 u76 76) u102 102)⟩,⟨⟨Z1125,(R Z6852 u94 94),Z1125,Z1125⟩,Z2006,Z3696,(R Z5114 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5148 u78 78) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1157,(R Z6937 u94 94),Z1157,Z1157⟩,(R u43 Z2224 43),Z3794⟩,⟨⟨(R Z325 u8 8),Z5363,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1306,(R Z7428 u104 104),Z1306,Z1306⟩,(R (R Z2678 u100 100) u124 124),(R Z4248 u126 126)⟩,⟨⟨(R u16 Z778 16),(R Z5548 u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1490,(R Z7703 u94 94),Z1490,Z1490⟩,(R Z3076 u44 44),(R (R Z4929 u76 76) u102 102)⟩,⟨⟨Z1028,(R (R Z6545 u92 92) u104 104),Z1028,Z1028⟩,Z1622,Z3517,(R (R Z5046 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5171 u78 78) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R Z6994 u92 92),Z1182,Z1182⟩,(R u49 Z2505 49),Z3860⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R Z5425 u106 106),(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1322,Z7469,Z1322,Z1322⟩,(R u120 Z2764 120),Z4516⟩,⟨⟨Z921,(R Z5611 u106 106),Z921,Z921⟩,⟨Z1532,(R Z7769 u94 94),Z1532,Z1532⟩,Z3220,(R (R Z4963 u76 76) u124 124)⟩,⟨⟨Z1089,(R Z6783 u92 92),Z1089,Z1089⟩,(R (R (R Z1675 u80 80) u94 94) u128 128),Z3581,(R (R Z5071 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5215,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z7098 u94 94),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u49 Z2525 49),(R Z4056 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5467 u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1362,Z7576,Z1362,Z1362⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R Z4628 u102 102) u106 106)⟩,⟨⟨Z962,Z5710,Z962,Z962⟩,⟨Z1581,(R (R Z7822 u104 104) u128 128),Z1581,Z1581⟩,Z3318,(R Z4995 u76 76)⟩,⟨⟨Z1106,(R Z6820 u94 94),Z1106,Z1106⟩,Z1856,Z3656,(R Z5095 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5275 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z7263 u94 94),Z1254,Z1254⟩,(R u113 Z2558 113),(R (R Z4160 u78 78) u102 102)⟩,⟨⟨(R u45 Z628 45),(R (R Z5497 u106 106) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1423,(R Z7629 u128 128),Z1423,Z1423⟩,Z2971,(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z996,(R Z5768 u106 106),Z996,Z996⟩,Z1604,Z3378,(R (R Z5019 u76 76) u126 126)⟩,⟨⟨Z1133,(R Z6863 u104 104),Z1133,Z1133⟩,Z2020,Z3712,(R (R Z5121 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5154 u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,Z6954,Z1161,Z1161⟩,(R (R u45 Z2312 45) u46 46),Z3810⟩,⟨⟨(R u72 Z333 72),(R Z5376 u106 106),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1310,(R Z7435 u94 94),Z1310,Z1310⟩,(R u49 Z2694 49),Z4372⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5559 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R Z7739 u92 92) u94 94),(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,(R u45 Z3115 45),(R (R Z4935 u76 76) u126 126)⟩,⟨⟨Z1042,Z6724,Z1042,Z1042⟩,Z1630,Z3545,(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5177 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1188,(R (R Z7003 u94 94) u104 104),Z1188,Z1188⟩,(R u113 Z2509 113),Z3873⟩,⟨⟨(R u65 Z440 65),Z5432,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,(R Z7485 u128 128),Z1326,Z1326⟩,Z2807,(R Z4556 u100 100)⟩,⟨⟨Z926,(R Z5663 u100 100),Z926,Z926⟩,⟨Z1539,(R Z7777 u94 94),Z1539,Z1539⟩,Z3236,(R Z4968 u76 76)⟩,⟨⟨Z1094,(R Z6796 u92 92),Z1094,Z1094⟩,(R u113 (R u65 Z1714 65) 113),Z3599,(R Z5076 u78 78)⟩⟩,⟨⟨⟨Z161,Z5221,Z161,Z161⟩,⟨(R u72 Z1230 72),Z7191,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u49 Z2530 49),(R Z4083 u76 76)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5475 u100 100) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1397,(R Z7597 u94 94),Z1397,Z1397⟩,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R Z4652 u106 106)⟩,⟨⟨Z983,Z5716,Z983,Z983⟩,⟨Z1586,(R (R Z7842 u104 104) u128 128),Z1586,Z1586⟩,Z3322,(R Z5002 u76 76)⟩,⟨⟨Z1110,(R (R Z6839 u92 92) u94 94),Z1110,Z1110⟩,Z1949,Z3675,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5315,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1276,(R Z7401 u92 92),Z1276,Z1276⟩,(R u49 Z2587 49),(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R u16 Z683 16),(R Z5508 u126 126),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1430,(R Z7653 u94 94),Z1430,Z1430⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z4911 u76 76) u78 78)⟩,⟨⟨Z1003,(R (R Z5776 u106 106) u124 124),Z1003,Z1003⟩,Z1608,Z3415,(R (R (R Z5027 u76 76) u100 100) u126 126)⟩,⟨⟨(R Z1145 u94 94),(R Z6871 u104 104),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R (R (R (R Z2044 u99 99) u101 101) u104 104) u111 111),Z3718,(R Z5127 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5139 u78 78) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1150,(R Z6880 u128 128),Z1150,Z1150⟩,(R (R Z2072 u8 8) u56 56),Z3737⟩,⟨⟨(R u72 Z276 72),(R Z5321 u106 106),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1286,(R Z7413 u92 92),Z1286,Z1286⟩,Z2628,Z4216⟩,⟨⟨(R u16 Z732 16),Z5522,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1435,(R (R Z7659 u94 94) u128 128),Z1435,Z1435⟩,(R u43 Z3018 43),(R (R (R Z4918 u76 76) u78 78) u124 124)⟩,⟨⟨Z1016,(R Z5788 u126 126),Z1016,Z1016⟩,Z1613,Z3467,(R (R Z5035 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5159 u78 78) u100 100) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,Z6966,Z1168,Z1168⟩,(R u49 Z2491 49),Z3830⟩,⟨⟨(R u72 Z380 72),Z5418,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1315,(R Z7451 u92 92),Z1315,Z1315⟩,Z2742,(R Z4440 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5595 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1523,(R Z7750 u92 92),Z1523,Z1523⟩,Z3176,(R (R Z4949 u76 76) u124 124)⟩,⟨⟨Z1065,Z6751,Z1065,Z1065⟩,(R u16 Z1637 16),Z3553,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5192 u78 78) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,Z7017,Z1194,Z1194⟩,(R u113 Z2516 113),Z3880⟩,⟨⟨Z471,(R Z5452 u126 126),Z471,Z471⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z7526 u92 92),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u120 Z2822 120),(R Z4568 u106 106)⟩,⟨⟨Z933,(R Z5670 u126 126),Z933,Z933⟩,⟨Z1572,(R (R (R Z7786 u94 94) u104 104) u128 128),Z1572,Z1572⟩,(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z4979 u76 76)⟩,⟨⟨Z1099,Z6806,Z1099,Z1099⟩,(R (R (R Z1779 u100 100) u102 102) u106 106),Z3620,(R Z5087 u78 78)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5258,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1238,(R Z7238 u92 92),Z1238,Z1238⟩,(R u113 Z2551 113),(R (R Z4100 u76 76) u106 106)⟩,⟨⟨(R u16 Z571 16),(R (R Z5485 u102 102) u124 124),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1416,(R Z7603 u94 94),Z1416,Z1416⟩,Z2946,(R (R Z4688 u106 106) u126 126)⟩,⟨⟨Z989,(R (R Z5759 u100 100) u126 126),Z989,Z989⟩,Z1592,Z3352,(R (R Z5010 u76 76) u126 126)⟩,⟨⟨Z1115,(R Z6849 u94 94),Z1115,Z1115⟩,(R Z1964 u46 46),Z3688,(R (R Z5107 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5145 u78 78) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,Z6933,Z1154,Z1154⟩,(R (R Z2176 u44 44) u46 46),Z3763⟩,⟨⟨Z320,Z5330,Z320,Z320⟩,⟨Z1302,Z7419,Z1302,Z1302⟩,(R Z2653 u56 56),(R Z4232 u106 106)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z5543 u102 102),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1468,(R (R Z7688 u92 92) u94 94),Z1468,Z1468⟩,Z3070,(R Z4925 u76 76)⟩,⟨⟨Z1022,(R (R (R Z5826 u102 102) u106 106) u126 126),Z1022,Z1022⟩,Z1617,Z3500,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5166 u78 78) u102 102) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1178,Z6978,Z1178,Z1178⟩,(R u49 Z2496 49),Z3854⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z5422 u100 100),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1319,(R Z7457 u94 94),Z1319,Z1319⟩,(R Z2757 u56 56),(R Z4492 u106 106)⟩,⟨⟨Z906,(R Z5608 u100 100),Z906,Z906⟩,⟨Z1528,(R (R (R Z7758 u92 92) u104 104) u128 128),Z1528,Z1528⟩,(R Z3183 u46 46),(R (R Z4958 u76 76) u102 102)⟩,⟨⟨Z1072,Z6779,Z1072,Z1072⟩,Z1643,Z3572,(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5212,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,Z7029,Z1201,Z1201⟩,Z2522,Z3884⟩,⟨⟨Z478,(R Z5464 u100 100),Z478,Z478⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z7569 u94 94),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u120 Z2870 120),(R (R Z4600 u100 100) u106 106)⟩,⟨⟨Z958,(R Z5707 u126 126),Z958,Z958⟩,⟨Z1577,(R (R Z7793 u94 94) u128 128),Z1577,Z1577⟩,Z3271,(R Z4992 u76 76)⟩,⟨⟨Z1103,(R Z6812 u104 104),Z1103,Z1103⟩,Z1849,Z3652,(R Z5092 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5270,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u120 Z1245 120),(R Z7253 u92 92),(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R u113 Z2555 113),(R Z4124 u78 78)⟩,⟨⟨(R u16 Z582 16),(R Z5492 u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1420,(R Z7619 u104 104),Z1420,Z1420⟩,Z2965,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨Z993,(R (R Z5765 u102 102) u124 124),Z993,Z993⟩,Z1601,Z3372,(R Z5014 u76 76)⟩,⟨⟨Z1127,(R Z6854 u94 94),Z1127,Z1127⟩,Z2008,Z3707,(R Z5116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5149 u78 78) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z6941,Z1158,Z1158⟩,(R (R u43 Z2225 43) u44 44),Z3795⟩,⟨⟨(R u72 Z328 72),(R Z5373 u100 100),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1307,Z7429,Z1307,Z1307⟩,Z2681,Z4252⟩,⟨⟨(R u16 Z780 16),(R Z5549 u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1503,(R (R Z7733 u92 92) u94 94),Z1503,Z1503⟩,(R Z3077 u44 44),(R Z4930 u76 76)⟩,⟨⟨Z1031,(R (R Z6669 u104 104) u128 128),Z1031,Z1031⟩,Z1623,Z3519,(R (R (R Z5054 u76 76) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5172 u78 78) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1185,(R (R Z6995 u92 92) u104 104),Z1185,Z1185⟩,(R u113 Z2506 113),Z3861⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R Z5428 u124 124),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1323,(R Z7475 u104 104),Z1323,Z1323⟩,(R u120 Z2773 120),(R Z4532 u106 106)⟩,⟨⟨Z922,(R Z5614 u124 124),Z922,Z922⟩,⟨Z1534,(R Z7772 u94 94),Z1534,Z1534⟩,Z3232,(R (R Z4964 u76 76) u126 126)⟩,⟨⟨Z1090,(R Z6784 u94 94),Z1090,Z1090⟩,(R (R (R Z1676 u80 80) u92 92) u128 128),Z3582,(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5216 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z7109 u94 94),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u49 Z2526 49),(R Z4076 u76 76)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5470 u124 124),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1365,(R (R Z7588 u92 92) u94 94),Z1365,Z1365⟩,(R (R u120 Z2888 120) u128 128),(R (R Z4640 u102 102) u124 124)⟩,⟨⟨Z967,(R Z5711 u106 106),Z967,Z967⟩,⟨Z1582,Z7823,Z1582,Z1582⟩,Z3319,(R (R Z4999 u76 76) u124 124)⟩,⟨⟨Z1107,(R Z6823 u104 104),Z1107,Z1107⟩,(R Z1858 u44 44),Z3671,(R (R Z5096 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5276,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1255,(R Z7272 u104 104),Z1255,Z1255⟩,Z2575,(R Z4164 u78 78)⟩,⟨⟨(R u45 Z634 45),(R Z5498 u106 106),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1425,(R Z7632 u128 128),Z1425,Z1425⟩,Z2972,(R (R Z4908 u76 76) u78 78)⟩,⟨⟨Z997,(R Z5771 u124 124),Z997,Z997⟩,Z1605,Z3382,(R Z5020 u76 76)⟩,⟨⟨Z1134,Z6865,Z1134,Z1134⟩,Z2021,Z3713,(R (R Z5124 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5155 u78 78) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,Z6959,Z1164,Z1164⟩,(R u45 (R u43 Z2393 43) 45),Z3811⟩,⟨⟨(R u72 Z334 72),(R Z5379 u124 124),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1311,Z7442,Z1311,Z1311⟩,(R u113 Z2714 113),(R Z4400 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5560 u102 102) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z7740 u92 92) u94 94) u128 128),(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,(R u45 Z3121 45),(R Z4936 u76 76)⟩,⟨⟨Z1044,(R Z6725 u104 104),Z1044,Z1044⟩,(R u16 Z1631 16),Z3546,(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5180 u78 78) u106 106) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1189,(R Z7004 u94 94),Z1189,Z1189⟩,(R u113 Z2511 113),Z3874⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u105 105),Z5433,(R (R (R Z455 u75 75) u77 77) u105 105),(R (R (R Z455 u75 75) u77 77) u105 105)⟩,⟨Z1327,(R Z7492 u94 94),Z1327,Z1327⟩,(R Z2810 u56 56),(R Z4560 u102 102)⟩,⟨⟨Z929,(R Z5664 u102 102),Z929,Z929⟩,⟨Z1540,(R Z7778 u94 94),Z1540,Z1540⟩,Z3237,(R Z4969 u76 76)⟩,⟨⟨Z1095,(R Z6797 u94 94),Z1095,Z1095⟩,Z1742,Z3601,(R Z5077 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5224,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u72 Z1233 72),(R Z7192 u92 92),(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u49 Z2531 49),(R Z4084 u76 76)⟩,⟨⟨(R u43 Z519 43),(R (R Z5478 u100 100) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z7598 u94 94),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z4664 u124 124)⟩,⟨⟨Z984,(R (R Z5753 u100 100) u102 102),Z984,Z984⟩,⟨Z1587,(R Z7851 u128 128),Z1587,Z1587⟩,Z3324,(R (R Z5003 u76 76) u100 100)⟩,⟨⟨Z1111,(R Z6840 u92 92),Z1111,Z1111⟩,Z1955,Z3680,(R Z5102 u78 78)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5316,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1278,(R Z7402 u94 94),Z1278,Z1278⟩,(R u49 Z2588 49),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R u16 Z685 16),Z5509,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1431,(R (R Z7654 u94 94) u104 104),Z1431,Z1431⟩,(R (R Z2997 u106 106) u126 126),(R (R (R Z4912 u76 76) u78 78) u100 100)⟩,⟨⟨Z1004,(R (R Z5777 u106 106) u126 126),Z1004,Z1004⟩,Z1609,Z3432,(R (R Z5028 u76 76) u100 100)⟩,⟨⟨(R Z1146 u94 94),(R Z6872 u104 104),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R (R (R Z2046 u101 101) u104 104) u111 111),Z3719,(R Z5128 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5140 u78 78) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1151,(R Z6883 u128 128),Z1151,Z1151⟩,(R (R (R Z2075 u8 8) u48 48) u56 56),Z3738⟩,⟨⟨(R u72 Z285 72),(R Z5324 u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1293,(R Z7414 u94 94),Z1293,Z1293⟩,Z2648,(R Z4220 u100 100)⟩,⟨⟨Z750,Z5532,Z750,Z750⟩,⟨Z1436,(R Z7674 u104 104),Z1436,Z1436⟩,Z3063,(R (R (R Z4919 u76 76) u78 78) u126 126)⟩,⟨⟨Z1018,(R (R (R Z5790 u100 100) u102 102) u106 106),Z1018,Z1018⟩,Z1614,Z3489,(R (R Z5036 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5162 u78 78) u100 100) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1175,Z6967,Z1175,Z1175⟩,(R u49 Z2492 49),Z3842⟩,⟨⟨(R u72 Z382 72),Z5419,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1316,(R Z7454 u94 94),Z1316,Z1316⟩,Z2751,(R Z4448 u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5598,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1525,(R (R Z7753 u92 92) u128 128),Z1525,Z1525⟩,(R Z3179 u46 46),(R Z4952 u76 76)⟩,⟨⟨Z1067,(R Z6755 u94 94),Z1067,Z1067⟩,Z1638,Z3555,(R Z5063 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5193,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,(R Z7022 u104 104),Z1197,Z1197⟩,(R u113 Z2517 113),Z3881⟩,⟨⟨Z472,Z5454,Z472,Z472⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z7527 u92 92),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u120 Z2823 120),(R Z4580 u124 124)⟩,⟨⟨Z934,Z5671,Z934,Z934⟩,⟨Z1573,(R Z7787 u94 94),Z1573,Z1573⟩,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4981 u76 76)⟩,⟨⟨Z1100,(R Z6808 u92 92),Z1100,Z1100⟩,(R (R Z1782 u102 102) u106 106),Z3632,(R Z5088 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5267,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u120 Z1242 120),(R Z7239 u94 94),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u113 Z2552 113),(R (R Z4112 u76 76) u124 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z5486 u102 102) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1417,(R (R Z7604 u94 94) u128 128),Z1417,Z1417⟩,Z2958,(R Z4692 u106 106)⟩,⟨⟨Z990,(R Z5760 u100 100),Z990,Z990⟩,Z1594,Z3353,(R Z5011 u76 76)⟩,⟨⟨Z1122,(R (R Z6850 u94 94) u104 104),Z1122,Z1122⟩,(R Z1965 u46 46),Z3690,(R Z5108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5146 u78 78) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z6934,Z1155,Z1155⟩,(R (R Z2177 u44 44) u46 46),Z3765⟩,⟨⟨(R Z321 u8 8),Z5353,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1304,(R Z7422 u128 128),Z1304,Z1304⟩,(R Z2654 u56 56),(R Z4244 u124 124)⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z5544,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨Z1471,(R Z7695 u92 92),Z1471,Z1471⟩,(R Z3073 u44 44),(R Z4926 u76 76)⟩,⟨⟨Z1025,(R (R Z5827 u102 102) u106 106),Z1025,Z1025⟩,Z1618,Z3501,(R (R (R Z5044 u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5169 u78 78) u102 102) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1179,Z6980,Z1179,Z1179⟩,(R u49 Z2499 49),Z3858⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5423 u102 102),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1320,(R Z7459 u94 94),Z1320,Z1320⟩,Z2759,(R Z4508 u126 126)⟩,⟨⟨Z907,(R Z5609 u102 102),Z907,Z907⟩,⟨Z1529,(R Z7764 u92 92),Z1529,Z1529⟩,(R Z3184 u46 46),(R Z4959 u76 76)⟩,⟨⟨Z1077,Z6780,Z1077,Z1077⟩,(R u16 Z1644 16),Z3574,(R (R Z5067 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5213 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1222 u8 8),(R Z7033 u128 128),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u49 Z2523 49),Z3885⟩,⟨⟨Z480,(R Z5465 u102 102),Z480,Z480⟩,⟨Z1360,(R Z7572 u104 104),Z1360,Z1360⟩,(R u120 Z2873 120),(R (R Z4612 u100 100) u124 124)⟩,⟨⟨Z959,(R Z5708 u100 100),Z959,Z959⟩,⟨Z1579,(R (R Z7796 u94 94) u128 128),Z1579,Z1579⟩,Z3277,(R (R Z4993 u76 76) u100 100)⟩,⟨⟨Z1104,Z6813,Z1104,Z1104⟩,Z1850,Z3653,(R (R Z5093 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5271 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u120 (R u72 Z1246 72) 120),(R Z7255 u92 92),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,(R u113 Z2556 113),(R Z4148 u78 78)⟩,⟨⟨(R Z589 u44 44),Z5493,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1421,Z7623,Z1421,Z1421⟩,Z2968,(R (R Z4905 u76 76) u78 78)⟩,⟨⟨Z994,(R (R Z5766 u102 102) u126 126),Z994,Z994⟩,Z1602,Z3373,(R (R Z5015 u76 76) u106 106)⟩,⟨⟨Z1128,(R (R Z6855 u94 94) u128 128),Z1128,Z1128⟩,Z2017,Z3708,(R Z5117 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5150 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1159,Z6942,Z1159,Z1159⟩,(R u45 Z2306 45),Z3799⟩,⟨⟨(R u72 Z330 72),(R Z5374 u102 102),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1308,Z7430,Z1308,Z1308⟩,(R u49 Z2682 49),Z4324⟩,⟨⟨(R u16 Z783 16),Z5550,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R Z7736 u92 92) u94 94),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,(R Z3078 u44 44),(R (R Z4931 u76 76) u106 106)⟩,⟨⟨Z1038,Z6716,Z1038,Z1038⟩,Z1625,Z3521,(R (R Z5055 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5175 u78 78) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,(R Z6996 u92 92),Z1186,Z1186⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨Z406,(R Z5429 u126 126),Z406,Z406⟩,⟨Z1324,Z7479,Z1324,Z1324⟩,(R (R Z2785 u102 102) u126 126),(R Z4548 u126 126)⟩,⟨⟨Z923,(R Z5615 u126 126),Z923,Z923⟩,⟨Z1535,(R (R Z7775 u94 94) u128 128),Z1535,Z1535⟩,Z3234,(R Z4965 u76 76)⟩,⟨⟨Z1091,Z6788,Z1091,Z1091⟩,(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128),Z3591,(R Z5073 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5219 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z7132 u92 92),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u49 Z2527 49),(R Z4080 u76 76)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z5471 u126 126),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1383,(R Z7592 u92 92),Z1383,Z1383⟩,(R u120 (R Z2889 u104 104) 120),(R (R Z4644 u102 102) u126 126)⟩,⟨⟨Z968,(R Z5714 u124 124),Z968,Z968⟩,⟨Z1584,(R Z7832 u128 128),Z1584,Z1584⟩,Z3320,(R (R Z5000 u76 76) u126 126)⟩,⟨⟨Z1108,Z6825,Z1108,Z1108⟩,(R Z1859 u44 44),Z3672,(R (R Z5099 u78 78) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5286 u102 102) u106 106),Z247,Z247⟩,⟨Z1267,(R Z7281 u104 104),Z1267,Z1267⟩,(R u49 Z2576 49),(R (R Z4166 u78 78) u106 106)⟩,⟨⟨Z676,(R (R Z5506 u124 124) u126 126),Z676,Z676⟩,⟨Z1426,(R Z7648 u92 92),Z1426,Z1426⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z4909 u76 76) u78 78)⟩,⟨⟨Z998,(R Z5772 u126 126),Z998,Z998⟩,Z1606,Z3385,(R (R (R Z5023 u76 76) u100 100) u106 106)⟩,⟨⟨Z1140,(R Z6869 u104 104),Z1140,Z1140⟩,Z2022,Z3715,(R (R Z5125 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5156 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R Z6961 u92 92),Z1165,Z1165⟩,(R u45 (R u43 Z2394 43) 45),Z3813⟩,⟨⟨(R u72 Z335 72),(R Z5380 u126 126),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1312,(R (R Z7444 u92 92) u94 94),Z1312,Z1312⟩,(R u113 Z2720 113),(R Z4416 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5585 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1520,(R (R Z7747 u92 92) u128 128),Z1520,Z1520⟩,Z3169,(R Z4937 u76 76)⟩,⟨⟨Z1057,Z6726,Z1057,Z1057⟩,(R u16 Z1633 16),Z3547,(R Z5059 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5181 u78 78) u106 106) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,(R Z7005 u94 94),Z1190,Z1190⟩,(R u113 Z2512 113),Z3875⟩,⟨⟨Z459,(R Z5435 u102 102),Z459,Z459⟩,⟨Z1341,(R Z7503 u94 94),Z1341,Z1341⟩,(R u120 Z2816 120),Z4564⟩,⟨⟨Z930,Z5665,Z930,Z930⟩,⟨Z1541,(R (R Z7781 u94 94) u128 128),Z1541,Z1541⟩,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R Z4973 u76 76) u106 106)⟩,⟨⟨Z1096,(R Z6800 u104 104),Z1096,Z1096⟩,Z1754,Z3602,(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5225,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u120 Z1234 120),(R Z7193 u94 94),(R u120 Z1234 120),(R u120 Z1234 120)⟩,(R u49 Z2532 49),(R (R Z4088 u76 76) u100 100)⟩,⟨⟨(R u43 Z522 43),(R (R Z5479 u100 100) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1408 u92 92) u123 123),(R (R Z7599 u94 94) u104 104),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,Z2893,(R Z4668 u126 126)⟩,⟨⟨Z985,(R Z5754 u100 100),Z985,Z985⟩,Z1588,Z3328,(R (R Z5004 u76 76) u102 102)⟩,⟨⟨Z1112,(R (R Z6842 u92 92) u104 104),Z1112,Z1112⟩,Z1956,Z3682,(R Z5104 u78 78)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5317,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1279,Z7406,Z1279,Z1279⟩,(R u113 Z2602 113),(R Z4188 u78 78)⟩,⟨⟨Z688,Z5511,Z688,Z688⟩,⟨Z1432,(R Z7655 u94 94),Z1432,Z1432⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z4913 u76 76) u78 78) u102 102)⟩,⟨⟨Z1005,(R Z5778 u106 106),Z1005,Z1005⟩,Z1610,Z3433,(R (R (R Z5030 u76 76) u102 102) u106 106)⟩,⟨⟨(R Z1147 u94 94),(R (R Z6873 u104 104) u128 128),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R (R (R Z2047 u99 99) u104 104) u111 111),Z3722,(R (R Z5129 u78 78) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16660 ok16660)
