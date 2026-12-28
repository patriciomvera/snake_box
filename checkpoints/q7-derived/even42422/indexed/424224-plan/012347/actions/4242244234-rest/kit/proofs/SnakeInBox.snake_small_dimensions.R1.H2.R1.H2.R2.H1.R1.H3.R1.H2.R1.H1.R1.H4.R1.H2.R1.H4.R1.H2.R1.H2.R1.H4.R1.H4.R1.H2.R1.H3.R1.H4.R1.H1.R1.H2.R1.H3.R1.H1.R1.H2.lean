import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31393 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203071) (lf 9020690317477924) (lf 3589)) (node (lf 46488229) (lf 14042147085336) (lf 46488229) (lf 46488229)) (node (lf 8177645701663880) (lf 16516073413676) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121579) (lf 15421648453716) (lf 121579) (lf 121579))) (node (node (lf 105133) (lf 212339) (lf 15966836652082) (lf 105133)) (node (lf 7664330277) (lf 32266296344) (lf 7664330277) (lf 7664330277)) (node (lf 32405562061) (lf 7893829671742510) (lf 32405562061) (lf 32405562061)) (node (lf 32408720081) (lf 16247773255728) (lf 32408720081) (lf 32408720081))) (node (node (lf 79507) (lf 32263458856) (lf 79507) (lf 79507)) (node (lf 25952612009) (lf 32253700126) (lf 25952612009) (lf 25952612009)) (node (lf 63069) (lf 34124396596) (lf 63069) (lf 63069)) (node (lf 6777925770117427256) (lf 12250336224264) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 14103629349) (lf 15420862808142) (lf 14103629349) (lf 14103629349)) (node (lf 34410426544) (lf 6133923054114856) (lf 34410426544) (lf 34410426544)) (node (lf 124611) (lf 17479744682042) (lf 124611) (lf 124611)) (node (lf 206083) (lf 6274108103346196) (lf 206083) (lf 206083)))) (node (node (node (lf 9710085) (lf 213327) (lf 8597241167111206) (lf 9710085)) (node (lf 62743215) (lf 32532504) (lf 62743215) (lf 62743215)) (node (lf 11688645606021700) (lf 7260510700989484) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32408721101) (lf 34154282104) (lf 32408721101) (lf 32408721101))) (node (node (lf 12852745) (lf 215421) (lf 17616915691576) (lf 12852745)) (node (lf 15719492133) (lf 34124394520) (lf 15719492133) (lf 15719492133)) (node (lf 6128138514200037396) (lf 15416549228590) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 30729779) (lf 32002333756) (lf 30729779) (lf 30729779))) (node (node (lf 15897) (lf 14594747181102) (lf 15897) (lf 15897)) (node (lf 16793237037) (lf 7471889933956126) (lf 16793237037) (lf 16793237037)) (node (lf 128667) (lf 7473130105772086) (lf 128667) (lf 128667)) (node (lf 17346917997) (lf 14311925775368) (lf 17346917997) (lf 17346917997))) (node (node (lf 5335924988247821320) (lf 34154317438) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 30791799493) (lf 32256321576) (lf 30791799493) (lf 30791799493)) (node (lf 64346853) (lf 7895481355115584) (lf 64346853) (lf 64346853)) (node (lf 218393) (lf 12664263700500) (lf 218393) (lf 218393)))) (node (node (node (lf 10228231) (lf 218459) (lf 12255704933424) (lf 10228231)) (node (lf 17064493) (lf 14593515615256) (lf 17064493) (lf 17064493)) (node (lf 6020121941324106766) (lf 7261197895761964) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 12885122300288046) (lf 28357195790) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 47003283) (lf 26221245464) (lf 16381571008572) (lf 47003283)) (node (lf 24878343847) (lf 6133921711937566) (lf 24878343847) (lf 24878343847)) (node (lf 36375) (lf 14593515615284) (lf 36375) (lf 36375)) (node (lf 6705727369736931380) (lf 17623919951980) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 5263726381306497570) (lf 15419383005238) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 17062723119) (lf 7895064474849310) (lf 17062723119) (lf 17062723119)) (node (lf 48719) (lf 8952248134058038) (lf 48719) (lf 48719)) (node (lf 6885977045520137278) (lf 8595176361568270) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 31317117577) (lf 32253688856) (lf 31317117577) (lf 31317117577)) (node (lf 8106588688450694) (lf 7191378370007080) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61198023) (lf 7895344989902920) (lf 61198023) (lf 61198023)) (node (lf 216361) (lf 7329778860313636) (lf 216361) (lf 216361)))) (node (node (node (lf 19141127) (lf 204137) (lf 13492657617968) (lf 19141127)) (node (lf 91699) (lf 14183076237336) (lf 91699) (lf 91699)) (node (lf 13040393805) (lf 16521173706796) (lf 13040393805) (lf 13040393805)) (node (lf 34288279215) (lf 29973575716) (lf 34288279215) (lf 34288279215))) (node (node (lf 14433815) (lf 13425303909406) (lf 17624163474492) (lf 14433815)) (node (lf 16257413687) (lf 7048852832017438) (lf 16257413687) (lf 16257413687)) (node (lf 111193) (lf 27412961332) (lf 111193) (lf 111193)) (node (lf 66973427) (lf 11288264067080) (lf 66973427) (lf 66973427))) (node (node (lf 24607806119) (lf 32263471168) (lf 24607806119) (lf 24607806119)) (node (lf 17331158589) (lf 8951007962242078) (lf 17331158589) (lf 17331158589)) (node (lf 17622443339984) (lf 7473130642643002) (lf 17622443339984) (lf 17622443339984)) (node (lf 17346904641) (lf 9019862730960910) (lf 17346904641) (lf 17346904641))) (node (node (lf 31455796396) (lf 23099103256) (lf 31455796396) (lf 31455796396)) (node (lf 31325523653) (lf 8952246255009832) (lf 31325523653) (lf 31325523653)) (node (lf 32407669449) (lf 7895895282591820) (lf 32407669449) (lf 32407669449)) (node (lf 210231) (lf 9019453366887460) (lf 210231) (lf 210231))))) (node (node (node (node (lf 4650039322884967428) (lf 202053) (lf 8319476771639332) (lf 4650039322884967428)) (node (lf 89647) (lf 32257891352) (lf 89647) (lf 89647)) (node (lf 54368971) (lf 12530044397612) (lf 54368971) (lf 54368971)) (node (lf 128747) (lf 32267892820) (lf 128747) (lf 128747))) (node (node (lf 20725263) (lf 211321) (lf 16791473519666) (lf 20725263)) (node (lf 8201201173) (lf 32267872280) (lf 8201201173) (lf 8201201173)) (node (lf 16522794081484) (lf 7261198164197422) (lf 16522794081484) (lf 16522794081484)) (node (lf 32408707761) (lf 28368205880) (lf 32408707761) (lf 32408707761))) (node (node (lf 49100435) (lf 13770112929836) (lf 49100435) (lf 49100435)) (node (lf 50426536) (lf 6556821374921758) (lf 50426536) (lf 50426536)) (node (lf 6237280849675981850) (lf 16517686654006) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 128635) (lf 12662653612040) (lf 128635) (lf 128635))) (node (node (lf 7661178377) (lf 17482447125582) (lf 7661178377) (lf 7661178377)) (node (lf 34410426544) (lf 7893141671663656) (lf 34410426544) (lf 34410426544)) (node (lf 30724709) (lf 7895069038252096) (lf 30724709) (lf 30724709)) (node (lf 220075) (lf 8596276678510612) (lf 220075) (lf 220075)))) (node (node (node (lf 39129733) (lf 212309) (lf 8316178505166886) (lf 39129733)) (node (lf 45960847) (lf 14043220831256) (lf 45960847) (lf 45960847)) (node (lf 62233291) (lf 12530062748716) (lf 62233291) (lf 62233291)) (node (lf 32408705709) (lf 15348101308424) (lf 32408705709) (lf 32408705709))) (node (node (lf 21258767) (lf 211867) (lf 9020693001832504) (lf 21258767)) (node (lf 5552520258781471764) (lf 11566092144670) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32941386389) (lf 23386452014) (lf 32941386389) (lf 32941386389)) (node (lf 64349875) (lf 34415116348) (lf 64349875) (lf 64349875))) (node (node (lf 49695) (lf 26218133550) (lf 49695) (lf 49695)) (node (lf 16793233965) (lf 12803061609502) (lf 16793233965) (lf 16793233965)) (node (lf 25475661) (lf 8950873744513078) (lf 25475661) (lf 25475661)) (node (lf 16807942717) (lf 9020686559381512) (lf 16807942717) (lf 16807942717))) (node (node (lf 31317118629) (lf 11566088993816) (lf 31317118629) (lf 31317118629)) (node (lf 7473132551373956) (lf 6767928951204904) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342693) (lf 14594331420736) (lf 64342693) (lf 64342693)) (node (lf 217375) (lf 14313536387092) (lf 217375) (lf 217375)))) (node (node (node (lf 18632199) (lf 215393) (lf 12668021796912) (lf 18632199)) (node (lf 32392961709) (lf 24997032984) (lf 32392961709) (lf 32392961709)) (node (lf 32132931275) (lf 13217256472620) (lf 32132931275) (lf 32132931275)) (node (lf 32409245391) (lf 17611278558734) (lf 32409245391) (lf 32409245391))) (node (node (lf 11422413333) (lf 27700010008) (lf 16245742149692) (lf 11422413333)) (node (lf 33200369319) (lf 6767240414255134) (lf 33200369319) (lf 33200369319)) (node (lf 114393) (lf 14594320924724) (lf 114393) (lf 114393)) (node (lf 64349412) (lf 5780013451320328) (lf 64349412) (lf 64349412))) (node (node (lf 30781297317) (lf 13426116558906) (lf 30781297317) (lf 30781297317)) (node (lf 17062196791) (lf 7262020650440734) (lf 17062196791) (lf 17062196791)) (node (lf 114383) (lf 24460193846) (lf 114383) (lf 114383)) (node (lf 17626477223134) (lf 8596275873204238) (lf 17626477223134) (lf 17626477223134))) (node (node (lf 31321313929) (lf 11842310131736) (lf 31321313929) (lf 31321313929)) (node (lf 9816541705) (lf 7895340694935592) (lf 9816541705) (lf 9816541705)) (node (lf 60657319) (lf 16520375737416) (lf 60657319) (lf 60657319)) (node (lf 201009) (lf 6486041118662692) (lf 201009) (lf 201009)))) (node (node (node (lf 9808654857) (lf 200045) (lf 8598479459878960) (lf 9808654857)) (node (lf 5516420955310679586) (lf 26875039768) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 13040392777) (lf 15416279744556) (lf 13040392777) (lf 13040392777)) (node (lf 8953285932850350) (lf 17620549042212) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 48053911) (lf 14182426123294) (lf 17618526308414) (lf 48053911)) (node (lf 8739121689) (lf 16516069743646) (lf 8739121689) (lf 8739121689)) (node (lf 23374361) (lf 28485658676) (lf 23374361) (lf 23374361)) (node (lf 64868023) (lf 8314800089090056) (lf 64868023) (lf 64868023))) (node (node (lf 24607805063) (lf 14183106911304) (lf 24607805063) (lf 24607805063)) (node (lf 17071665) (lf 14589768017950) (lf 17071665) (lf 17071665)) (node (lf 54887) (lf 14593525065786) (lf 54887) (lf 54887)) (node (lf 34560918209) (lf 15962004813838) (lf 34560918209) (lf 34560918209))) (node (node (lf 88621) (lf 13766999693336) (lf 88621) (lf 88621)) (node (lf 28104297097) (lf 22581145640) (lf 28104297097) (lf 28104297097)) (node (lf 16524007557320) (lf 15420575760460) (lf 16524007557320) (lf 16524007557320)) (node (lf 220471) (lf 8597653215539236) (lf 220471) (lf 220471))))) (node (node (node (node (lf 75399) (lf 213321) (lf 9023988852385828) (lf 75399)) (node (lf 8468585999) (lf 25786607640) (lf 8468585999) (lf 8468585999)) (node (lf 105037) (lf 14591636564012) (lf 105037) (lf 105037)) (node (lf 14657821229) (lf 17483234342996) (lf 14657821229) (lf 14657821229))) (node (node (lf 27829018247) (lf 217465) (lf 9023990731434034) (lf 27829018247)) (node (lf 15717393941) (lf 32271024152) (lf 15717393941) (lf 15717393941)) (node (lf 58963) (lf 13217525956654) (lf 58963) (lf 58963)) (node (lf 34557239985) (lf 29985120316) (lf 34557239985) (lf 34557239985))) (node (node (lf 81439) (lf 15419380383788) (lf 81439) (lf 81439)) (node (lf 11056284949046298) (lf 7893827524258846) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 113307) (lf 7894517940256822) (lf 113307) (lf 113307)) (node (lf 33355379) (lf 13487288907784) (lf 33355379) (lf 33355379))) (node (node (lf 6587435529) (lf 28505339988) (lf 6587435529) (lf 6587435529)) (node (lf 104131) (lf 8948672842192936) (lf 104131) (lf 104131)) (node (lf 28625445) (lf 8950600208781376) (lf 28625445) (lf 28625445)) (node (lf 216337) (lf 12114508406804) (lf 216337) (lf 216337)))) (node (node (node (lf 84613) (lf 221525) (lf 15965226039334) (lf 84613)) (node (lf 16378903743630) (lf 32259992600) (lf 16378903743630) (lf 16378903743630)) (node (lf 31867640517) (lf 7471891813004332) (lf 31867640517) (lf 31867640517)) (node (lf 16524545464492) (lf 14527762571272) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 41521) (lf 219519) (lf 27938290748) (lf 41521)) (node (lf 8470687271) (lf 7189178004557854) (lf 8470687271) (lf 8470687271)) (node (lf 8600134121530516) (lf 13218583964724) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 16808995443) (lf 16246167885892) (lf 16808995443) (lf 16808995443))) (node (node (lf 18979) (lf 30115938356) (lf 18979) (lf 18979)) (node (lf 8740697655) (lf 7261196016713758) (lf 8740697655) (lf 8740697655)) (node (lf 32815693) (lf 7895892329801782) (lf 32815693) (lf 32815693)) (node (lf 6849983639568037948) (lf 8599298724896776) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 24874667657) (lf 12528165338136) (lf 24874667657) (lf 24874667657)) (node (lf 101959) (lf 7190828614189096) (lf 101959) (lf 101959)) (node (lf 31248999) (lf 15418965147712) (lf 31248999) (lf 31248999)) (node (lf 202021) (lf 17612083853332) (lf 202021) (lf 202021)))) (node (node (node (lf 52236935) (lf 197987) (lf 23638603824) (lf 52236935)) (node (lf 25950509737) (lf 14182002491416) (lf 25950509737) (lf 25950509737)) (node (lf 32132404879) (lf 8950597524426796) (lf 32132404879) (lf 32132404879)) (node (lf 32409243311) (lf 16787447004692) (lf 32409243311) (lf 32409243311))) (node (node (lf 9716666117399556) (lf 30115938328) (lf 16248963387452) (lf 9716666117399556)) (node (lf 16929735402646) (lf 7470927861274654) (lf 16929735402646) (lf 16929735402646)) (node (lf 108231) (lf 25802342452) (lf 108231) (lf 108231)) (node (lf 64342228) (lf 7328125834763272) (lf 64342228) (lf 64342228))) (node (node (lf 30645766788) (lf 32263468090) (lf 30645766788) (lf 30645766788)) (node (lf 8470158879) (lf 14040011151390) (lf 8470158879) (lf 8470158879)) (node (lf 33866321) (lf 16518493012026) (lf 33866321) (lf 33866321)) (node (lf 17347443321) (lf 12113703100430) (lf 17347443321) (lf 17347443321))) (node (node (lf 8175441434724488) (lf 13766462820376) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 10890807817) (lf 16520367348776) (lf 10890807817) (lf 10890807817)) (node (lf 16267921993) (lf 8951425916250184) (lf 16267921993) (lf 16267921993)) (node (lf 199987) (lf 8174890991509540) (lf 199987) (lf 199987)))) (node (node (node (lf 22584560772) (lf 197999) (lf 8600953361059888) (lf 22584560772)) (node (lf 32664022707) (lf 14595931543576) (lf 32664022707) (lf 32664022707)) (node (lf 28105874121) (lf 32257407020) (lf 28105874121) (lf 28105874121)) (node (lf 32409246385) (lf 29974100006) (lf 32409246385) (lf 32409246385))) (node (node (lf 7656975893) (lf 26213937182) (lf 17624968783934) (lf 7656975893)) (node (lf 16255314457) (lf 12528165349406) (lf 16255314457) (lf 16255314457)) (node (lf 31765065) (lf 30096277556) (lf 31765065) (lf 31765065)) (node (lf 17345866345) (lf 7329775102217224) (lf 17345866345) (lf 17345866345))) (node (node (lf 15829952975015) (lf 14183643782220) (lf 15829952975015) (lf 15829952975015)) (node (lf 17070641) (lf 15414401744926) (lf 17070641) (lf 17070641)) (node (lf 120549) (lf 15418158792762) (lf 120549) (lf 120549)) (node (lf 34560655552) (lf 17611278546958) (lf 34560655552) (lf 34560655552))) (node (node (lf 14645746213) (lf 15416273426456) (lf 14645746213) (lf 14645746213)) (node (lf 31329723081) (lf 6415536008748076) (lf 31329723081) (lf 31329723081)) (node (lf 16524007542952) (lf 27412983884) (lf 16524007542952) (lf 16524007542952)) (node (lf 212283) (lf 15964957603876) (lf 212283) (lf 212283))))) (node (node (node (node (lf 68101) (lf 212301) (lf 7330466323521574) (lf 68101)) (node (lf 14910508559) (lf 28476205080) (lf 14910508559) (lf 14910508559)) (node (lf 5984586550283113540) (lf 23117981740) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12815647313020972) (lf 30097338464) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 27694538374) (lf 201607) (lf 15967641958456) (lf 27694538374)) (node (lf 7664323093) (lf 62976024) (lf 7664323093) (lf 7664323093)) (node (lf 108179) (lf 8951010109725742) (lf 108179) (lf 108179)) (node (lf 9023792654426288) (lf 31730751548) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 29838095510) (lf 13426113413166) (lf 29838095510) (lf 29838095510)) (node (lf 8740173357) (lf 8949358694788126) (lf 8740173357) (lf 8740173357)) (node (lf 128723) (lf 16519565709366) (lf 128723) (lf 128723)) (node (lf 66975419) (lf 16373517940744) (lf 66975419) (lf 66975419))) (node (node (lf 14103628297) (lf 30115952736) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336398889988) (lf 11979770059816) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62247653) (lf 16520105203776) (lf 62247653) (lf 62247653)) (node (lf 206101) (lf 6486176410133524) (lf 206101) (lf 206101)))) (node (node (node (lf 51726981) (lf 217431) (lf 17614499772454) (lf 51726981)) (node (lf 8737021481) (lf 13219120837656) (lf 8737021481) (lf 8737021481)) (node (lf 8318658068976836) (lf 12804940657708) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17074804303) (lf 16785836391944) (lf 17074804303) (lf 17074804303))) (node (node (lf 13380115) (lf 26217568280) (lf 34393324604) (lf 13380115)) (node (lf 15988452903) (lf 16515264434206) (lf 15988452903) (lf 15988452903)) (node (lf 45639) (lf 24459111476) (lf 45639) (lf 45639)) (node (lf 16808995413) (lf 17623383081064) (lf 16808995413) (lf 16808995413))) (node (node (lf 7125357093) (lf 13425310200886) (lf 7125357093) (lf 7125357093)) (node (lf 8740695599) (lf 13215377424414) (lf 8740695599) (lf 8740695599)) (node (lf 58043085) (lf 8951423500331062) (lf 58043085) (lf 58043085)) (node (lf 17347436095) (lf 8601222870259720) (lf 17347436095) (lf 17347436095))) (node (node (lf 23800924809) (lf 14039999593496) (lf 23800924809) (lf 23800924809)) (node (lf 52792967) (lf 16518488293416) (lf 52792967) (lf 52792967)) (node (lf 31247911) (lf 17487009741888) (lf 31247911) (lf 31247911)) (node (lf 197927) (lf 9023986704902164) (lf 197927) (lf 197927)))) (node (node (node (lf 43855495) (lf 209251) (lf 16241447172144) (lf 43855495)) (node (lf 13217941772456) (lf 25801293848) (lf 13217941772456) (lf 13217941772456)) (node (lf 8389164252630158) (lf 7473266202549292) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288293583) (lf 15348108648484) (lf 34288293583) (lf 34288293583))) (node (node (lf 28493292676) (lf 51179544) (lf 16386939738172) (lf 28493292676)) (node (lf 8739122741) (lf 11840988928030) (lf 8739122741) (lf 8739122741)) (node (lf 126663) (lf 17481623703604) (lf 126663) (lf 126663)) (node (lf 33353331) (lf 7328538151626760) (lf 33353331) (lf 33353331))) (node (node (lf 5299825684777029154) (lf 14044996081728) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5730834862954798110) (lf 7895476791712798) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 9022690991124688) (lf 16519566757946) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17347441217) (lf 12663458918414) (lf 17347441217) (lf 17347441217))) (node (node (lf 61693613) (lf 22580056088) (lf 61693613) (lf 61693613)) (node (lf 5912387943877872708) (lf 8951421621282856) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12674634408824872) (lf 17487011839048) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 212277) (lf 9019315927932964) (lf 212277) (lf 212277)))) (node (node (node (lf 26887656068) (lf 205711) (lf 9023990462998576) (lf 26887656068)) (node (lf 32528492178) (lf 27412961304) (lf 32528492178) (lf 32528492178)) (node (lf 32401366729) (lf 17477865633836) (lf 32401366729) (lf 32401366729)) (node (lf 34557255377) (lf 23647254576) (lf 34557255377) (lf 34557255377))) (node (node (lf 7656974857) (lf 13770111881256) (lf 9023994757965904) (lf 7656974857)) (node (lf 16255308313) (lf 14039999604766) (lf 16255308313) (lf 16255308313)) (node (lf 56994505) (lf 62978100) (lf 56994505) (lf 56994505)) (node (lf 17345860185) (lf 7330462296989704) (lf 17345860185) (lf 17345860185))) (node (node (lf 86569) (lf 27431596108) (lf 86569) (lf 86569)) (node (lf 33849913) (lf 17487000828958) (lf 33849913) (lf 33849913)) (node (lf 124647) (lf 32261077050) (lf 124647) (lf 124647)) (node (lf 199555) (lf 9021511998414862) (lf 199555) (lf 199555))) (node (node (lf 62218925) (lf 17477865592856) (lf 62218925) (lf 62218925)) (node (lf 8177645701663940) (lf 7189592200469548) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628555) (lf 17487013411918) (lf 28628555) (lf 28628555)) (node (lf 199997) (lf 17614231336996) (lf 199997) (lf 199997)))))) (node (node (node (node (node (lf 9733) (lf 209815) (lf 8177090014781476) (lf 9733)) (node (lf 31856089765) (lf 14179586563096) (lf 31856089765) (lf 31856089765)) (node (lf 8177645701662856) (lf 11980305882156) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65920747) (lf 15421649502292) (lf 65920747) (lf 65920747))) (node (node (lf 53565572) (lf 205173) (lf 16241715607602) (lf 53565572)) (node (lf 7664330261) (lf 27680349208) (lf 7664330261) (lf 7664330261)) (node (lf 32405562057) (lf 7894104549651502) (lf 32405562057) (lf 32405562057)) (node (lf 32408720049) (lf 17620552187952) (lf 32408720049) (lf 32408720049))) (node (node (lf 95899) (lf 26216558632) (lf 95899) (lf 95899)) (node (lf 25818393768) (lf 21237884958) (lf 25818393768) (lf 25818393768)) (node (lf 47643) (lf 6768205708162102) (lf 47643) (lf 47643)) (node (lf 6777679273082794040) (lf 7330599735944200) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7663276583) (lf 32266356302) (lf 7663276583) (lf 7663276583)) (node (lf 67207864) (lf 11842312230952) (lf 67207864) (lf 67207864)) (node (lf 16661580728514) (lf 7191381591232576) (lf 16661580728514) (lf 16661580728514)) (node (lf 207763) (lf 6485214337452052) (lf 207763) (lf 207763)))) (node (node (node (lf 18098693) (lf 215375) (lf 12666679619622) (lf 18098693)) (node (lf 23802498703) (lf 34124359704) (lf 23802498703) (lf 23802498703)) (node (lf 54893259) (lf 7471616935095340) (lf 54893259) (lf 54893259)) (node (lf 32408721069) (lf 34154282108) (lf 32408721069) (lf 32408721069))) (node (node (lf 21241353) (lf 217469) (lf 14318368226360) (lf 21241353)) (node (lf 15719492117) (lf 34124396568) (lf 15719492117) (lf 15719492117)) (node (lf 6128983214411523092) (lf 8952247060316206) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6669628066400871474) (lf 32804497468) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 17055257) (lf 15419380908078) (lf 17055257) (lf 17055257)) (node (lf 8740170285) (lf 7894102402167838) (lf 8740170285) (lf 8740170285)) (node (lf 8811378329097370) (lf 7895342573983798) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17346914925) (lf 16785836375048) (lf 17346914925) (lf 17346914925))) (node (node (lf 23800925861) (lf 51181688) (lf 23800925861) (lf 23800925861)) (node (lf 28641168005) (lf 22580062248) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 16520373640256) (lf 62245573) (lf 62245573)) (node (lf 220441) (lf 8597651068055572) (lf 220441) (lf 220441)))) (node (node (node (lf 18616839) (lf 207763) (lf 8315767530480688) (lf 18616839)) (node (lf 17064489) (lf 15418152481816) (lf 17064489) (lf 17064489)) (node (lf 6020685853485732878) (lf 7472304129867820) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12886153764576302) (lf 29967808526) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 7400970914441363) (lf 26222821400) (lf 16793889441852) (lf 7400970914441363)) (node (lf 24878343831) (lf 11840970053662) (lf 24878343831) (lf 24878343831)) (node (lf 60951) (lf 15418152481844) (lf 60951) (lf 60951)) (node (lf 6705586425683814452) (lf 17624968783955) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 5263725831013024772) (lf 32263466038) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062723103) (lf 16519559417886) (lf 17062723103) (lf 17062723103)) (node (lf 65119) (lf 32260026422) (lf 65119) (lf 65119)) (node (lf 34560931575) (lf 6485213532145678) (lf 34560931575) (lf 34560931575))) (node (node (lf 24876765833) (lf 21237873688) (lf 24876765833) (lf 24876765833)) (node (lf 102985) (lf 16519562039336) (lf 102985) (lf 102985)) (node (lf 61197991) (lf 16520107300936) (lf 61197991) (lf 61197991)) (node (lf 212269) (lf 8174203796737060) (lf 212269) (lf 212269)))) (node (node (node (lf 10760713) (lf 207209) (lf 15966568217648) (lf 10760713)) (node (lf 7933291059) (lf 14595394670616) (lf 7933291059) (lf 7933291059)) (node (lf 21274189) (lf 14591646017580) (lf 21274189) (lf 21274189)) (node (lf 8953355324476622) (lf 15972892200996) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 41758355) (lf 13426109218846) (lf 17624968783932) (lf 41758355)) (node (lf 16255315497) (lf 7189590321421342) (lf 16255315497) (lf 16255315497)) (node (lf 25473621) (lf 27680349236) (lf 25473621) (lf 25473621)) (node (lf 64874167) (lf 6907425195051016) (lf 64874167) (lf 64874167))) (node (node (lf 23532490375) (lf 26222850112) (lf 23532490375) (lf 23532490375)) (node (lf 8740696625) (lf 7895889108576286) (lf 8740696625) (lf 8740696625)) (node (lf 52837) (lf 7895343110854714) (lf 52837) (lf 52837)) (node (lf 17345856065) (lf 19075201038) (lf 17345856065) (lf 17345856065))) (node (node (lf 61430956) (lf 12530044393496) (lf 61430956) (lf 61430956)) (node (lf 28104298121) (lf 32256356392) (lf 28104298121) (lf 28104298121)) (node (lf 32407669417) (lf 14595940984908) (lf 32407669417) (lf 32407669417)) (node (lf 213303) (lf 12666411184164) (lf 213303) (lf 213303))))) (node (node (node (node (lf 69253) (lf 206149) (lf 9023164218658852) (lf 69253)) (node (lf 8468586023) (lf 23385365528) (lf 8468586023) (lf 8468586023)) (node (lf 61709003) (lf 13217241786412) (lf 61709003) (lf 61709003)) (node (lf 120523) (lf 17487014984788) (lf 120523) (lf 120523))) (node (node (lf 20733455) (lf 213369) (lf 8598479728314418) (lf 20733455)) (node (lf 15719492147) (lf 28485658648) (lf 15719492147) (lf 15719492147)) (node (lf 16522794081480) (lf 7894516866514990) (lf 16522794081480) (lf 16522794081480)) (node (lf 34557252305) (lf 55344188) (lf 34557252305) (lf 34557252305))) (node (node (lf 79509) (lf 14044990838828) (lf 79509) (lf 79509)) (node (lf 95803) (lf 6767927609027614) (lf 95803) (lf 95803)) (node (lf 113363) (lf 12806281786422) (lf 113363) (lf 113363)) (node (lf 33356411) (lf 7331012052807688) (lf 33356411) (lf 33356411))) (node (node (lf 14107824679) (lf 15421668114516) (lf 14107824679) (lf 14107824679)) (node (lf 35395) (lf 16515803928616) (lf 35395) (lf 35395)) (node (lf 27576901) (lf 16519568330816) (lf 27576901) (lf 27576901)) (node (lf 222127) (lf 9018489146722324) (lf 222127) (lf 222127)))) (node (node (node (lf 43324037) (lf 214357) (lf 22296426534) (lf 43324037)) (node (lf 62742183) (lf 14180660309016) (lf 62742183) (lf 62742183)) (node (lf 54893253) (lf 8949360573836332) (lf 54893253) (lf 54893253)) (node (lf 16524545476812) (lf 18275399688) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 25097) (lf 213375) (lf 9023441780922424) (lf 25097)) (node (lf 5552520258781464596) (lf 6555859302240286) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 32939281045) (lf 17478134067246) (lf 32939281045) (lf 32939281045)) (node (lf 64874163) (lf 34393341500) (lf 64874163) (lf 64874163))) (node (node (lf 33305) (lf 17480965225518) (lf 33305) (lf 33305)) (node (lf 11122667829094444) (lf 8949633572697118) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 32817757) (lf 14180671331382) (lf 32817757) (lf 32817757)) (node (lf 6849983639570143324) (lf 8177086256685064) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 24876765863) (lf 11840967949336) (lf 24876765863) (lf 24876765863)) (node (lf 8036082504795268) (lf 12529524829224) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 60132005) (lf 8951424842508352) (lf 60132005) (lf 60132005)) (node (lf 218399) (lf 15962810120212) (lf 218399) (lf 218399)))) (node (node (node (lf 37556871) (lf 218465) (lf 12668022321200) (lf 37556871)) (node (lf 25950510761) (lf 17479744648216) (lf 25950510761) (lf 25950510761)) (node (lf 32132931215) (lf 13217257521196) (lf 32132931215) (lf 32132931215)) (node (lf 32409245359) (lf 17620543275022) (lf 32409245359) (lf 32409245359))) (node (node (lf 11422411269) (lf 28505319448) (lf 16383181627452) (lf 11422411269)) (node (lf 24608853655) (lf 7048715393062942) (lf 24608853655) (lf 24608853655)) (node (lf 111303) (lf 15418957791284) (lf 111303) (lf 111303)) (node (lf 64349396) (lf 5850382196022280) (lf 64349396) (lf 64349396))) (node (node (lf 23129574020) (lf 14182433463354) (lf 23129574020) (lf 23129574020)) (node (lf 8471207455) (lf 7473126884546590) (lf 8471207455) (lf 8471207455)) (node (lf 130783) (lf 17479207809078) (lf 130783) (lf 130783)) (node (lf 17626476174558) (lf 9018488341415950) (lf 17626476174558) (lf 17626476174558))) (node (node (lf 6486041818646664) (lf 22562230296) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 14114132551) (lf 16520098912296) (lf 14114132551) (lf 14114132551)) (node (lf 8671741968485542) (lf 8951013599386696) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 203057) (lf 12116655366180) (lf 203057) (lf 203057)))) (node (node (node (lf 4758337233296296964) (lf 203117) (lf 8177091625394224) (lf 4758337233296296964)) (node (lf 5516420680164066322) (lf 26876088344) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 21273161) (lf 15416280793132) (lf 21273161) (lf 21273161)) (node (lf 32409246441) (lf 17622159654948) (lf 32409246441) (lf 32409246441))) (node (node (lf 48049799) (lf 14594742986782) (lf 15970863194174) (lf 48049799)) (node (lf 16257413685) (lf 11978426833950) (lf 16257413685) (lf 16257413685)) (node (lf 25473609) (lf 28486707252) (lf 25473609) (lf 25473609)) (node (lf 17487962426550) (lf 9018487536109576) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 31052357287) (lf 15420057501768) (lf 31052357287) (lf 31052357287)) (node (lf 17331158577) (lf 8951420279105566) (lf 17331158577) (lf 17331158577)) (node (lf 58987) (lf 14593526114362) (lf 58987) (lf 58987)) (node (lf 34557248193) (lf 16236883769358) (lf 34557248193) (lf 34557248193))) (node (node (lf 8200149541) (lf 14041878648856) (lf 8200149541) (lf 8200149541)) (node (lf 31329718981) (lf 17477328760872) (lf 31329718981) (lf 31329718981)) (node (lf 16524007557288) (lf 8952251086848076) (lf 16524007557288) (lf 16524007557288)) (node (lf 201017) (lf 22027991076) (lf 201017) (lf 201017))))) (node (node (node (node (lf 99975) (lf 214345) (lf 12116923801638) (lf 99975)) (node (lf 14914708015) (lf 26862446616) (lf 14914708015) (lf 14914708015)) (node (lf 14649955909) (lf 15416273430572) (lf 14649955909) (lf 14649955909)) (node (lf 16805841485) (lf 32271036512) (lf 16805841485) (lf 16805841485))) (node (node (lf 27829026447) (lf 219513) (lf 24712345656) (lf 27829026447)) (node (lf 8202250789) (lf 30096277528) (lf 8202250789) (lf 8202250789)) (node (lf 109267) (lf 7895341500241966) (lf 109267) (lf 109267)) (node (lf 9023792654438608) (lf 31193878588) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 16530967) (lf 32263460908) (lf 16530967) (lf 16530967)) (node (lf 49112731) (lf 16517143489566) (lf 49112731) (lf 49112731)) (node (lf 114379) (lf 16518491963446) (lf 114379) (lf 114379)) (node (lf 33355323) (lf 14311925774344) (lf 33355323) (lf 33355323))) (node (node (lf 14105727525) (lf 17483252431956) (lf 14105727525) (lf 14105727525)) (node (lf 100933) (lf 7189591663598632) (lf 100933) (lf 100933)) (node (lf 30722629) (lf 7262025213843520) (lf 30722629) (lf 30722629)) (node (lf 220433) (lf 8315626333429780) (lf 220433) (lf 220433)))) (node (node (node (lf 100997) (lf 210263) (lf 16240104994854) (lf 100997)) (node (lf 90673) (lf 24459111448) (lf 90673) (lf 90673)) (node (lf 58038981) (lf 7894104281216044) (lf 58038981) (lf 58038981)) (node (lf 16317982808236) (lf 15352396292104) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 18702447680520) (lf 221567) (lf 31165807676) (lf 18702447680520)) (node (lf 7664848407) (lf 7259546749259806) (lf 7664848407) (lf 7664848407)) (node (lf 8599858840176788) (lf 14592978742324) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16807945813) (lf 17620557430852) (lf 16807945813) (lf 16807945813))) (node (node (lf 20003) (lf 63014452) (lf 20003) (lf 20003)) (node (lf 8740697647) (lf 7472302250819614) (lf 8740697647) (lf 8740697647)) (node (lf 59095765) (lf 16521176328246) (lf 59095765) (lf 59095765)) (node (lf 6849877879488034876) (lf 9021511193108488) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 31321313959) (lf 12803044293656) (lf 31321313959) (lf 31321313959)) (node (lf 20746823) (lf 7261197358891048) (lf 20746823) (lf 20746823)) (node (lf 27577927) (lf 8952249476235328) (lf 27577927) (lf 27577927)) (node (lf 204069) (lf 13488899521556) (lf 204069) (lf 204069)))) (node (node (node (lf 39657095) (lf 200035) (lf 13492657616944) (lf 39657095)) (node (lf 32392960681) (lf 14594320924696) (lf 32392960681) (lf 32392960681)) (node (lf 8389164252632262) (lf 16520099960876) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288819919) (lf 17620544847892) (lf 34288819919) (lf 34288819919))) (node (node (lf 9716666118187524) (lf 63014424) (lf 16386402865212) (lf 9716666118187524)) (node (lf 16929735396502) (lf 7893140329486366) (lf 16929735396502) (lf 16929735396502)) (node (lf 126675) (lf 32264720436) (lf 126675) (lf 126675)) (node (lf 126583) (lf 8172550771186696) (lf 126583) (lf 126583))) (node (node (lf 30646815364) (lf 26221277242) (lf 30646815364) (lf 30646815364)) (node (lf 17062194735) (lf 14040012199966) (lf 17062194735) (lf 17062194735)) (node (lf 6345578553394901072) (lf 13219135520826) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17347443297) (lf 8597100506931214) (lf 17347443297) (lf 17347443297))) (node (node (lf 8175442375036040) (lf 14041341775896) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 14116229701) (lf 14178792283176) (lf 14116229701) (lf 14116229701)) (node (lf 16267907625) (lf 16522791665736) (lf 16267907625) (lf 16267907625)) (node (lf 202035) (lf 8315628480913444) (lf 202035) (lf 202035)))) (node (node (node (lf 26879528068) (lf 201071) (lf 8390122004863024) (lf 26879528068)) (node (lf 32662972051) (lf 15420568410136) (lf 32662972051) (lf 32662972051)) (node (lf 30253883085) (lf 17487004498988) (lf 30253883085) (lf 30253883085)) (node (lf 34557255401) (lf 15972892725286) (lf 34557255401) (lf 34557255401))) (node (node (lf 14955031) (lf 26213939230) (lf 9021519246172228) (lf 14955031)) (node (lf 8739115545) (lf 12803044304926) (lf 8739115545) (lf 8739115545)) (node (lf 23368217) (lf 30097326132) (lf 23368217) (lf 23368217)) (node (lf 17345866329) (lf 8174200038640648) (lf 17345866329) (lf 17345866329))) (node (node (lf 15828877659782) (lf 14595960645708) (lf 15828877659782) (lf 15828877659782)) (node (lf 33849917) (lf 8952244912832542) (lf 33849917) (lf 33849917)) (node (lf 124645) (lf 15418159841338) (lf 124645) (lf 124645)) (node (lf 17695059853504) (lf 16786641681422) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 20630354288685) (lf 32257366040) (lf 20630354288685) (lf 20630354288685)) (node (lf 29180138121) (lf 6556273498151980) (lf 29180138121) (lf 29180138121)) (node (lf 16524007018664) (lf 17482160601164) (lf 16524007018664) (lf 16524007018664)) (node (lf 215355) (lf 16239836559396) (lf 215355) (lf 215355))))) (node (node (node (node (lf 5509637) (lf 216397) (lf 8174891259944998) (lf 5509637)) (node (lf 14914706959) (lf 30089963544) (lf 14914706959) (lf 14914706959)) (node (lf 11687544482993220) (lf 6556823253969964) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12814616116631596) (lf 17484844953696) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 27694546063) (lf 211325) (lf 16242520913976) (lf 27694546063)) (node (lf 15718443557) (lf 62978072) (lf 15718443557) (lf 15718443557)) (node (lf 109141) (lf 7895891256059950) (lf 109141) (lf 109141)) (node (lf 9023792653377712) (lf 31703744060) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 29838095502) (lf 13770113454126) (lf 29838095502) (lf 29838095502)) (node (lf 16794286651) (lf 6768202486936606) (lf 16794286651) (lf 16794286651)) (node (lf 108187) (lf 13768354467894) (lf 108187) (lf 108187)) (node (lf 65922747) (lf 16785836374024) (lf 65922747) (lf 65922747))) (node (node (lf 7663276553) (lf 17484863044704) (lf 7663276553) (lf 7663276553)) (node (lf 5840189336935760900) (lf 13216704915496) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 14044574554176) (lf 64344805) (lf 64344805)) (node (lf 211225) (lf 12251946837012) (lf 211225) (lf 211225)))) (node (node (node (lf 69127) (lf 218455) (lf 16240104995878) (lf 69127)) (node (lf 12869161) (lf 13768878748696) (lf 12869161) (lf 12869161)) (node (lf 106063) (lf 8949635451745324) (lf 106063) (lf 106063)) (node (lf 17074789935) (lf 17622152314888) (lf 17074789935) (lf 17074789935))) (node (node (lf 39660179) (lf 26218093592) (lf 14319978842172) (lf 39660179)) (node (lf 5586648824694721558) (lf 11566109970462) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 61017) (lf 24460160052) (lf 61017) (lf 61017)) (node (lf 16808995381) (lf 16799283079276) (lf 16808995381) (lf 16808995381))) (node (node (lf 6050564613) (lf 14044993460278) (lf 6050564613) (lf 6050564613)) (node (lf 8740695583) (lf 13215378472990) (lf 8740695583) (lf 8740695583)) (node (lf 113365) (lf 16522786947126) (lf 113365) (lf 113365)) (node (lf 6886012574028586078) (lf 9023435338471432) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 31319216805) (lf 14177439071256) (lf 31319216805) (lf 31319216805)) (node (lf 60661447) (lf 13216719601704) (lf 60661447) (lf 60661447)) (node (lf 27037223) (lf 25802371136) (lf 27037223) (lf 27037223)) (node (lf 200999) (lf 6203878945082404) (lf 200999) (lf 200999)))) (node (node (node (lf 52252295) (lf 199017) (lf 16378886649904) (lf 52252295)) (node (lf 16516476655784) (lf 25802342424) (lf 16516476655784) (lf 16516476655784)) (node (lf 8389164117101710) (lf 14179329154092) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288293551) (lf 22033496100) (lf 34288293551) (lf 34288293551))) (node (node (lf 77335) (lf 51181592) (lf 16799258171452) (lf 77335)) (node (lf 7664855577) (lf 8948671500015646) (lf 7664855577) (lf 7664855577)) (node (lf 102039) (lf 14595931543604) (lf 102039) (lf 102039)) (node (lf 31254071) (lf 5851894024521736) (lf 31254071) (lf 31254071))) (node (node (lf 5299825134215644166) (lf 14182435036224) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 98881) (lf 16520364727326) (lf 98881) (lf 98881)) (node (lf 15491736383696) (lf 13768891338810) (lf 15491736383696) (lf 15491736383696)) (node (lf 17347428929) (lf 7331012858114062) (lf 17347428929) (lf 17347428929))) (node (node (lf 61699757) (lf 22581104664) (lf 61699757) (lf 61699757)) (node (lf 5911824443228325896) (lf 16522783277096) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12674634408300584) (lf 26876112968) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 214325) (lf 6486178557617188) (lf 214325) (lf 214325)))) (node (node (node (lf 19668491) (lf 209263) (lf 12668290232370) (lf 19668491)) (node (lf 32529540754) (lf 17482160576536) (lf 32529540754) (lf 32529540754)) (node (lf 32405562063) (lf 15416541866030) (lf 32405562063) (lf 32405562063)) (node (lf 34557255345) (lf 29976721456) (lf 34557255345) (lf 34557255345))) (node (node (lf 5047131659050690568) (lf 14044989790248) (lf 9023997979191400) (lf 5047131659050690568)) (node (lf 5622748059043647512) (lf 14177439082526) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 59093705) (lf 34154282036) (lf 59093705) (lf 59093705)) (node (lf 17345860153) (lf 8174887233413128) (lf 17345860153) (lf 17345860153))) (node (node (lf 6587436581) (lf 27431598156) (lf 6587436581) (lf 6587436581)) (node (lf 33849905) (lf 21238968350) (lf 33849905) (lf 33849905)) (node (lf 118467) (lf 17487008169018) (lf 118467) (lf 118467)) (node (lf 201607) (lf 8600948797657102) (lf 201607) (lf 201607))) (node (node (lf 88741) (lf 23367539736) (lf 88741) (lf 88741)) (node (lf 7614145052117128) (lf 7259960945171500) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62773995) (lf 27681419342) (lf 62773995) (lf 62773995)) (node (lf 203069) (lf 15964957604900) (lf 203069) (lf 203069)))))) (node (node (node (node (node (lf 34309) (lf 222127) (lf 8317827504185380) (lf 34309)) (node (lf 62218925) (lf 14591904996376) (lf 62218925) (lf 62218925)) (node (lf 104011) (lf 11980306930732) (lf 104011) (lf 104011)) (node (lf 62772939) (lf 8952252160589908) (lf 62772939) (lf 62772939))) (node (node (lf 73231) (lf 207221) (lf 16791473518642) (lf 73231)) (node (lf 15718443571) (lf 27681397784) (lf 15718443571) (lf 15718443571)) (node (lf 15421268400328) (lf 7050091930091566) (lf 15421268400328) (lf 15421268400328)) (node (lf 34557254353) (lf 17622162800688) (lf 34557254353) (lf 34557254353))) (node (node (lf 41760403) (lf 26216560680) (lf 41760403) (lf 41760403)) (node (lf 50426550) (lf 21238933534) (lf 50426550) (lf 50426550)) (node (lf 42571) (lf 7471893155181622) (lf 42571) (lf 42571)) (node (lf 6777925770114281528) (lf 8597237140579336) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 6587436553) (lf 27700031566) (lf 6587436553) (lf 6587436553)) (node (lf 67207856) (lf 6415398032922664) (lf 67207856) (lf 67207856)) (node (lf 117349) (lf 7261750335934528) (lf 117349) (lf 117349)) (node (lf 209815) (lf 11289874155540) (lf 209815) (lf 209815)))) (node (node (node (lf 18106885) (lf 216399) (lf 12666680143910) (lf 18106885)) (node (lf 32124526247) (lf 12806265531416) (lf 32124526247) (lf 32124526247)) (node (lf 31863445189) (lf 7893829403307052) (lf 31863445189) (lf 31863445189)) (node (lf 32408718029) (lf 34124396664) (lf 32408718029) (lf 32408718029))) (node (node (lf 25103) (lf 219517) (lf 15967641959480) (lf 25103)) (node (lf 15717386773) (lf 6063278089326622) (lf 15717386773) (lf 15717386773)) (node (lf 6128982939130169364) (lf 32257929262) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 64875251) (lf 32807643196) (lf 64875251) (lf 64875251))) (node (node (lf 25443865) (lf 32263461934) (lf 25443865) (lf 25443865)) (node (lf 16794286645) (lf 16517680362526) (lf 16794286645) (lf 16794286645)) (node (lf 113245) (lf 14043232376886) (lf 113245) (lf 113245)) (node (lf 17346914877) (lf 7331836686534664) (lf 17346914877) (lf 17346914877))) (node (node (lf 24874667685) (lf 34142485624) (lf 24874667685) (lf 24874667685)) (node (lf 30791801541) (lf 22581110824) (lf 30791801541) (lf 30791801541)) (node (lf 62245541) (lf 7895893671979072) (lf 62245541) (lf 62245541)) (node (lf 213279) (lf 19880507412) (lf 213279) (lf 213279)))) (node (node (node (lf 10231303) (lf 211297) (lf 8597242509288496) (lf 10231303)) (node (lf 10700453750265896) (lf 32261043224) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 6020685853485730830) (lf 7894516598079532) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12886153763527726) (lf 16246153730062) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 76309) (lf 26894700568) (lf 17618526308412) (lf 76309)) (node (lf 33200369331) (lf 6415396690745374) (lf 33200369331) (lf 33200369331)) (node (lf 6165082517612825622) (lf 24995984436) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6705727163172169780) (lf 17624990548084) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 5263726380768838660) (lf 26220230710) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8471211567) (lf 13765134290974) (lf 8471211567) (lf 8471211567)) (node (lf 48671) (lf 32260028470) (lf 48671) (lf 48671)) (node (lf 9024756340350174) (lf 11289068849166) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 31321318057) (lf 21238922264) (lf 31321318057) (lf 31321318057)) (node (lf 10890808901) (lf 13766475419688) (lf 10890808901) (lf 10890808901)) (node (lf 62770855) (lf 14045648296008) (lf 62770855) (lf 62770855)) (node (lf 216365) (lf 8314941286140964) (lf 216365) (lf 216365)))) (node (node (node (lf 19149321) (lf 209257) (lf 16241447173168) (lf 19149321)) (node (lf 15449483827) (lf 15420031537176) (lf 15449483827) (lf 15449483827)) (node (lf 21274185) (lf 8951422158153772) (lf 21274185) (lf 21274185)) (node (lf 8953355324476590) (lf 16246159497252) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 48049811) (lf 13770109259806) (lf 15969252575294) (lf 48049811)) (node (lf 16255315481) (lf 7471065300229150) (lf 16255315481) (lf 16255315481)) (node (lf 23374409) (lf 15421642156084) (lf 23374409) (lf 23374409)) (node (lf 66973415) (lf 7329637663262728) (lf 66973415) (lf 66973415))) (node (node (lf 31050257063) (lf 26222852160) (lf 31050257063) (lf 31050257063)) (node (lf 17071673) (lf 16521170036766) (lf 17071673) (lf 17071673)) (node (lf 54885) (lf 14043770296378) (lf 54885) (lf 54885)) (node (lf 34560926433) (lf 13488094214158) (lf 34560926433) (lf 34560926433))) (node (node (lf 61437100) (lf 12804923349016) (lf 61437100) (lf 61437100)) (node (lf 31325523593) (lf 32256358440) (lf 31325523593) (lf 31325523593)) (node (lf 31332864681) (lf 8951426453121100) (lf 31332864681) (lf 31332864681)) (node (lf 214327) (lf 12666411708452) (lf 214327) (lf 214327))))) (node (node (node (node (lf 75397) (lf 209221) (lf 8601226628356132) (lf 75397)) (node (lf 6589009423) (lf 24441808920) (lf 6589009423) (lf 6589009423)) (node (lf 61710027) (lf 13766999697452) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 28486725716) (lf 121453) (lf 121453))) (node (node (lf 10615537167) (lf 214393) (lf 8177091893829682) (lf 10615537167)) (node (lf 7126927893) (lf 28486707224) (lf 7126927893) (lf 7126927893)) (node (lf 16522794080456) (lf 16518489866286) (lf 16522794080456) (lf 16522794080456)) (node (lf 34557252273) (lf 28371355708) (lf 34557252273) (lf 34557252273))) (node (node (lf 113301) (lf 14182429793324) (lf 113301) (lf 113301)) (node (lf 8471737907) (lf 7049402587835422) (lf 8471737907) (lf 8471737907)) (node (lf 113355) (lf 12806282834998) (lf 113355) (lf 113355)) (node (lf 32831091) (lf 8597649457442824) (lf 32831091) (lf 32831091))) (node (node (lf 14103629321) (lf 32267929172) (lf 14103629321) (lf 14103629321)) (node (lf 101059) (lf 11842330056744) (lf 101059) (lf 101059)) (node (lf 27576869) (lf 13769696645184) (lf 27576869) (lf 27576869)) (node (lf 206089) (lf 11427313110036) (lf 206089) (lf 206089)))) (node (node (node (lf 51712645) (lf 217429) (lf 13491315439654) (lf 51712645)) (node (lf 62742159) (lf 14592978742296) (lf 62742159) (lf 62742159)) (node (lf 58041037) (lf 7049679344792620) (lf 58041037) (lf 58041037)) (node (lf 16524545476780) (lf 28355622920) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 41481) (lf 215423) (lf 9023991536740408) (lf 41481)) (node (lf 93751) (lf 6766965536346142) (lf 93751) (lf 93751)) (node (lf 8600134121530564) (lf 17478134069294) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65922739) (lf 34418262076) (lf 65922739) (lf 65922739))) (node (node (lf 49689) (lf 27700010036) (lf 49689) (lf 49689)) (node (lf 11126791401141292) (lf 7050089782607902) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 24422989) (lf 14180672379958) (lf 24422989) (lf 24422989)) (node (lf 6849983639570143292) (lf 8317823746088968) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 23800925833) (lf 11978407427096) (lf 23800925833) (lf 23800925833)) (node (lf 8036632260609156) (lf 12804402738216) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8601235784829092) (lf 16522789568576) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 198949) (lf 16237689075732) (lf 198949) (lf 198949)))) (node (node (node (lf 39654023) (lf 220075) (lf 7331017421516848) (lf 39654023)) (node (lf 32392961705) (lf 13769684058136) (lf 32392961705) (lf 32392961705)) (node (lf 32132404935) (lf 8950047768608812) (lf 32132404935) (lf 32132404935)) (node (lf 34288819943) (lf 28358768660) (lf 34288819943) (lf 34288819943))) (node (node (lf 9714463336047620) (lf 30089954840) (lf 16795500060732) (lf 9714463336047620)) (node (lf 12668992310422) (lf 7189452882466846) (lf 12668992310422) (lf 12668992310422)) (node (lf 126681) (lf 32262619188) (lf 126681) (lf 126681)) (node (lf 32946899156) (lf 6483700898339848) (lf 32946899156) (lf 32946899156))) (node (node (lf 30646816933) (lf 14594750326842) (lf 30646816933) (lf 30646816933)) (node (lf 17062196783) (lf 7895339352758302) (lf 17062196783) (lf 17062196783)) (node (lf 114335) (lf 17479207811126) (lf 114335) (lf 114335)) (node (lf 17557085609182) (lf 11426507803662) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 8175442375036068) (lf 12529507520536) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 14112034313) (lf 14041354377256) (lf 14112034313) (lf 14112034313)) (node (lf 119401) (lf 14595404113992) (lf 119401) (lf 119401)) (node (lf 208177) (lf 12116655890468) (lf 208177) (lf 208177)))) (node (node (node (lf 27022135943) (lf 207213) (lf 8317829114798128) (lf 27022135943)) (node (lf 5516420955041973266) (lf 17481623703576) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 25469517) (lf 8952246791880748) (lf 25469517) (lf 25469517)) (node (lf 34557255405) (lf 15348109172774) (lf 34557255405) (lf 34557255405))) (node (node (lf 12528190825606) (lf 15419376713758) (lf 16798721298494) (lf 12528190825606)) (node (lf 7664325145) (lf 11978427882526) (lf 7664325145) (lf 7664325145)) (node (lf 31769177) (lf 17483234322484) (lf 31769177) (lf 31769177)) (node (lf 17345867369) (lf 6203875186985992) (lf 17345867369) (lf 17345867369))) (node (node (lf 31052353159) (lf 32264783432) (lf 31052353159) (lf 31052353159)) (node (lf 8740172337) (lf 16522780655646) (lf 8740172337) (lf 8740172337)) (node (lf 6381115388755739682) (lf 8951424037201978) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560663776) (lf 16374323247118) (lf 34560663776) (lf 34560663776))) (node (node (lf 14642600485) (lf 14179318126616) (lf 14642600485) (lf 14642600485)) (node (lf 29178038921) (lf 17477328762920) (lf 29178038921) (lf 29178038921)) (node (lf 8460291869348008) (lf 32265793612) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 205113) (lf 13491047004196) (lf 205113) (lf 205113))))) (node (node (node (node (lf 99987) (lf 216393) (lf 12116924325926) (lf 99987)) (node (lf 14911036943) (lf 27400366104) (lf 14911036943) (lf 14911036943)) (node (lf 14651005509) (lf 32257370156) (lf 14651005509) (lf 14651005509)) (node (lf 16805829165) (lf 32271038560) (lf 16805829165) (lf 16805829165))) (node (node (lf 23395376774) (lf 221561) (lf 13493731358776) (lf 23395376774)) (node (lf 8202250773) (lf 30097326104) (lf 8202250773) (lf 8202250773)) (node (lf 108227) (lf 16520100485166) (lf 108227) (lf 108227)) (node (lf 9023792654438576) (lf 31197024316) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 16530959) (lf 26217607212) (lf 16530959) (lf 16530959)) (node (lf 65894067) (lf 12528182651934) (lf 65894067) (lf 65894067)) (node (lf 128735) (lf 13218598649910) (lf 128735) (lf 128735)) (node (lf 66975475) (lf 15961199507464) (lf 66975475) (lf 66975475))) (node (node (lf 7661177353) (lf 32271074912) (lf 7661177353) (lf 7661177353)) (node (lf 11428729413) (lf 7893279110618152) (lf 11428729413) (lf 11428729413)) (node (lf 30722597) (lf 7473131447949376) (lf 30722597) (lf 30722597)) (node (lf 199957) (lf 8597101312237588) (lf 199957) (lf 199957)))) (node (node (node (lf 43330181) (lf 213335) (lf 16377544472614) (lf 43330181)) (node (lf 8737021485) (lf 24460160024) (lf 8737021485) (lf 8737021485)) (node (lf 62233285) (lf 16517684032556) (lf 62233285) (lf 62233285)) (node (lf 16524543891628) (lf 15972884860936) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 75283) (lf 26213891096) (lf 31703727164) (lf 75283)) (node (lf 8470160935) (lf 7470652983365662) (lf 8470160935) (lf 8470160935)) (node (lf 8600133718083732) (lf 15417615608884) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16807945781) (lf 17622168043588) (lf 16807945781) (lf 16807945781))) (node (node (lf 26147) (lf 51179572) (lf 26147) (lf 26147)) (node (lf 8740697631) (lf 7894514719031326) (lf 8740697631) (lf 8740697631)) (node (lf 59095757) (lf 14592988194870) (lf 59095757) (lf 59095757)) (node (lf 6849983638762731580) (lf 8319473013542920) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 31317118601) (lf 13215362726936) (lf 31317118601) (lf 31317118601)) (node (lf 54366919) (lf 7472303592996904) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 32262647872) (lf 27577895) (lf 27577895)) (node (lf 207141) (lf 16787446987796) (lf 207141) (lf 207141)))) (node (node (node (lf 43851399) (lf 202083) (lf 14317294483504) (lf 43851399)) (node (lf 32397157037) (lf 15418957791256) (lf 32397157037) (lf 32397157037)) (node (lf 7825252091006094) (lf 14041890199596) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288819887) (lf 15346766466084) (lf 34288819887) (lf 34288819887))) (node (node (lf 55913107) (lf 31475224) (lf 16798721298492) (lf 55913107)) (node (lf 16929599868054) (lf 16515801307166) (lf 16929599868054) (lf 16929599868054)) (node (lf 108183) (lf 26875039796) (lf 108183) (lf 108183)) (node (lf 33354359) (lf 8594763239398408) (lf 33354359) (lf 33354359))) (node (node (lf 7394316839) (lf 26221279290) (lf 7394316839) (lf 7394316839)) (node (lf 17062194719) (lf 8950870523287582) (lf 17062194719) (lf 17062194719)) (node (lf 34553051857) (lf 13219136569402) (lf 34553051857) (lf 34553051857)) (node (lf 17347443265) (lf 12251141530638) (lf 17347443265) (lf 17347443265))) (node (node (lf 8175442375035016) (lf 15415736553496) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 14112033289) (lf 8951009304419368) (lf 14112033289) (lf 14112033289)) (node (lf 12674634408839208) (lf 32264745032) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 205107) (lf 8385997225615396) (lf 205107) (lf 205107)))) (node (node (node (lf 13766479907972) (lf 203119) (lf 8601228238968880) (lf 13766479907972)) (node (lf 25012299410) (lf 32265771032) (lf 25012299410) (lf 25012299410)) (node (lf 32401366733) (lf 23118016556) (lf 32401366733) (lf 32401366733)) (node (lf 32409244369) (lf 23644108848) (lf 32409244369) (lf 32409244369))) (node (node (lf 6564361) (lf 17480961031198) (lf 9023993147353156) (lf 6564361)) (node (lf 16257413673) (lf 13215362738206) (lf 16257413673) (lf 16257413673)) (node (lf 31765017) (lf 17484844941364) (lf 31765017) (lf 31765017)) (node (lf 17345866297) (lf 8314937528044552) (lf 17345866297) (lf 17345866297))) (node (node (lf 15829951401606) (lf 15420594372684) (lf 15829951401606) (lf 15829951401606)) (node (lf 17068593) (lf 32253734942) (lf 17068593) (lf 17068593)) (node (lf 117443) (lf 8952248670928954) (lf 117443) (lf 117443)) (node (lf 17695059853504) (lf 17611278547982) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 46488229) (lf 23116929048) (lf 46488229) (lf 46488229)) (node (lf 31327621769) (lf 6767379732257836) (lf 31327621769) (lf 31327621769)) (node (lf 120427) (lf 16522793238606) (lf 120427) (lf 120427)) (node (lf 219451) (lf 16377276037156) (lf 219451) (lf 219451))))) (node (node (node (node (lf 9703941) (lf 218445) (lf 8315628749348902) (lf 9703941)) (node (lf 46489255) (lf 62941208) (lf 46489255) (lf 46489255)) (node (lf 11688643994620996) (lf 7049404466883628) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 6561611424266754092) (lf 17484844955744) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 14179607584390) (lf 212349) (lf 16379960391736) (lf 14179607584390)) (node (lf 15718443541) (lf 34154282008) (lf 15718443541) (lf 15718443541)) (node (lf 15725791765) (lf 16522784849966) (lf 15725791765) (lf 15725791765)) (node (lf 9023792384942256) (lf 31733897276) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 29838093454) (lf 14044991363118) (lf 29838093454) (lf 29838093454)) (node (lf 8202775085) (lf 7049677465744414) (lf 8202775085) (lf 8202775085)) (node (lf 128715) (lf 13768355516470) (lf 128715) (lf 128715)) (node (lf 65918651) (lf 17610473240584) (lf 65918651) (lf 65918651))) (node (node (lf 14107828777) (lf 63014520) (lf 14107828777) (lf 14107828777)) (node (lf 28642218693) (lf 14178781259816) (lf 28642218693) (lf 28642218693)) (node (lf 61196997) (lf 14044575602752) (lf 61196997) (lf 61196997)) (node (lf 213273) (lf 8597238751192084) (lf 213273) (lf 213273)))) (node (node (node (lf 3936775) (lf 210267) (lf 8177090283216934) (lf 3936775)) (node (lf 17064495) (lf 14043757704216) (lf 17064495) (lf 17064495)) (node (lf 14919441935) (lf 7050091661656108) (lf 14919441935) (lf 14919441935)) (node (lf 12886153764588622) (lf 14519711049742) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 47000211) (lf 51144728) (lf 15969252575292) (lf 47000211)) (node (lf 5588619561984091158) (lf 11566111019038) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45591) (lf 17479207775284) (lf 45591) (lf 45591)) (node (lf 16271059509) (lf 16799286225004) (lf 16271059509) (lf 16271059509))) (node (node (lf 7125355013) (lf 14182432414774) (lf 7125355013) (lf 7125355013)) (node (lf 17062723127) (lf 8950045889560606) (lf 17062723127) (lf 17062723127)) (node (lf 113357) (lf 15417621921846) (lf 113357) (lf 113357)) (node (lf 6886012574028577854) (lf 9023985094289416) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 24874666633) (lf 14589757504536) (lf 24874666633) (lf 24874666633)) (node (lf 54365831) (lf 13216720650280) (lf 54365831) (lf 54365831)) (node (lf 62771943) (lf 17480549986368) (lf 62771943) (lf 62771943)) (node (lf 202023) (lf 11429460593700) (lf 202023) (lf 202023)))) (node (node (node (lf 6977933276680327) (lf 201065) (lf 16791205083184) (lf 6977933276680327)) (node (lf 16518490709164) (lf 17480549957656) (lf 16518490709164) (lf 16518490709164)) (node (lf 107089) (lf 8951009841290284) (lf 107089) (lf 107089)) (node (lf 34288291535) (lf 28362962980) (lf 34288291535) (lf 34288291535))) (node (node (lf 8139287) (lf 34142485528) (lf 17623895038012) (lf 8139287)) (node (lf 16255315509) (lf 11978409008158) (lf 16255315509) (lf 16255315509)) (node (lf 126615) (lf 15420568410164) (lf 126615) (lf 126615)) (node (lf 33353271) (lf 6203737748031496) (lf 33353271) (lf 33353271))) (node (node (lf 5299825683971458054) (lf 14594751899712) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740698673) (lf 14177450105886) (lf 8740698673) (lf 8740698673)) (node (lf 17622443342040) (lf 13768892387386) (lf 17622443342040) (lf 17622443342040)) (node (lf 17346916961) (lf 8316175283941390) (lf 17346916961) (lf 17346916961))) (node (node (lf 61699759) (lf 17477328719896) (lf 61699759) (lf 61699759)) (node (lf 5912387943877872648) (lf 15415742873640) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32407670473) (lf 17481623730248) (lf 32407670473) (lf 32407670473)) (node (lf 219445) (lf 12254094320676) (lf 219445) (lf 219445)))) (node (node (node (lf 88709) (lf 218023) (lf 8597655094587442) (lf 88709)) (node (lf 16655125669522) (lf 14596199980056) (lf 16655125669522) (lf 16655125669522)) (node (lf 30253882057) (lf 17478134032430) (lf 30253882057) (lf 30253882057)) (node (lf 32409232049) (lf 15972895346736) (lf 32409232049) (lf 32409232049))) (node (node (lf 15482395) (lf 14182428744744) (lf 9023998516062316) (lf 15482395)) (node (lf 5624718865320142888) (lf 14589757515806) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 48733) (lf 32567348) (lf 48733) (lf 48733)) (node (lf 6777925770117435480) (lf 8315624722817032) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 7661178405) (lf 17482178690124) (lf 7661178405) (lf 7661178405)) (node (lf 34544644785) (lf 17475986583582) (lf 34544644785) (lf 34544644785)) (node (lf 124651) (lf 24997064762) (lf 124651) (lf 124651)) (node (lf 203659) (lf 9023985899595790) (lf 203659) (lf 203659))) (node (node (lf 62216869) (lf 12805191785496) (lf 62216869) (lf 62216869)) (node (lf 8177095005538440) (lf 7471067179277356) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65919723) (lf 17482429034574) (lf 65919723) (lf 65919723)) (node (lf 205117) (lf 16239836560420) (lf 205117) (lf 205117)))))) (node (node (node (node (node (lf 9735) (lf 200005) (lf 9021514951204900) (lf 9735)) (node (lf 62216869) (lf 15416541862936) (lf 62216869) (lf 62216869)) (node (lf 20748875) (lf 8948810818018348) (lf 20748875) (lf 20748875)) (node (lf 122603) (lf 32267890772) (lf 122603) (lf 122603))) (node (node (lf 12336655) (lf 203659) (lf 17616110385202) (lf 12336655)) (node (lf 8201201189) (lf 15421642156056) (lf 8201201189) (lf 8201201189)) (node (lf 16520780028104) (lf 7190829419495470) (lf 16520780028104) (lf 16520780028104)) (node (lf 34557254321) (lf 16791473536562) (lf 34557254321) (lf 34557254321))) (node (node (lf 49102491) (lf 17480963652648) (lf 49102491) (lf 49102491)) (node (lf 48589992) (lf 17475986548766) (lf 48589992) (lf 48589992)) (node (lf 63051) (lf 7894105623393334) (lf 63051) (lf 63051)) (node (lf 6777925769845846072) (lf 12662653087752) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 14105727527) (lf 27700033614) (lf 14105727527) (lf 14105727527)) (node (lf 34410426544) (lf 6767241756432424) (lf 34410426544) (lf 34410426544)) (node (lf 28627557) (lf 7472856570040384) (lf 28627557) (lf 28627557)) (node (lf 218023) (lf 8314801699702804) (lf 218023) (lf 218023)))) (node (node (node (lf 70277) (lf 211285) (lf 7331016079339558) (lf 70277)) (node (lf 32124526223) (lf 13218583964696) (lf 32124526223) (lf 32124526223)) (node (lf 53843653) (lf 12530061700140) (lf 53843653) (lf 53843653)) (node (lf 32408717997) (lf 15346490689544) (lf 32408717997) (lf 32408717997))) (node (node (lf 41487) (lf 210303) (lf 16792278826040) (lf 41487)) (node (lf 5552520258781471780) (lf 6133646834028574) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 32940337813) (lf 32257931310) (lf 32940337813) (lf 32940337813)) (node (lf 65923827) (lf 34393335356) (lf 65923827) (lf 65923827))) (node (node (lf 33311) (lf 26218131502) (lf 33311) (lf 33311)) (node (lf 16794286637) (lf 12803060560926) (lf 16794286637) (lf 16794286637)) (node (lf 25475669) (lf 14043233425462) (lf 25475669) (lf 25475669)) (node (lf 17346910781) (lf 8598474091169800) (lf 17346910781) (lf 17346910781))) (node (node (lf 22726658697) (lf 34142485628) (lf 22726658697) (lf 22726658697)) (node (lf 8036632798268098) (lf 17477328726056) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342725) (lf 14594330372160) (lf 64342725) (lf 64342725)) (node (lf 215327) (lf 13488899520532) (lf 215327) (lf 215327)))) (node (node (node (lf 10235399) (lf 213345) (lf 9019454977500208) (lf 10235399)) (node (lf 25950510765) (lf 24995984408) (lf 25950510765) (lf 25950510765)) (node (lf 6020685853350202382) (lf 16518489341996) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288819947) (lf 16383592684558) (lf 34288819947) (lf 34288819947))) (node (node (lf 11422411283) (lf 27431573528) (lf 15970863194172) (lf 11422411283)) (node (lf 24878337687) (lf 6556134180149278) (lf 24878337687) (lf 24878337687)) (node (lf 111315) (lf 24997033012) (lf 111315) (lf 111315)) (node (lf 32946899156) (lf 17624993693812) (lf 32946899156) (lf 32946899156))) (node (node (lf 5263726381305709572) (lf 17480967322678) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8471211551) (lf 8950595645378590) (lf 8471211551) (lf 8471211551)) (node (lf 115423) (lf 17487007120438) (lf 115423) (lf 115423)) (node (lf 17626477227230) (lf 7329638468569102) (lf 17626477227230) (lf 17626477227230))) (node (node (lf 31319216777) (lf 17475986537496) (lf 31319216777) (lf 31319216777)) (node (lf 14112034373) (lf 8950596987555880) (lf 14112034373) (lf 14112034373)) (node (lf 64868007) (lf 14045649344584) (lf 64868007) (lf 64868007)) (node (lf 198961) (lf 9018628733160484) (lf 198961) (lf 198961)))) (node (node (node (lf 19157513) (lf 199021) (lf 16791205084208) (lf 19157513)) (node (lf 5514450355327091730) (lf 32264720408) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 25469519) (lf 16522784325676) (lf 25469519) (lf 25469519)) (node (lf 8460704723606702) (lf 16247770109988) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 41758343) (lf 14044987168798) (lf 16793889441854) (lf 41758343)) (node (lf 8739121705) (lf 7893277768440862) (lf 8739121705) (lf 8739121705)) (node (lf 31765077) (lf 32267872308) (lf 31765077) (lf 31765077)) (node (lf 66973367) (lf 8174062599686152) (lf 66973367) (lf 66973367))) (node (node (lf 31052354215) (lf 17480969944128) (lf 31052354215) (lf 31052354215)) (node (lf 17331158585) (lf 14589766969374) (lf 17331158585) (lf 17331158585)) (node (lf 58981) (lf 7895892866672698) (lf 58981) (lf 58981)) (node (lf 34560926401) (lf 14312731080718) (lf 34560926401) (lf 34560926401))) (node (node (lf 61437102) (lf 13217241782296) (lf 61437102) (lf 61437102)) (node (lf 31327621829) (lf 17487003450408) (lf 31327621829) (lf 31327621829)) (node (lf 32407655081) (lf 16522792714316) (lf 32407655081) (lf 32407655081)) (node (lf 219447) (lf 7331015810904100) (lf 219447) (lf 219447))))) (node (node (node (node (lf 99973) (lf 211273) (lf 9023439096567844) (lf 99973)) (node (lf 14911036967) (lf 24979728408) (lf 14911036967) (lf 14911036967)) (node (lf 16108059989698) (lf 14041878652972) (lf 16108059989698) (lf 16108059989698)) (node (lf 16805844557) (lf 17483234340948) (lf 16805844557) (lf 16805844557))) (node (node (lf 23529856647) (lf 215971) (lf 9023440975616050) (lf 23529856647)) (node (lf 15717393957) (lf 17483234322456) (lf 15717393957) (lf 15717393957)) (node (lf 43603) (lf 13217524908078) (lf 43603) (lf 43603)) (node (lf 32407659185) (lf 29981968444) (lf 32407659185) (lf 32407659185))) (node (node (lf 57750676) (lf 14594746656812) (lf 57750676) (lf 57750676)) (node (lf 5660817894048293914) (lf 7471615056047134) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128733) (lf 8949636793922614) (lf 128733) (lf 128733)) (node (lf 32831035) (lf 18269894664) (lf 32831035) (lf 32831035))) (node (node (lf 7663276581) (lf 28505337940) (lf 7663276581) (lf 7663276581)) (node (lf 102083) (lf 11842331105320) (lf 102083) (lf 102083)) (node (lf 28625477) (lf 13769697693760) (lf 28625477) (lf 28625477)) (node (lf 208137) (lf 12114507882516) (lf 208137) (lf 208137)))) (node (node (node (lf 76421) (lf 218453) (lf 14315952306214) (lf 76421)) (node (lf 32123997839) (lf 15417615608856) (lf 32123997839) (lf 32123997839)) (node (lf 62235341) (lf 7190416834196524) (lf 62235341) (lf 62235341)) (node (lf 8460567284127916) (lf 29966235656) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 21258761) (lf 217471) (lf 26324532284) (lf 21258761)) (node (lf 8470687283) (lf 7048440515153950) (lf 8470687283) (lf 8470687283)) (node (lf 7755433910044820) (lf 12806265531444) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 125557) (lf 34393335358) (lf 125557) (lf 125557))) (node (node (lf 49729) (lf 28505319476) (lf 49729) (lf 49729)) (node (lf 11126791401138220) (lf 7190827272011806) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 32815701) (lf 8951011183467574) (lf 32815701) (lf 32815701)) (node (lf 6849983639570135100) (lf 8388192490790920) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 31319216807) (lf 21220047896) (lf 31319216807) (lf 31319216807)) (node (lf 8036632797480068) (lf 7050091124785192) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29151847) (lf 15418964099136) (lf 29151847) (lf 29151847)) (node (lf 199973) (lf 16787446986772) (lf 199973) (lf 199973)))) (node (node (node (lf 43848327) (lf 221537) (lf 9019867294363696) (lf 43848327)) (node (lf 32397157039) (lf 14044563013656) (lf 32397157039) (lf 32397157039)) (node (lf 27836386959) (lf 13767012290604) (lf 27836386959) (lf 27836386959)) (node (lf 32409243343) (lf 16246155302932) (lf 32409243343) (lf 32409243343))) (node (node (lf 4974933052512019460) (lf 30089971224) (lf 17620136927292) (lf 4974933052512019460)) (node (lf 16929735402662) (lf 7259821627168798) (lf 16929735402662) (lf 16929735402662)) (node (lf 111255) (lf 25801293876) (lf 111255) (lf 111255)) (node (lf 32946899156) (lf 9776435043336) (lf 32946899156) (lf 32946899156))) (node (node (lf 15691170269828) (lf 15419384053818) (lf 15691170269828) (lf 15691170269828)) (node (lf 17062196767) (lf 16520096290846) (lf 17062196767) (lf 17062196767)) (node (lf 115297) (lf 7894518477127738) (lf 115297) (lf 115297)) (node (lf 131713) (lf 12113702576142) (lf 131713) (lf 131713))) (node (node (lf 8174891678910600) (lf 13216704909336) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 14114132549) (lf 8950871865464872) (lf 14114132549) (lf 14114132549)) (node (lf 16267923017) (lf 14595405162568) (lf 16267923017) (lf 16267923017)) (node (lf 197939) (lf 7330466055086116) (lf 197939) (lf 197939)))) (node (node (node (lf 27022135941) (lf 209261) (lf 8319478382252080) (lf 27022135941)) (node (lf 25146779283) (lf 14183613110296) (lf 25146779283) (lf 25146779283)) (node (lf 25469513) (lf 32257404972) (lf 25469513) (lf 25469513)) (node (lf 32409246417) (lf 28363487270) (lf 32409246417) (lf 32409246417))) (node (node (lf 6565397) (lf 32263453726) (lf 17623895038014) (lf 6565397)) (node (lf 16255314473) (lf 8948808938970142) (lf 16255314473) (lf 16255314473)) (node (lf 25473561) (lf 32271024180) (lf 25473561) (lf 25473561)) (node (lf 16271594041) (lf 11425702497288) (lf 16271594041) (lf 16271594041))) (node (node (lf 12530342776454) (lf 17481641819208) (lf 12530342776454) (lf 12530342776454)) (node (lf 17070649) (lf 15414400696350) (lf 17070649) (lf 17070649)) (node (lf 118501) (lf 16522787995706) (lf 118501) (lf 118501)) (node (lf 34560663744) (lf 16786641680398) (lf 34560663744) (lf 34560663744))) (node (node (lf 14645748269) (lf 14591636559896) (lf 14645748269) (lf 14645748269)) (node (lf 31325522569) (lf 11980288056364) (lf 31325522569) (lf 31325522569)) (node (lf 16042568028328) (lf 32265795660) (lf 16042568028328) (lf 16042568028328)) (node (lf 210235) (lf 14315683870756) (lf 210235) (lf 210235))))) (node (node (node (node (lf 26076580996) (lf 211277) (lf 6908253855309862) (lf 26076580996)) (node (lf 14914706983) (lf 27669325848) (lf 14914706983) (lf 14914706983)) (node (lf 14654151237) (lf 23116933164) (lf 14654151237) (lf 14654151237)) (node (lf 12815647313021004) (lf 17487018130528) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 27690344070) (lf 199555) (lf 14318368225336) (lf 27690344070)) (node (lf 15719494197) (lf 17484844941336) (lf 15719494197) (lf 15719494197)) (node (lf 124627) (lf 14179598638126) (lf 124627) (lf 124627)) (node (lf 8495820645179568) (lf 31703737916) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 5155429569463331854) (lf 26217609260) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33603544218) (lf 12528183700510) (lf 33603544218) (lf 33603544218)) (node (lf 108235) (lf 8950049110786102) (lf 108235) (lf 108235)) (node (lf 66975467) (lf 16236078462984) (lf 66975467) (lf 66975467))) (node (node (lf 14107824677) (lf 30115950688) (lf 14107824677) (lf 14107824677)) (node (lf 5840188786643076100) (lf 16516072365096) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 26511909) (lf 7895343916161088) (lf 26511909) (lf 26511909)) (node (lf 205077) (lf 9019313780449300) (lf 205077) (lf 205077)))) (node (node (node (lf 51718789) (lf 214359) (lf 16789862905894) (lf 51718789)) (node (lf 12869165) (lf 17479207775256) (lf 12869165) (lf 12869165)) (node (lf 62241485) (lf 12804939609132) (lf 62241485) (lf 62241485)) (node (lf 122479) (lf 16246152157192) (lf 122479) (lf 122479))) (node (node (lf 6040083) (lf 26216517656) (lf 32779566140) (lf 6040083)) (node (lf 8470154775) (lf 7892865451577374) (lf 8470154775) (lf 8470154775)) (node (lf 48729) (lf 32259992628) (lf 48729) (lf 48729)) (node (lf 15733664309) (lf 16246171031632) (lf 15733664309) (lf 15733664309))) (node (node (lf 84517) (lf 51181620) (lf 84517) (lf 84517)) (node (lf 17062723131) (lf 16518485671966) (lf 17062723131) (lf 17062723131)) (node (lf 115421) (lf 14592989243446) (lf 115421) (lf 115421)) (node (lf 130687) (lf 8600947992350728) (lf 130687) (lf 130687))) (node (node (lf 24876765861) (lf 13765120637976) (lf 24876765861) (lf 24876765861)) (node (lf 60658375) (lf 7894516061208616) (lf 60658375) (lf 60658375)) (node (lf 29150759) (lf 32262649920) (lf 29150759) (lf 29150759)) (node (lf 208165) (lf 8600949602963476) (lf 208165) (lf 208165)))) (node (node (node (lf 52240007) (lf 207203) (lf 15966568216624) (lf 52240007)) (node (lf 32397157033) (lf 32262619160) (lf 32397157033) (lf 32397157033)) (node (lf 8389164252632206) (lf 8950872402335788) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409231023) (lf 14523474927652) (lf 32409231023) (lf 32409231023))) (node (node (lf 55913093) (lf 31491608) (lf 17623358165052) (lf 55913093)) (node (lf 94777) (lf 11840987879454) (lf 94777) (lf 94777)) (node (lf 126687) (lf 26876088372) (lf 126687) (lf 126687)) (node (lf 31780407) (lf 10188751906824) (lf 31780407) (lf 31780407))) (node (node (lf 5298136284355380230) (lf 13770118172736) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062190623) (lf 7473264323501086) (lf 17062190623) (lf 17062190623)) (node (lf 34553049809) (lf 8950049647657018) (lf 34553049809) (lf 34553049809)) (node (lf 17347441249) (lf 12663458394126) (lf 17347441249) (lf 17347441249))) (node (node (lf 49110701) (lf 32256315416) (lf 49110701) (lf 49110701)) (node (lf 14114132489) (lf 14591109146664) (lf 14114132489) (lf 14114132489)) (node (lf 12673603213496360) (lf 32264747080) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 211253) (lf 8597103459721252) (lf 211253) (lf 211253)))) (node (node (node (lf 26887656070) (lf 204143) (lf 9023440707180592) (lf 26887656070)) (node (lf 32529542323) (lf 27411912728) (lf 32529542323) (lf 32529542323)) (node (lf 30253883081) (lf 17477865631788) (lf 30253883081) (lf 30253883081)) (node (lf 32409244337) (lf 28366108720) (lf 32409244337) (lf 32409244337))) (node (node (lf 14955029) (lf 22566168616) (lf 9023445002147920) (lf 14955029)) (node (lf 16257413657) (lf 13765120649246) (lf 16257413657) (lf 16257413657)) (node (lf 59093717) (lf 62976052) (lf 59093717) (lf 59093717)) (node (lf 16271069753) (lf 12112897269768) (lf 16271069753) (lf 16271069753))) (node (node (lf 15829952974470) (lf 32265832012) (lf 15829952974470) (lf 15829952974470)) (node (lf 17331155505) (lf 32253736990) (lf 17331155505) (lf 17331155505)) (node (lf 120551) (lf 32261075002) (lf 120551) (lf 120551)) (node (lf 34556985536) (lf 8317824551395342) (lf 34556985536) (lf 34556985536))) (node (node (lf 90797) (lf 23117977624) (lf 90797) (lf 90797)) (node (lf 31329718921) (lf 7048854711065644) (lf 31329718921) (lf 31329718921)) (node (lf 29153899) (lf 32266317902) (lf 29153899) (lf 29153899)) (node (lf 198973) (lf 16789594470436) (lf 198973) (lf 198973))))) (node (node (node (node (lf 18092549) (lf 210255) (lf 12254363280422) (lf 18092549)) (node (lf 46489231) (lf 31483928) (lf 46489231) (lf 46489231)) (node (lf 11688645606021706) (lf 7190141956287532) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12815647311435820) (lf 62978168) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 7689) (lf 213919) (lf 16792278825016) (lf 7689)) (node (lf 8201194005) (lf 32567320) (lf 8201194005) (lf 8201194005)) (node (lf 6128983214411523140) (lf 15416548180014) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 124531) (lf 31999188028) (lf 124531) (lf 124531))) (node (node (lf 15277104901262) (lf 14182430317614) (lf 15277104901262) (lf 15277104901262)) (node (lf 16793237045) (lf 7190414955148318) (lf 16793237045) (lf 16793237045)) (node (lf 104091) (lf 8950598866604086) (lf 104091) (lf 104091)) (node (lf 17488499299514) (lf 13487288908808) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14105727497) (lf 63014524) (lf 14105727497) (lf 14105727497)) (node (lf 30789702341) (lf 15415736559656) (lf 30789702341) (lf 30789702341)) (node (lf 61196965) (lf 8950875086690368) (lf 61196965) (lf 61196965)) (node (lf 214297) (lf 9019451219403796) (lf 214297) (lf 214297)))) (node (node (node (lf 6033927) (lf 212315) (lf 8319477040074790) (lf 6033927)) (node (lf 12868137) (lf 14181197181976) (lf 12868137) (lf 12868137)) (node (lf 6020685853485732934) (lf 7190829151060012) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12886153764588590) (lf 14521858541582) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 47001235) (lf 26220194840) (lf 16244131530812) (lf 47001235)) (node (lf 5588619561984085014) (lf 8948396622106654) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 60999) (lf 13219120837684) (lf 60999) (lf 60999)) (node (lf 16807930421) (lf 17623916806252) (lf 16807930421) (lf 16807930421))) (node (node (lf 5262036981152760836) (lf 14594749278262) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8740691487) (lf 7472852006637598) (lf 8740691487) (lf 8740691487)) (node (lf 49759) (lf 15417622970422) (lf 49759) (lf 49759)) (node (lf 6886012573489609790) (lf 10189557213198) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 31321313957) (lf 15414394371096) (lf 31321313957) (lf 31321313957)) (node (lf 60657287) (lf 8950047231737896) (lf 60657287) (lf 60657287)) (node (lf 64869095) (lf 17480549988416) (lf 64869095) (lf 64869095)) (node (lf 208167) (lf 11429461117988) (lf 208167) (lf 208167)))) (node (node (node (lf 70153) (lf 202089) (lf 17615841949744) (lf 70153)) (node (lf 16518490708136) (lf 14045636759576) (lf 16518490708136) (lf 16518490708136)) (node (lf 10892384841) (lf 7895890987624492) (lf 10892384841) (lf 10892384841)) (node (lf 34288291503) (lf 22036641828) (lf 34288291503) (lf 34288291503))) (node (node (lf 14430743) (lf 26213902366) (lf 16799526607932) (lf 14430743)) (node (lf 8739122713) (lf 6767377853209630) (lf 8739122713) (lf 8739122713)) (node (lf 8670640303869078) (lf 27411912756) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 31247927) (lf 11288263542792) (lf 31247927) (lf 31247927))) (node (node (lf 5299825684776764422) (lf 15419385626688) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17071677) (lf 14177451154462) (lf 17071677) (lf 17071677)) (node (lf 17622443342032) (lf 8950599403475002) (lf 17622443342032) (lf 17622443342032)) (node (lf 17346916929) (lf 8597650262749198) (lf 17346916929) (lf 17346916929))) (node (node (lf 48848044) (lf 11980286482456) (lf 48848044) (lf 48848044)) (node (lf 5912387943877871624) (lf 15415743922216) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32407670441) (lf 16520376785996) (lf 32407670441) (lf 32407670441)) (node (lf 220469) (lf 8597240898675748) (lf 220469) (lf 220469)))) (node (node (node (lf 105093) (lf 210291) (lf 23907039282) (lf 105093)) (node (lf 8202250803) (lf 15420836846616) (lf 8202250803) (lf 8202250803)) (node (lf 32401365705) (lf 7471617203530798) (lf 32401365705) (lf 32401365705)) (node (lf 34557254377) (lf 16246162642992) (lf 34557254377) (lf 34557254377))) (node (node (lf 81563) (lf 14594745608232) (lf 81563) (lf 81563)) (node (lf 5624718383880622104) (lf 15414394382366) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 47691) (lf 34124394548) (lf 47691) (lf 47691)) (node (lf 6777925770117435448) (lf 8597099701624840) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 5513169417) (lf 14596229081166) (lf 5513169417) (lf 5513169417)) (node (lf 50688176) (lf 17475986585630) (lf 50688176) (lf 50688176)) (node (lf 120515) (lf 17479744679994) (lf 120515) (lf 120515)) (node (lf 205711) (lf 6203739358644244) (lf 205711) (lf 205711))) (node (node (lf 121517) (lf 13217510218776) (lf 121517) (lf 121517)) (node (lf 8177644761352328) (lf 7893279647489068) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248651) (lf 16522794811476) (lf 62248651) (lf 62248651)) (node (lf 197951) (lf 17614231338020) (lf 197951) (lf 197951)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc0b60ba625f01ba25d8c9c0767729e268a2850e1509e0679885828c7cd5288062a33e590bf44390bd604cbf63164213084802d2ffcd3e2ff45f709085f53c5d1524444bff3508bfd3bdc45202a83c62bb82ed3bcc42612240770fd80760e9cb3e3cc419f3008c5901de2a20fd8ef27858ef63c580760679e560e982c279098121579e068bd9e6237b982d8a8c3f63bd8f1601d819e8a89de20d483c63008c0e8c74ef30fd8ef18becd527984ef33c5837e0678ef23bd807660aa2fa34b4ef33c5837e795834a7788b6a0998ef60bc819e77c865a768808a10682b63dc8ef23e39e428c8de261ae8489196cc0e11686598a8cef601d819e77ca2a25f7631f34b98293bdc19e77c974a2d28ef6796631b104826615882b20ab8b6e0229e5e1169da18c5cc12291574b0f48f31442c71a3d1c86a1d748631c58b2624e8735212c8622128a453c5c0625d24f073c58f45362cd8a0688f06442631336288228c463072cf82a15d2de268c09e6201da3060a88b3e2d29e561fe9e5a394974a66b8ba667e631324d893a1d79e498c2c71a1d762b302a82e58a9d1323e450df88b9e5d09acaee0f340770fd90c20fd9e62789854676ca20609a807618583c93c2c17a8b246db3c290dd0b6d12e3dc426b0679df2099826a7789e068c2834a785a2a60a49e2614a852e1b69db2798817a8b28d520ed83ae18a86260b662a70999de28c2834a785a2b276c806a0a98b528a9630f0f4a2e101dc0768c2c3f68b8630701c8b560a863032d480620a862ff2de8bd501dc3f601d62c70ad808a7684077018807678182a62d49e621459e253becefa3de4ff32b68f0a42c465b0fd83c501dc19e77ca2c676c806a01da2060a98b4a2d49e5a798a2fe3bd865a10483c53bdc3de789465b0bc848a3e48ef63fc9e2639486598bfc19e77c9e261ae9e412ffcd92798477f3158bfa2ff8a4501de2c676c817a0679df20fe9e2679680768b284ea798852e3949e161809e421ae9aa901dc3fa78982920f4817a01a82f20679df218a86260eb83b679086ba1df8b02354802e798807614b9e160d2837e7789e561058b6a0ad923312289533dc912e3e3477f0679df27899e421ae9e5a88082da798852e3949e160d28602778841664842db8809e4205e806a7189c661df82da1c88a462548d9d0b6cb0600b82da2c1802e37481d6169477f880817a01a819e77c9c62719834a18085861629de206c8416253923226f8b061df802d8b1e2c68ace2b23cc62fb018a2d98bdcb5235482a68bcc01a13c62c70a49e26151a2ab798a29f3548d91067c4028b19e168aa9db2067853a8a7419f067a2e70d1a2e58bbc0160b9a2eb2bb83c58b9c4028b8c0620a5629f4309e615fac20618b5703104842e8a750c32d48f31067c19e7988b521008f3301882a53bfcefe126849e5c34eff5fa84ae5c0419f778819e100a2c6785856279045ff1c680722d58755067dde28aa819e0dd9e562da84028b19e1637b8b120bc85fe3f68efe4308ba917fc5fe785419f8aa9db2100a2c6785a2c27928b26011893a8b89e5637b8b6a0c5819e3cacf723bc90b62ea419f78583162da826676c88060038baa42e8ef63caa20a0674f073c18f318b8c4028b7cb3e0a645ff88285fd8b6cb4a0a962d73dd91323e862ab100806a88182968b19e168aa83c6126849679086ca66662d326785a58b3c9f2258ca76258501344390118b2cd5213d62c7018836e0a562c301c8b560a762bf435a2bb4438f618adcb22010828d8abcc160f262ab8aa9db28ab9e160db829a8accb52798854678962af14a9e258aac06a0a582a60db8b52785a2a7798852e78950ab3be90aa2b662a3107a29f797a29b30383c531aca6627b8ab5318cc622b88c698a5cd52366628b7729e2614f9db16e4e28a6e188c66e4539b17a85c217b93998a4cea23af9b718a3c20208184f58a2c8d62329bbd8a1c5421529dad89fcde289f62830208b6a0ad627f3919c3d89cc89604d502b2cd8d8d3c4e2725a14f0f44891263c38f1240a8f421ee898207d627b448a27743e902989cd5722e996e92f9cd162f8cbe62b78be189bca8e24989ee26f5dcf0c382f677362432a388e620488a91f5ca9289047c31f587c226f626b3038ccd899cc120f1626338e8e362c148072da82b91fec80626587f9897c71a2558b4e1d7625b2d582a5895c412043a255301cc0a3018a45895d35a0459375894c20200b624f4238bb744f90512eccbb62b18bb1892d13e42348372038835891ca921da881223888a9890c76a22c623f1da8a8e23b88a988ece323a462372a388fa29a8ab188cc81221c622f30383cd88ac3be0f182063048c162916227071820a08f622311782ed887c20e08c621b1318579885c1be06481f5884c9ea1728e0127ec9fa097824e5b749fb59c82526d7496f247896e27e8945883c1fe08c5a2b884a20e68a85b6667621352c946616c943d883c5d216f9971882ddb207b9e15881cae201a82a5880c17a13c61ff0988285) (ReplayFast.packedGroup 6 0x768843e8b1980e303977d8a2d58256d84425dfce727974fef09a865e789816a01d9dca7189c660f483e27968c02189862a0f18d821278c61197de260d585827789e4205a855a09a807677282627189c668cd9db28a28042189862a3fb865e0f483e25c09e5a3608c020f1844210f9e5e5df9da22db8c5e0228b320af9e563dc83028b2d12e3d68289197c65e3d6912e3dc807677282628b29e560c08b6a0ac83ee5c04fef01d9dca2c68fed197c0767729db2010865d8cdc26a8cd840a8dd465f1978fed8dde33605a9c62719862618a8d828dbc05e0416337796835605a858609a9e260fb807677283e27909c6688786be56482424f362fb08a86b13fbe2ca795435701d9dca3fb9e5a0d5a2ab0f89e250d5c26a0fb8fee79683568c99e62789a2aa39498313fbc16a8be82063fb632735484f18bec35635684f13fbdc627198d823fb501742190158b1c43e0f14fef09a840a3fb62ab01d9dca150a2fa13c57df0b68f595dfde5e79080767729c663418d0e127849a7959e6688e83021b08e725df465f01d9dca2c682620a382868c9865d3fbc35613c8d8b2b98afa319435700681820d59e260f4816a01d9dca7189c660f89e5a18a8106360c85221b8a450d5c17a01da28a09a860a183835612584a27909de25c097dd197c30277841a32d08d9105ae36e09a807677281a21ad86fa7909e267998d82795838a05a85861628582778a29e798854219747c32cd8d91197c07677282627189c662ca8e4a1978ff63fb910e44b8f62438828e8aa804a2f887c2792416b789807677284ee13a8d3e354816a060817a7989db28a28b2a39280428cd8d89360c26a06886fa7999e268db80768b184ee13a8d5205e9e6276ca28a3788d818b1c0767728b1a790a36e15685827788b6a0c0a2c63d6912e8dd62c701d9dca09882828b182858ddc07677282628de41a38db80767728262182855a1609e4277881a28b1a3767958b1a2da83020a18f5a44ba37b3dc82b2104842e437637709aa2cb0e286118b1c076772804276c817a8b29e261509e61068c60a1609de2790858a161855a8db826a01d9dca0989c6271981a213da2ca2b98b023569e622caa2c60a3828200c804a01083027929db279587c208682161d5a3732138a458b1cafa01d9dca0988f5a44b8f728b19e562da83020ac84120f362c73d6912e4388af22b9838a2f5a2ab33b8d063469e5e7969e662db8bee10b875f39c8c7d068c60a1609de2790858a161855a8db826a01d9dca098801a00a816a05e84e676c80421d79e628b18d9e24d81a23cb90f23d9a2aa0a362c701d9dca0988ae22c28b360a39e563d68b6a0c0912e3dca2c51d7c07677280420988b2a0a38f5a3d9912e43c8f723cb81a224d893a792875e2b88b3a7958b6a0c0a2c51d7c07677282627189c661d7875a1f09e562da83020ac81025c0636f09aa36b789a36701d9dca0f89e5a30091058d8c08a0af633700a801a7189c6624d893a79283ee441a2ae2b88c121d7886629162c70f380767728262104843e8b151070fb83c9361c77200b4d8334f8afa2b9807677282622ca80420a38f6643c91063608d863928e5224e9e667969e4a343886a315484b1c5893a1cc426b77c8076772826a0bd9de20bc8582183426b77c884a09aa336104a3618cdc58201d9dca8d9a36a0bb8b8a7979e2679083d6109a3358dac58200884f18d9c5827198af20bb80b202a9da2189a326790823e108822a56e426b77c884a160826a8d8c0767729e4278983d68cde3361aea31109ac41209a82ee00884fa2be83cd09ac41209a484b77c9de22128416790484b77c884a44b8f5a789a33701d9dca09883d68ce9e62354a3367968b220a082868a2804a792a35f2d389563666337354a33601d9dca0989c627198b423d1827e0a1a28a2cb8b1a8809e4a795858a1c6806e25587c21d64f472d08076772803201280427929db21c689563d1633b0988b2a1508281212dde277ca33a21263532fb8c318cecf7201d9dca098855a8ce82ae2b19e42000a3520a18f5e44c8f928c8635301da356772484b77c8076772884a13c8d52798a35601d9dca2ca82627909e261ae85428cfc2828c4cf5e44c8c3b3e48489212ddf201d9dca098801a00a816a060817a76c80428cfa35213b8ae62be8d3e3568d527988b2a152828a3d88f6644390f24358f2e441a35a7898076772854a2ca884a7968e528c48c39212c076772854a0109c6271981a224d893a792884a1d7635b0f483c98d4c076772a3528d5c3d6789635318580767729db201082627909e268a286ba8d3827d8cfc076772817a76c80423dc9de277c82622b28ad20ad808a768a33e1859e42789a28a0f586ba0a2a34f3d8a34b443a3473fd86558cfe33e8d19e598cfcbea8cf83cd8d1cbea8d0c3fe0f2633f2fb845a797633b01d9dca098855a1609de20bd82b18cdc58605f84f18a7cb368a7633327c89bd2f6cb362f6632f3358bd98aac0767728b0a2caa2a98cade4a2558da1)) (q (ReplayFast.packedGroup 6 0x16d857977cca9a07482313f4d00a3f4475f192875d2ffcbfe4145de330083c576cd08a719d1524535c632a18dba19e8e795c0c20e2a6a21e18b81c607484f147bca8636e86aa39e510f0ee8b0543bc2d616a50b336e867a3d550571da8801400d13e44e4fff4158e5e4479141154c4c61544fd71ef8fab4148fa744f90213e8d11e4154f9f074a21d3d5ca863858eaa1d78e7a31ad13a2ffd13e4554b9389291392c2d09a3d54acf425909a449475f3aa86bb3858e5d17dca8e31a42870128285157c9f229d895d136ca721ce895d134c4568a644cf2e48b8e26f426b38c8dce3a3419f2c48de22ea41838c98d5200a8b0502dcb9202d400f2be818213d400701d9dca0679df28d584ce0679df201d9dca0019e560c9a31a3d791323e49e42104a321001c4ce01d9dca09885f60018b0a2ce828e0129e49001c4ce17d84d20039db2157816a781807677282621ae84da001826a0a346bb05a8bfe781455f0679df21339e4278986ba134a34a3e9400f13385f60039de21579e160d98b861349e42104816a7818076772826201081728ad828e7968ac62b28ace1368faa43c8bd643b8cfe3359e661d79e5d17dc4ce790819e77c9e261ae84d28d3455f790819e77c9e261ae84ce134841205a9e0601d9dca157831e17d97013d0d1261acd09a3d045f73d68f5e44b91323ff8fd617d86b13dcc6d612244cf05a9e0601d910e772400f0679df201d9dca0bd816a7819e4215a84d210482628c68f5a44b8f723e782ae00384cd2b5cb322f548072b18aca31f44d72cd8bd5134de4205a9c62781419f790841205a9e0601d9dca098819e798851e2ca8d42134861610f843a1109da27789e5e022856a2db82be3dc8f7644b91323d68fa213580068da828d134c16a781819e7988d4201d9dca1479e42104826210f843a1109da27789e5e15a808a2db84d28b582bd067c0767728ad62018b0a2c88b1a7969e5634183f20674f470f48c592b5c16a7819e42718841201d9dca098843a7788ad205a9e06790856a10f9da202282be3dd91323e88ad63d1480720190021109e5d400cb6e10e9de13d1d10e1344807790841205a9e0601d9dca0988442797880642c90063df91ed201cf467969e4205a9e0620191323d78fa24009c631869e25400c076772a2aa05a9e06790843a778856a01d9dca400910f1439e25400c26213380060a34807790841243990023dd9e4201d9dca2019e562cd8d1a4439e160d5a336778510f3468b360e28bd63d8caf2364480701d9dca0989e26201800a01280422b69e4a76c8d3e8d74f473d18f627958806789500331f8e727994f7b3de8e7244390ea31f4807790816a78180767728262143843e10e9da2778808a15a830220197de0a24f633d19e42104816a781807677282623419e26186850e718843e10e9da2778808a15a82be3dc8f7a44b910e3d690020f4828a3d882f212f5c6305a9e0601d9dca1439e4210482620a38f5a44b8f7247bc43a778843e15aa3627684c732be8d91165c55a181426b2ca9e622c28b2e8ca416b790816a785826a77c86c6165a28a01d9dca0c7826231c84123fe9e5a2c883da8cf4ffb300a34131cc16a785826a77c86c63fe85968a2816a7858076772826a77c831e0ef83d231c50df8a98f5d3fec59609a9df210990dd165c16a7858076772826a77c861679086c678985260f5a34e16543571588b6e0d54ff72e1a33931ce31205a9e1601d9dca09a9df20c7a319165c16a7858076772826a77c831e149970109acc7216580767729c62719820678983e2796862a36085960fb816a78580767728262789810614983e200c80667969e4a3008b2e0f1843a09a9de23dc82fa8b2459705a9e1601d9dca47b85953d8c6b68be459731c8ffa88286b61859e420fb816a78580767729c660819e261958ff64438f628c682fa0cb9de279585965df9da208f822a5614ffb8828c728d982f21ad86163fea31a3d8910e8d19e253fec16a78580763fe9dc98d9e20a0fba36605a9e1601d9dca3fe97058d9c16a785807677282fa0cb9de27958b860b882ea127802213c8ae62f5631b5c09e253fec53214d8ffa76c620b01d9dca79083ee05a9e161b2981647bc5267894c730fb816a785a28a31c82f2789a3665c08f5a44b8f7247b574f30383c131ce31a31c573b8a38a4531cc3ee05a9e1631c91ef09a83bd31cc3ee8aba28a05a80767728f7644c90a64e5a20a05e8f0a13d9e622be8d3e3568d562ca83c247b80767728262719843a10f84427789e5e22b8b6e5ce8e9a2b68c725d3631b0fb816a785807677282fa8c69de18cec0aa0bb63372e1835e2f5631b10e83bd8a2c16a7858076772853214d9db23c29e615dfc4462e1835e8ac570301d9dca09882828ce827e2c89e623d19e593fee31e7984fef43c8ff9197c17a13a435709882fa10b82b109ac076772843a7789e420bea31905ac26a0fb83561609de279097023fb9c6605a858609a865e88786fa799858a18a8e8e8a2822a) (ReplayFast.packedGroup 6 0x44764532c1a44f2068c922294e3b38ea2c5912cbee2c38bae30da44743290b990acdaa385906e41d915a450912690a64433858daa39d643f18a8a4547bd1ee8d79e0590ed06a2ed893d90dc20e08f643301480e53eacaf236347bf1ef8c073ea893d228cc06228881d8e4c5ca8e4642f1d98881075cbaa41f90b9072c1d6072642b39d8dfa3958c6e909cb9a3068d2d908ce16395641f893893d21fe33e21f641b1ca894220ca41740d9059904cfc288663532938d7a8d4640f071802d902cdaa901ce1639e64032d387558ffc8122294da31d98889365cda22b98d958feca6e2ad63bf20388818e8cb1a87f637f2938eba35ca3532a9a24e25162cb07181858a0cfaa1ed5083419904d004c012420625b3898e7988ecdce3a362172ce8755884c80e21f5dcf0b08599454cb3a1d3513f014805a2575133075912f02889bd447ca662ac41cb072802d446ca568e84f0f2798f0d440cdba8df50ff018a25943ec9d288550f7151a3bd43cc8f28b242872cb8285438cb0e8d450d30c29dcd426c44e89c500b0c6a2810abc2660ab42b709982b50afc2660af42b309982b11cbc7161cb47331c587311cdc7161cd494b24789490a0c2620a0428f098828d220ca822204947247894524fc91e24f4aa729f8aa539eca8639e422f2a2822d39dca8639d4e832a18e81223ca82223488b2a0888921fca8221f48872a088850a2c2620a2427f098827d3efd00a3ef4a134268a1141dd09a41d507f44c907d403d1324034f5f44c8f5d432d132434503743e90353e2d0fa3e24f2343e8f213e0d0fa3e0506f447906d42bd11e4464fb74478fb5428d13e428507344f907140cd13e40c4fb344f8fb13e1d13e3e14d474548d4541ed15241e4fdf4548fdd401d00643d508740190c9406d0064064f1b4218f193f6d0f23f64f2f43c8f2d2b6d12e2b650a744b90e1351d0fe35150a34408d452b6d0a22b6508342b8ad941fd0a62b64a134208a1141ed07a284507341f8a11262d072262506f41b898941dd076262506b41a89890aecb6a09982b9256c9f229c895939fca8639f5e0736ba211157c92615748630118861772ca9688e474f1c6874d1d6c71a1d6418724c81852afca8e2af4ab72a38ab52acca8e2ac496b2498969257c92625749672498965207c72220747531c687511d5c71a1d548ab2a488a92b0ca8e2b047831c7878122bca9222b48a72a488a522cca9222c48b72a488b53a6ca963a64e8b2a58e893a4ca963a4407701d9dc905ac16a781423b2a6823908cca9a08c4e8f2a58e8d3a5ca963a563af27da3ad88dc9f688d62272a6a2258fdca6e2aeca8e27d8ab98fcca6e2a389f62418ab508fca9a08f620f2a6a20d8fbca1e08763eb1d9a3e71ca87b58f8c02206c63df08382372a682358f6e35e38057232a597218f5c04e03863d32bc8bd58f3ca563858daa8e863cb35d98158f1cb7e2f763c32a4876a26f63bf14e854a7f163bb1f289bd8ebca8e8eb63b7452903b42690398ecd05e4524fa71d988361ed8fa640c50530aaa0713ced052261913e3ce81f58ebca6a23e8ab58e8c9da3aea3a18eac59e39763a729a88e621c63a344e8e5d8e7d11637e50274479025453d1522a1914e39e639b3898a861a48dba39e6397171a39336b8e098e3d03e407494324789418e2ca8e2ae4f031d987b9004c0124218f0109aca9609a62cb1daa2c9417d09a4174f274028f2540fd15240f63872de8cc58dfc6a68df58b323398b1256c92625644db24984d98e0cba627880ce1d988ca1ee637f0aa857d8dec8f21f5513b380859f16791398dde2ce380636b32a8eed167d13e445459b16689ba16763673878d768d3c63e39763238c88df98cdca1e288862d4e4c91e35c89453e7ca9a3e74eff3bf93918b3cbb64454eff2a68efe5c8c1d2883571f175971b35e8e015c5c9268b3571315e954b1878fc63f8d13e3f84eff3bf939355282424e4570f247872a24f570b38591ed5c1c04e0414f173c585793f0d1523f04eff5c38a9a3bf97228aa899e8d9971229b8ed22ae4eff8d997125c393928d386b65c6970a36b97068849112454914e8cd86a65c58ed63bf87095c1d71e5c197198d9c25a4e4570735d97058d8ccb68d54f173c58fc18d7dc664445067454906626263573708dca2c1634f3a7971a8d397122a38a6e2ae899e4e4971e3a897228aa8242552634f5c68eba5c7634b2a5a2aa26e8e8d258c92625863472a3890627d8ab18d0c18a087570f5c382564e4633f457904b43e90498cecd76380621b36b85ba88663372a1971a36b8e7a385971d443e262443632f07f9df18cac92e291510f18b84e2443632325f87b9887ca9a887631b26b89ba88762fb1509fc18b5c57a3f2d11e3f24f3f4478f3d8b2cca622962b72a58e8e29082318aaca9688362a738b8e2a2c1628b2a58e323a6495b1ce8959892cb32316620b2498959425d09a42540f32a58caa3a540ef03b801603c5e632de8b328cb4cbf32d8cbe2c15e5f38786363975e17))) (q (q (ReplayFast.packedGroup 6 0x9348e8e96bcd5688065ab7088a4e70e65a73ab99421a99a7d968ce9e081870a128849601781b205ea59f899862d966d9e63ab9a01965d442090960995ae56a50f59b33a88d7266c9445964c65230aa1b57a9d54209096f976adea60559da9963c2425bf658b54aa58709096e1960d53609096ed95fc72a92b657b23d8abd95dc2425b465730ff9de195bd53e956c2425bd654b143a121951c2425b36543950916716ba48a1979b9a95689d268581fe4595b9b3659b99685e55a2978d7e91c904e3e89c66450a34e6bf9a165c2964d950d43e090a54207f9605950d43e0909af2581516716ba48a1978d964599b9b5458d7e6e6516795689d22978d7e91c904e3e89c66450a34e6bf9a165c29af25934fd33f49165922d9fa954953d675e54a675611724789ce9469a026a695466c08dae06f9e0613195924449126743a1162938a5a41986b270e9be6922a3ae1e49bb9946c9ce36a95923808a4e296911244591267198bb61ac8e7a252a51a663869265d651b7198a86247a536946a39a92281be6ad90661e49ab9946ca866869a7e693869e8eb962e68e823206da51a07d653b273a3eb35c9c1729795916e8dba250ca5666605ba306285ae3eb948247b96426bcc2326b6c1c6676c05e06c4faf154a39a7198fad65ed97a676951e69c9ada35d9e061548fbe44a597b2738d7229795922518dae3e8997a68791428d95acb4178fb9697ce9e5469442551949251a8eae131952a54da1162afa34624094d61ca94f1694c9ea3a78ea23ae9c1669c9ada702a3461549ba23ee80ca1aca48968fda8e6a0a3462af9a3e22e890223d80ca694a3ea6975a5727a8e9e16b8eae6958946296a5426b99af26b2a1cb2408abd6addae68eb9ac9695ca8636b81be24789ea41390622ed8fc24198f0644590fa381879a6929ae66bca3466ae5a4b1a4a21966cc9ea3a78a5e3a88eba25199f665e99ea418a34606f8f0666c80ca07d5a372748e9e91c905a418a2763ef8f0668d90fa1549afe3a99aee6b8a3460329ab5154c63e1545a372748e9e6a58ea66a19a7a8d18abe68d88ba24088f60329a4a8fa9a556e6e54650f5ad3032825a6ed8aba70c5a6b3a79ad269a9c1a70784c606f8ea61a48dba15e9c0e7008fce8d186b26e689e694e4de795ba1ca3798d7a35d9a6d95bdb9e94c8d725105b9f35e8d765464de78728de635e8d7670886926b54de706f8de63a7a1ca35e8d767089ad63aba21a7019c123f3a3461ac9b9e94ec0ca92261cb3788de63a7a53235c9a023ab99e667ca3462afa53a66b5e3f78f8392872656b09096058fbca428fb64bb1e6a4b990ece9e50f99fa65c99fe27481be2978a8636e8ea667b99e28d199aa2af891e24088f666f99c61ca876690e6567781a5638d7a399955dad2955951594dd46a54f95465248dae2738d7a94d65536a49c4a9549af9951e546523655f44ea365956dad2955da6a707a5538e6869206f84c68b5cdba8b5654f055a0f1952d51a69b9c227069ad606f8dae8e68692131a2d78b59159951d542519a5431a484c6844653f5258ea2523653b22e89020328fd667065378f6a39994cd9d26768ea2675652f1da88f220064d3081a4d194ac74606b855d941e5061fc514f4539089949c5ca562652335c8e01947c12622d651b1e49065945c8f632b8d35944ccae23a88ad943c09e8f5650b13c801a0416507016a309940c722291581735d981593fcea663b64fb18084ae1c064f732a9dc993cc78e38164ef32988a593ac99622964e73298e95938c9ba08f42d30b4802d937e2a63a264db36a8e01935c4960b083998d3ce1e8d364d338c862d933ca7a29164cb8a98e8d931c28e930d01a3db4cbb3a7a4b532cccba32c8b0592fcb461d564bb36b85ba38164b729ba38992cc11290b641724fa41621064af2968836905893d458d03a45864ab24fa2cf8b38df9929ce1e41e64a336ea49f41b9159926cb4e1d364973538d91924c5ba380647f1da88a591ec0661d464070198b4e1d663cb1d9a2118e5c11e00b622302aa2218c8cba68e5623329ea252087589b23aa231625c0ce2e9a321624cdba901588f2d5a309622ca1608758872698a45620c726250587f027839961ec9b222d58171788e013eacade3ea4fd71ca8a5a3f58941564e37625153cf4f3825a090988a5648a6e07f981622ea491605d3ce096988a29b981627089e62ad987a241988d605d3ce090959207f825a6228a6e625988e8fc987a624a47a62185f627b890223da38a8f2987e6208e9e3b28766203989a36a98161788e02444903e91f888191ed3ce032825a622989209095922978d7291ea4932ada48f2678231922c1be16d81f5921c0661d564838ec8e5591fc10a08d647b24088f661f98821ca87668a0893d91dc9ba08c4bf329b89f62ad40132fc8011283c83e2838e5591cca5e0648d7e251646f0b38dd22e5646b01680e5919cdce3a6646302580e5917ce323a3635327781928d4645b2618e01915c8720198759447c9ee) (ReplayFast.packedGroup 6 0x1e447631888a9e3658602502865e06285ae25099d6273995e1d89a1a6639b0252481be35e8a8656487922969ab66ae476365789ce247894a68099765108a868e681be455915a2ed90ae3cf906e38281f61d88b9a02f879a66ba3ae27d99c21ff8a5a620595f36b8daa6a6494b94d8d7a27395923808a0244491163f09c662ed894a1c9a11607f995e6a696fe13181be1a38579657ce7a8e6869e58b4943502818a18085ae65e8daa94e894265789ea516943235d8fad657c5ae062997a36aa53a385995e35d8e023eb91127198e7a1a79af2587595f16b818a65e8daa94e996650c82426bc9ee53f1cd76957494316b818a36aa53a385940a1809a0a66094826e88d7607f91ee59046233658602502865e06285ae990862207f8fc6250995e36b9c1665ea3ea6e8ce16502998235d9ba1705e6426578dae675998e6c0a4f26b94943180818a502865e3658fc616b862207fa64270599d625099e670e8d7a389a519250c91e29f8a4e9778dae96da5d635e81be6808e261a4a39a453915645688ba2ed90ae3cf906e2508e0a07d879a1c98b9a02f87fa66b5c17180818a502865e3658fc699085ae65e8daa7058a56972a5aa659a5c735d863e8f365ab16b818a180940a1978d963f1a64265e8daa7058a569728e1e18881fe6e88d760969431705cdaa705a39a45690ae380a59b35d8d726725c1798c9c166984fc716ba54a3f18ea23aea5c66a04fc7952a642966a5aa69f952a70e9c0606f9a4a35e8fc66958bb6292894596aceae0969545952e54a6c08eae6b9462396a86229529652524824a6b9654b3a88eba6ba4623188a54a3a88eba6a0654b51a9a9a9529a7d188e5c696686223ab954609296fd188d52a70e96e206f869218865c79908ea23ae99ea702952e35d85526b2a47196ae5f69718dae96a65c7971a5e26b5998235da61d96ae5f6990a5aa7b999d697896e17b9d97a7b9869297c65f7990a64a65ea60697d8a56297a5f9992d9d669fa5e3293a5e196ac1c21a3a5f6280a64a4568e7a65ea5a9992e64242b8fca380a21a9928d72295a5f9992d9d629399e5981cdaa981995d076c17607663e3005a3e1991c06a98fcb520a95af307f9af198ed52e09096e5952c9da36a824a952595f6878daa657661f2768dae96da61e98fa63a520663f8e68692456a63e3f2937a0709a49987e61e5b566336988d7a65a66071a7a549971e5c698c9a0e5219ace66196466ba8d7a98191ed990c9da98c4793247879241390622ed90663c1911607d879a381462307e8e2688684c63f18fe2188654b5789622587a4f258c595f6579a0e6829a1e93ccd7a8be641b36ba54925bc80e9064793247896e252879207d8f363c1906644aa4f11e4c7921ea90664448e0598fc1be092a21a5b58fca456a39998ec24a5905db376c8aa598dc1c206f938598cc9ce27a950d2e0cb822df89bd98bca4e25149df54589de700662b57ca6270909429988d42609095ed986d52209096d958ad62a0909465981ca02564654b36aa60658c62fb3aba5b5808e022952a2fa843654b145851e7fc6023808a54a871514f4538aa597fcb4a97f66175178242588660b591824252165ff10382a5979d5fe970c24250d65bb50c824a57e65b72939591968c24250c65772739d8f35e8a5a56458ff7608e52763540b01781b205da21e05ea5c29688206062860216b862e28aa5fe1c2940a0eb98fd7b9ca5e7b95ea78ec86b963fc70a63f9ea695ba5764e1a5ba3b596e995dcd96090951650f94664fa8d7e1aa865285b58ff1c298fe982a5767b9a5e696d660b982a61a980a6163b5a5f697e86aa987c24a547661b57e937a5b5961e5688d761949e0616786b963fc70a63f8a56297a5fa3b596ca985c24254458ff63fa57795d951963fca4e96d98fe5b865b7090952a63fced6960540b365805e06c8932008821a062a22a040812a63fa5b6985940a29694f209096a5502d40a5b466172978a62502969596de56e6f1ca5e2989bc563fcd9696d8ed663fa611951e54654566135baa60f090953163fd8fe982dee6273a606090a5d5981c2429735ee77b98daa36b96317b9c9ce972959235e960963fd6ca502d40a090951d502d8fe09094326e7940a0439ee5980c24251658ff1aa86ae63f65ff128849689965f79789a7297e89da97d65fb5439c0a70199ca69896c63858d7647b65f797d951a09296d197de5f2092951e50c9b9e8f665f357e96d697bcd768f6ce168f68e7997ad45a092961d69ccdaa36b9a71978c9ce978a5e69728daa36ba5ce0929631979c9ce9778dae564a5d635e824a58265e3273a5c6564a5ca35e99e5977c9ce65d9a9a35e8daa56465db4258aa52b3ce022b38aa5975d592972a5d335e9441973cdaa36b946d971cdaa36b9a8196de5be96da5c654a952e5438daa273a5cb35c9591971c9da094937a4e29372236a37d970e4d205e99d996fe5ba4e1825254965bb09682425b765b727a825a090962257f96c65b88dae35d959196cce32)) (q (ReplayFast.packedGroup 6 0x38091124459c664198bb65c294963b48abe2ae947636f8766239947d3edcd7a273891e3a78aba522947695ea1ca51f8dbe1d990811e4cd7a2738dae06481be728a53a1e48e9e2ae824258e4e6759482425244dbf297a47224f94761ca9479153c196188806e5028a6e368860215395fa59084c636596d235d857718f821e842820213a454f188806e29b8da218085ae1538e9e3b499d6087820213a85769688a13131868e18fa0fd153e5a229b806e368854e15dc242520454f29b8622070819636b85ae13181fa1a3857a3f38b0a08b824204494fa95e9511065c06e502a546180806e1888196502a569065d40a29b8da216b8d9600489d2065854e35fa56d153ca6e8e2899a16b8da250280120649f721538e8e290821d153c0120648a6e68da56d065ced250b418f7ce80f713a82020874013247a63646b91aa523938654f84c607e868e2a28a5e35f8e1e18f861e3f98fea3f78fb63f28b0a2849136154854e15d857a08b8e66065818e36d8dbe03d808a2c88011188c602188806e502962950bce9e685a551188c60201b940a188961e180a601502ca6e4fdc1fe087462301b8a6e368860218895e20909419368c206087494b296872a905462301b86023658622252824251a494b180894a0909449252cd7a180863e090894a36884ae5184da318f8a6e180821e82e820213aa10a055851a78d837a7fb494b35e9f5d188cd7a58b96124d8863e0649f5d01bc06e252862250286029908da24fd942e58b95e258493625888a5e3aea4728eca36550bc60250286222528da24fda642062a61650b824a506542f2938d7a2518fa2450942e092946950bca4e3aea36609294494fde5ea6984da3188a6422528d96180940a197818a16b8dae368942e4fda5ba659824a54659673ae8a563f1824a52053f76729c066b38e6235d93f550bcdae16b942e94e8eba97085ae36b8d7229789464188fbe94e8eba154a60950bd9666799ae635e942d659d9660929441659ca4e0708d7a251904e3f0824a524995f1a3a219368cdae990945636896e2586c25a4e254575b495fa5b19642459ceba2958fc5368cdae2978d7294e89463ae906259195fe3ef855101bcda2188916635d806e3b48a6e8e289c22ae894a365a3e2180940a197818a90c945665796124d8961a18f80ca78d595f35d85ae36b995e58e936659081be1e480ca71c54570908a8a36886224598d7601b8ed229ba38a270940a0628602659945a512891e2978e1e07e8946413907a518a57a87294562039451659ca8a070a3e229b806e3b48aba90c8da2188916635da38a270894a3658602502865e062996678284c652284ae95e9dfe04b814a76a596736b8d76657948251d891e29789464138bb6419911692e595f18f84c68425167368806e3b48a6e2ae894a1888d968f88602502865e90c9166090949251a9b9e50bc4c64fdc68e844516758b96525a2938a5b484c60328d7a7824da3252a596459806e3b48a6e8e28996368a2421c284a28db4da301b8ed229ba38a2668e966578c6e2708abe22e8aba2528622062870a12b96026738a5e35c8946090904e40f942650b93f68958da1657c06e3b498831258709593d60251bc24250e516701b8ed229ba38a2668abe252a3e23a5889604b4fbb36ba539398dace1319a611e6e53a3f19acd188c06e18086221e69629188d40a188948e2528de7090964d188c06e18884c61e6a56925bcc2a39846231888d96180940a197818a252a56a95185ae2978d7e1548fba417a112251868e2749385252c79a01b49436b28551188c06e54f862270c824a5bd879b6b6a2a9188c06e29b8ed28e2899a267a2b695b406f502818a18085ae01b86226bea48a7129c1a6a4953e67e84c61a48e9e2748dba06f857a3f386b207d9ad201b8602502862254f8a6e0969c31188c65e06285ae1888942252879a65c916635f9a363a98a6e69e494b674a55669a8ea629b9c01250db9a50f479b297862206289d21e68d7e9508e9e3a98e4667b99e229b8abe8fca1ca95e88ba66a99be25b99c51e6c9d2297862206285ae251904e719879a459a39a662479b29789d225190623ef8ea61d88a6e68da4391d8d9e21549ae1188cd9619799fe6bf9c1e6a5863e1318d7e842406f502818a18085ae1888a9e29b87623a78de68e289c201b8ea22508a5e1e6894651b905a89d9a3d250cea294c9a52547479b3a88a6e3a7a38a27d89c229799b225190623ef8f061549abe94f80ca43e406f1888a6e1d88e9e8e289f62708602502818a3798d9619785ae657879a01b9c225519a9a6809bba06f84c6743879101bc62229b87623a78abe22ea38a27d89c2180940a0628de601b9a6e6a29a3a872a57a693a57e696406f180940a36586221d88a6e0628de601b85ae3a7a38a27089f61e6995e8f8865e250a53270484c612ba08a90c8156782406f29b8e9e8e289f61979a5e54d806e8728751250ca8616b81be695879266b479b6579a1a6c094926ae9ad606f8a86) (ReplayFast.packedGroup 6 0x50a420b083862d05fc99e26d87fd004c4ea1d8820a004818e990860216b8a7e05f8e9e2938d7a4188dae38091124459c664008dbe46094925228ece525a5ee5c286ba1a9936619493fa07f93ca047823536fca4e3a78dae3f18dbe3b39535418ce9e512946a4188fc53f0c2524d9417f1d8801205f8eba54d84ae1c24fbf88389ba03c417f1808762004818e990820a29f8d9635e817e36b8fbe512417f2938d7a18085ae38091123f0907651a9966420817e848507716b8fc641d870a12893c9514c16283c4a7f29f806e180870a36884a21258a7a8cd83c60418afa8bc50773ae86528714a7f1d8820a293801235e818e990806e18085ae3688a1e29e8a7e3a78aa642490ae3808dae418e5ce3b3946129fce9e2938d7a247906236b8e024458bb629f893d418c8da5144a7f3a78e024498a7e0948feb236937129fc72622e8a7e88381c65c0899e06d89b60738b0241d802e1e2804e1fd88da52f4dbf9738dbd366cafa3664fbf365946a3ae863e8714e0b36aa2f91e6e39a3f49a49082c7620828a560048eba35d8d96063a64201b860216b879a97a8dae38091124499c664258aa622e8e0a3688a1a29e825a4de94e25c288c2234951e53e9512531876a93b4e0b97a8dae2958eba99094560928e091e6ca563ae81fe88381c608d821e26e81ce1e6825a382d45a5208dae3f1479b2958eba35da33613c8afa2c0802e013806203ea2c60f18ef6049845a0e7a28a2e69a7238291264258aa662c865278d9f5e8f381ea547420b1d8825a546401300484ea54541c708281c608c401301b818e00484ea54f8d7e3658da22878a7a96f94ee54f91b288799aa5c081ce2b98afa00b80fa3fa93e913ac25a1d840131d886021e68d960968d7e16b946613a8011398cea655044eb07f948e18f9466131823207184ea842479b1d8825a54f4763063806e180879a16b9a7a549a5be70089d2064932e3659c3235fa4724188fbe1d8a21e66a9f5e073865263480fa00b479b063806e180a6421e6931666f8d967018d76398a21e66a8da2073a33613c8a7a2b98afa6f0802e03e98be3facc669644e637018d7607f9a6236b9ace65d8e626b381fe6988fea08c86921a289ba702993603c9bfd66fc18e1e6950e09096c52c2e4c21cb479b180818e1e6a6162c281923658d7a01b9f5e063879a16b8dae961865294e818e66b99b309095a566bce9e12887091e6cb0a0648d7a063806e180879a3659a7e66b9a0e18f9f5d66bda7e4a0a21e66a9f5e073865200b80fa612479b66b8dae2c2819235e818e990806e18085ae36599b2128836e7c49f5e1e6850e08399aa7ce823613c8afa8b159b316b8d7a1e6870a3a795922928da11e6dae607f821e297879a2878e9e8d2a54966bcb0a0648d7a01b860218584c63659f3a05fc4ea05f820a08c597b082a2c965cd52a46bc1fa18f8e1e46b4b0b0638d7a65e9486180945e65c998a4df868e2c2810e052940e1258d96833598b07f823565ccd961808d7a65e818e51794860428b0a4dfa64236ba20e26e997216b8fea1a4868a54b940e54a8a5e3f18e9e03c95213fae20e84481c613a4b0b1a38b09047c11e3f3e20e03ea40d2c2c1c23fa81fa3f38b0a08b597b0638602517a64201b8da23658a4a29e997a12883ae03e940e66299b266b8096029a21e4df86a2833815679159af01b818e365820666b810e08d937d66cc18e01b8d96662940e468802e66a937e04a810e66bddaa7a0837a14f9e9166ac1c6887598b82e814a05881565489ede8669e3602580e623c813165ed4e654a86025178dae16b93e21948c2a86d8c6212b997a660ce9e1c2597b380859e39a597716b8e9e0878a4a3f19c0565cd45e1319485659d46a1319491657ce328c68e8d587c8962444887203888557dceae4e355e328e8e91552c78e24f542f073a40d420d08252451af131868e5528fe946ac9ce27894c53f7ced2399a38a3edc99a267a2b5399ca22287a4763a3479332a8d29188ca6a872457789d8989153c9f62418ac1065c12608d418f01b85ae50286220658dae15389ce1e4818e399806e5028622065854e1e4818e15d8d9629b8aba208a47a98889ce1ca8fb635c960a510868e8749f6637881ea78f4fb71ca8abe22ea4ae873868e580a57a57d45771e489ce36b940a16b8576399ce9e3b48ed69658d723809112719a39a67d45775028a6e15d8a6e090942a872943915dd5f28729601063c60201b8622065854e1e48a6e3688d7a13185760648d96063457735e87922738dae5028a6e36885ae3658e663f78a5a3ed872a24f904e3f08576420d38a3fac1c265745771318da215d4fdf29b8abe1318d7a273891e5028da23f7857636b938a53c8a8a070868e239a21a5428fce1d99075399ce9e3b48e66297a5353f7caba52fa1ca5334fb71318d7a36b8a6e3688a5a3998aba15d94d5399c9ce3a78ed236fcfc694d47935028a6e36885ae365879257982425074793273891e36b8d7a39987924d98a8a0708fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x2658ab5073c24e4d54177073817600b5633198866e58c5c17093825e4df5ab71c9a2c951acdaa51a4e0b2768e09228ca1a2284fd72728fd5381c9ea38143f330083f1351c67a705453b14e9ab5277e64227749232488d4543ec5b643e6123293a121396ce1639664770d6a50d686cb8a68641db02681d9692cc0e69258f701598f546ac9ea46a6473274a47143cca9643c4287098828539ac9ee39a643b36a8e79905cece1c06333249a331903cd728dde37624f640b2498a768ecc8a2291513b36a913a1ae4e0736b85ca38162a71c68b022ba8a768a953234c88ec23ae92c54c8d2ca3b1934549be3a64cf525f4c8925e35c926d4c8cd7a35d93213ffcd7e3ff89458e9d2ee30a92258e4cb022ba8d9d8dfd1564008e558dbc24246d63631c687228e9634b09091898bec24246962f30b084618b2c9ee299a2098adc71a2c08aea27b8a668a9cd92882625b38f8a45888caea2bf8c5a886c1023155df70dc829d779c25209091a1675c94e26f50d36759df64349f860c89de5874c1fe29161cf1c8871e93b5df76759df67e882fe80d61cb0dda2dd257ca7625743f30fc8c5d69ad2b21ca92b94b7d2fa4b7872a4c94bfb69a8c562fe8e89848c9c62a95c63297a4822514e6b299895d396ceaa7184a033968a0239a6117044810e5fd5f2f276a37d69ccc0e69c5d0327aa5628e45ccf005810572cdf2e72c83d60f89d0172cdcb20f79ccd442c0662d19109844c24252a5cd77359d5a0f59d0983fcca23258b05832c25a4e0413b2a48a9a0058139827ca922a6810e823c1165af5d0f74397d97fedc2670f8ea67105f677609d5a0f89cd5402c2664025f337179cc20bf9ce1714d7de0a25c4f7139c517cbdd3a73d83da7305ee72e182e17a4cb3e0e09e83015829d776c36a7765e4742990b578fc68619b963d731c38e34784bd71adc463ad9c29713dc4e71a83227315c4f0c99c4d2b5cb8633f8ad573ec7ea03a5c5372c9c520cc9cf9782d6661ca96596abdaae59e5a071a79a05776cb8602782e9713c33e7135dab6d8825259d5d7b02a82dd644c1126445d4b2fb8c35739cea264f5cdb02782dd63fd8fe7529d5a3919d3963fd8fe3938e4a75e5cab7369daa72a83267395dab0c382f67315cdb72c9cfa0c09cd9743dd0e3a98ea25ee5d0f5f48eae5ef5ca35ee8ea65f55c735f79b01584c68619e866e5845c171aa869258d5c030209af16abc68e6ab5bbb15882b16e8cec63af9c396e6cb5e2eb5b0302284326bc5aff2fb8e4e30c5afb230914d428d0a241a5af32db82b56b6c08a2da82b56b5ceae70a5ad30ad9acf2eb90863df5acb025812d6afdabe55b825a4d45abf09482424ea5abb2e2a2b16adc52a14c9fed6a6c4520f15a9700ea1fd6a4e2be30d5a7311683c52b1cac62b48c3569bda6e7cc853e7ed5a6f144850e7c15a6b2fd8c55327cc9e1dd88a5697ca7220488ea312874a21c5a5b3a8a409695c7de2ce805a1d6494b2728949694c05a2ce87de1d55a4f693952616d9a79693c5ba178945d515cdaa5155a4b11083c545bc25a45b59d767583260c3833e76d59d767583320c09dd9675d9d676e5a3f07a80d568ec3020c39f9568dda3668e9ffa0f79fd568ec3d60f6a16968ddf9a83283e28285a1b11582e1685e60a3f0c25a3f05a0b004860d67dc11e18359e3823a09e1428506140a0f27cba6467ec59d70c69f7563dc3720a5517b2d28299418cb8a8884e3b29989ee8e24b7f2df8dd508dc20e18b8e3a08d411f04798f64d7917a62c8011326cc9a372ce923a58dca8a94c9b3238c9a8d5a4c9047d062096811d674cdaa89659cb2948aa5671caea2c08d91670c90a34e889634a59bf288a48e25959bb01a807225759772bd8afe333596729da20964dc11222058f74188252047526727ca52d3d4ca763684f4f2ef8ca234d4a0b3d4904a3d38a8a044876641b8a0a220506300489ee299a38a3b5943a49990620909601418d40a355c1c641841a335481a113bc4ee3568d563a358b3071818e418e20e06b9061547cd922d3895d531cbce200546b3a88e16515ce028d78e75136c9f2136411f50d8012515811d519cece1c2545b1a9887d515c24257f805e3a0ca764fd487f31d8766203887e3a0526319099e5262c8824128989047d436498811d514c06e2cc839d498d262512c1c600b81ce88353fb071823a418c1ce00b44eb8d58e95063ca7688381c626781ce257806600b406f018a5fd004c18e00484ea418806e047c24257f406f004818e418806e13a99e2672860265a99e604793fa67a54473878e5d4fec1fe677821e3b38e65047ca5e35c8dae4988ea23859e0647b911244595fe719900207f8e7a39586a608d98f61d8811e66e8c2a60950838a990773a3a3623a4506309684e936fcbae29fd0863db476307f8a7a08744eb3658012063806e18085ae50f943650c941a510a6422938dae3ae8d72380911244591267198bb6400909624f8aa650e84ae5148ece5118e168e68e56507882a3688a7a) (ReplayFast.packedGroup 6 0x24851ef29d9716978507b41e997254b91ee54a59733b39dca32a8ca650381361a8a2567ba51ef50d855a6938dae1aaa5ee3d4a64141ed07a1728dae6799d8e3d49c0541ec5ca081855a208907a3b3a45e2698c8e29d9a0a365a59a856507b41e8e1647b8f52966507b1728dae67a9d8e3d49c092e7c77a22d4923090948665c9435157c8d268c8922157962125fca76291455f4df95fe178855e591a6565b98daa7638f525b1455f5b895fe17889ea2988d7618fa3663f1913a44d914a369897e5b9903e4178ece91c8e965b18c6e329855e5ac968222fa211248c8d2090945e54a8a622a29a3250d892254b8ece373a6563a58e8e03c94863298e1250381fa8d994fe1a591362039d5e41e492350d8d76298919e4669a3236a8e1697d9486081a65e97685ae17793aa12ba376365950e2e78bce92493e285b84fe14a9c624e49f6a7ca9f6e3098c1e41386ae1229c662488f9639d8b5e42a616f85b86ae0eb940d924c65230a9f5e86d806e14e4b9f50d85de298a5f65218e1636a8d7620894ca92a872a2e68b9e24f904e3e89c664509a5a39da4221ae8e561ab852614a8c1a307a6758dde4fa12b88229978a76924a37699b80fa99c637753288d63858daa50d8d7629888224f897061948c2a8dd86ba96d9e2e45287aa40e8841997c9e2990a49253265db97d948636a8d7697b913a1ab865250383ae4f864cb09c9fed547c5e2763496354789611d0c22a7be455f27c971615787428a9a4c9924d71615787429974fe335c89492e4c12200b48d329489da2e48dae094825a4d785ba3f8936e2348aa642490ae3808d764e24fe3276a4923808fe235797164de4b9368c8b92094825a4d8938a2768a524db88d22a9909240990ae42390024d7a5da4e38daa999937a2088d76283a3663808dfa62593564d985ae2e6935212aa66e99ec3aa013987d99dcc6e34b890a21d8c824298f8e1229f2a7bf8b5297a667361f8bc6997a48625a666f29d85fe0a4a65e25a587f61f83a999ac09e03966672768a5235ea41d2e4c25209693624e2935e976938e2768d76999937a5c5855e1d0935e294a65e23693662a98b928d3666729488da35d8daa2768aa67cb908e424900242b86ba14a8fe1976c9da2948ece373a6563a5938a4d98ca635da34e9769375932e4ca36465db45288c297665f735da5f68d3666335d82721949fed932cdc62bc8ece932665f081a5e9996c76e2e566573b3826998cce1e98c4c473118b058b4c99a8b4587f61f80e5323ca963b38e327728a463238ca6207664b042a649993ca1e3b38e921c28caa12aa299674c69e674664b0b4846198cc64225b662335c8a0d908cd7230aa421987c49e1c26533094825a4d8483f30a883d923c8f294c5a33830a32e9889a325489a766e989ea1728dae92399de7639bfe06ba655923e32e69d8dae70a8a629239bfe3d49ade3f199dd68ce61e4cf9a32987a6323559c11987e64e8cba64a36b89da977a61d993e63268ca32e69981ae993665336a9a8d993e32e4a1817598cda3207f821e29d825a5445a332768a5268ca6329075a338cb9a3236b94ce1729d8e6695a3324d89da2949a3235c9a89988e622548a64e6ffa52a994a6574ca8175994d32a063664f8cb9a7636b85ca76399dd988e622992825a54d664b35da637096943998ccd7235e99f105dc17688366238cba5de276a62236ba61d988c25a518661f9248e01982c99a917649344990969245a33699a41e68c649323699c9879cdae9244dff1caa1e5209d0022ed8a622738d7224f882637f641f234872a9078aa5830e0c283266072d48d91832e0ca5b6660322b88b61da891997ec6ae50465f744d869e7199a595e1c0ca5e165f317c85e25d059cf35c8d7667348272098e55283d00240c8a6230a8a0d97ae49636484e218b65e317f8969977e5de17285e265b65df50e85ba51860c3094a619687d53a830951158cc67619a9a1d584d61258c9655973c64a35d8e5d972c01604a505727d88ee41565c312184823bf65bb06a81ae00b64ab2788a5a1ca8d7a92a65b737ea5ab1678e55964d49a0909659676d9da08759939648d7635c9991964d9a235e9b51958d67609094b5957c24259865570f28ae20a9655352ba54b090966d951cae22bb8bdd8ddccfe01b83a9830cdaa8dd46e31b886d21af9f23829a0ba24e9f1d1b8c6ea1b8a0ce7c8893a83046eb7d2a15e24ea16d1b7e16a857882a85846cb95186de1b286ea8286547951a0961b8a125951c6d21afa09158cc66a58c654320087f62cea30994fc09694dc04e03a636b917a36a8a2571b093825e5b14fe32739719383d1563f8861d37fc91e2969071301c9e2298872a35c87b330187b125dcdfe25d8e0d94cccae91f4f5736a8a6235d864a3d5651b8cf8885929c1fa929650f0eb81058ddc9e2296872a35ea37592ec66e18da4b9366cae236664f33738dc213c64bb36a8a5a35c8f5592bc9f623b8ab5923ca621caa40d763c9ea0649d8d922c24e4e26483)) (q (ReplayFast.packedGroup 6 0xfccb420fc5eeb1fa8be17b0c06a8b65eb305e84f5206ca7625a9716206a485718c11a67a8e3a3b59c617a8cd4a3648ade3755d8f0b782e202c84cd4edc2424ed5d5f86d9d5e83a5d871e69545757c3d68065c630909535693c2424fb5a1f2d3a48567ac11a15f59371dca33161fc3d680749ff876822a7bd484330083c920ec83a27f884153fced2982a3894e4c7d299a47cf1f4987d132c7ce885411b1328119426c4961bf503b2739391307c2424ee49730858a451d0c4a21c4457b2cc8bd22bb8c55132cc1e15e99ce40e8c1e1ad8222132897215e85ae29b94fe2afa38a2ae899a64d870a3a5a1e2426874164dc24250e9a1e53354ff40e8c1e1ad8222132857a53f85ae0628a623b48242544953a36aa5d5449c06a06c457b1ad82221328a6e3b58c1e95e897215e82228f8a1e204b874140ed9360179125309cc2a6304c1f25c86b608884ca29b8e3a17da2ca3b48ed622e872630985ae1be99ea307824250e953a35d9a4e1809039693d3ae0eb94121ab84768334c271ad8222132897238e8ed63b499ea69386fe1288c25693c24250e953a35d9a4d40ed4621aa88d240e89e292b94cd693c6fe853848e97e497325c8d9564dc3ee1bf4973208a25e1ad822213281aa27b8e3a8a98ed23b589721be993608199ea090953a96e9a4e18393ae97a8b522cd83ae50486ae11d810e7e6a0c67a8830202aa029693d43a16b86028c9946218b86aa92588d22cd89e2533877203687fd64dc6b608884ca38e8ed63b48c1d31ccae231c49731ad822213285f622e8e3a3b58ed227ba2a667a8c1e090943a54ea5ba25c85de1bf84a24eb49731ad82221328a6e50e9a4e51886aa5c288d24578972278904a533a4ae540880e64d5a4f08186fe97a840212384a22cd94124eb86ae043a14a7f29eb20c080aa81259eb06b91272088105309e5f24eb85de50e498702580e107bce16261411b046912607b8a6e0878a420048da21838c2665cced288e41ef0468a6e36881ee307961b3b4870553fc9ce27a951153ecdae99454c309093e5157da4e1579435467c242543519b0fb8105458cb4e019a309449c11a38e8ed23d48c2540eca62540953a20d91626964c8f29888428ed8e55309c1ee307ca62090948a50ea5f654e411b1ad82220464a033738e95261e37e69649831028c61223c99229148872a5a2ae2918e2e0f2481b2d08b4625a46b350d863e521455f172996907bc6b608884ca8fc8ed638e8a6e2af88ba368a57a365857a7dc81ee00480ee79e81ea15784aa953455f36591aa298822220881062238016452812e4179efa044855d07bc57a1c484aa07b457b35d8d7296841ef36591aa2989d867dca15a07b888e44d914a40e905e157880e15e883e4f2457b2a2a4a5157d4fa5c394c1132da32157811a132961a1ac881a096855a276857a4d7938e16e8d76234a3ce1a986524d683ae4d5481b2768a5209693664d78dae16e8fc51acc9da294825a4d886b2995938e36a88da2a9908e424900242b935e35d8e0228085ae53f93551acc9da29493662368aa642390028d9935d132d37e13296e21728dae27a818a2088a6294e96c62498a7657f8d763f19e06591911244582063239c6640096e66968a0267a44cb5b896224df84ca57fa6565b98e1636a8a6227a85e235d9d8e5cc8e0251a96c63068c2a56984aa44986b2444903e06a81ae31ba6565b9820627a91da06286fe180a5ba072956e03181f6260881a221968226196b22038c76220a64a57349872a4877a8cc88f291f858a28e862d221cba63c3481b47688ba23188d634b96b25a08bba2a4876a91f881a2f0a3323718b05132d37e062964657f8a6227a85e23f1a366369898636a913645296e640f86b23b381f63a5813e0568c6e32988865ac411b094811a68c84ca15fc24254a457b3b3a5b1132c1c236b855a2988242466919e718997254b86aa5c28e16455915a40090ae3f294366938d7697b8a0225d857a15f8e5627893e21328b6a3098c1e12a8ada42d8bae0bc830e183a095718d48646b9435046c252046573396a8e0153fc4aa1bf488f223941e98c93c1223cd768d98a024f242d35cc920a0b4411b2a2855e68c82425179c6254b8ece9958dce52180f23a58e8e54a81fa5038c6e3298e12298869653f9d5e203811a41c8f4a410822e260888d718d52a50d9c625219ec250d8daa06288227ba85ae95d950e06ba50d7bac49e1bf5ec335d8e1636a940e1ab810e90e9156456900242b8a024f884aa1bf85ae180897638093aa2e68ba627084765329ea204d812a025a52d718d43654a9c0b298a5f5280cc2a1948a0141ecb520a84923248869e1ab9905248daea1a59945234cdaa97b455f68c88d215789225b8937e41e8206172855a2089c0a5b98ece772a45e32a8ca626995ce5ac8136323811629d9a0a7b05c0b298907a3d496c635c9e0644491167199002696a42267ac6a656999e70eb95cd41ed6e259185ca27a8dae2988fc657f492315788d268c907a) (ReplayFast.packedGroup 6 0x78e87aa86266c700781059b0c02204c66bf6da9c263ad9c419aee6ba6dc8eae6d666bb3ac8ec670b4f4b07e8e1e08b880e3d2657736aa5759add6fa3a996f59acceba9ac5c4f76382e22e19c4d9accd768dd43ab0ea839a02782ed9abc20e9179dca26e9a7208f63b33ae8ea270b59a7015a3055d0d7422e999a508bc1fa070868e08b473f29e873d603cb16402872e4038f755fecb2e3d7900e5fe8289600e3b293857e33f7980e6008ed618897e16eec3066ee66ab30483c97f4dfd27efa10a149a0f97f4dfd27fb850284f5fd313f850e7f466a72a681fe94066a33b48e398d7ca6e355628322988ae1de81297d1c08a10682b5506c6b65069a290f0cc120f05f4367d8609355c1fe66a8da235599d97c1c26a37383ce3048e89602cb322f757fb06487315fdc7aa1cb57f37d09f461509f055f8d7f229b97e25fe97ef38e8ed65f9c2564f357e360289ea35c97e24f38ed6153a57a2af97ee5fd88ba1ca9f9a03287668a057e36028ea235c89ce093a4ba56097e63e7a35e5f8669330583c5459c9da459635f85ba35e3965c4b08181029675a0b9a48ec271256336828609584d63258448a328f88a198bc9c698b666f271a66d9a7cc160f3642b2a1a429282c8ca282545b36e9459969cea296947bf27287bd3e9c8be3e9587b61e8e959a6c0ee0015c4b6dd8eb6712669705e912596ce63e96c82a563ec0ca5e2467f19f868663e66936de8ea66dd668f009871e04a88a9658d96250885ba513668b17585ee50a664b992910d2eecbc22ee66870189ab59a0c99e16a667f2a5a22a8a689a68a26677295a3652eecbba2c1650324aa5016aac63a6aa46bb29586b9879c81222b5e07781a1e6508667335ea1e599bca4e24f6493204a49222d633b175a33999ac9f21fc66672f387f121fc9262a4881223a8c9e21f665f2a4881223a8c9e6268c4a310a329944c81294442cb0b28399994c85e21488a5992c2d6118663340390b9913c812238a47d697ca92327a32921fda5e21f473f23a88123278a921daa44e8ca8c4a1cf98998cacb06898a329939cdce93964ef20488ea93b6623795a0060bfa0798b3e2ce251660b1ab9915177e60a4e785de508660b17885f25cd65fb00e8b220a265f72c8828197cd0063df579304697914e5c06a0a545eb17585ea17b939558cc68658c54bf04694bd97bc30a70065eb96e97151edc76622f87b5978cd7687965db45690ae37e64a7177a4a5903da5a2ff90393ffca5e3ff573336a8e169038ace20a9731975c09600b6523273a5218c8c9e28c865d300e828996dc85691e592f044992d797cd7279765b31d28969968ca6a2408ab5966c18a94e654f02a81297b0c72a7b0a3c994be1e2329a50723d8a1a28788a626c8e8992cd47e22f94758f2c8be8f264af0b08dce16964ab062903b2979039929cba625d64338f8a431924c9a229164836e18ba65e5645b29a88e6920a3fd908c8e62ad5f7394a9f7296e637f3658a3a287a4961d28b4221c63772958acf2768acd884c38a2f8604b3b2862120ec97a20e541b17085d617b9419681c6aa6815ec38129ec17e6c72a7b0c9ce296893d724ce7a2915c0b12197b56adc3f604158970f48105501cdce8a2474f2d1874d41cc2aa65050331caa18525bca62193896d209c10e0449405046c11a2099f99408c9f623b8ab1209c24e2094e7b305881d262c8c620d487f8988a4520ed0ae916482709094ae8fc824252d882651c887e0eb824267c94ba52688d64f38c2a20e9042455970a5138c8e528898a3f894a5262d9f252e898a5264c8f235880e92c498b23593ce20e90224458c2a3858daa2788a625088d76194913a96d989632385ae2e6939e1c9a21212682c239a9ec20e6487f090949a23589e2209947229b8a8a08893fe043887e52e8eca878826a5288136513880e1d99c9236b81c2262487f090949a23589e22988daa38586ae21f8e7a528915623d8bb617d9072529483b40c8c2a283a62220e8d5e6ad94a5209e3f20908a6e52688d670294ba3b2a1e2528880e044876622090422099c6338e94a5702c242702942167cceca93d59cf71899ce67c633327d876a23b87f5361c71e361596317885ca658625b23b876a27da506415623b37380f1885ceca03c621312688f632b8d2d878ceca95e507335c970d3d2d0723d261db3b2a3453ffc1923ff616f36b85c2380614f2cc8bd1852ca6298c611335c8e5d831c68619f99450b1c2c60e7590329d8d9519dc67e19d9901812d04a416602b267a2a57f2cade3d85f9b046a11208882467055f7307299357dbe13e14f9fd169bda6e7f1a0f61469f41718d9ce35e9c11133c4ce0ba59eb2c08afe1c8a259623caea2bd8bd13f5c0ce2358ba63f555932739591209ca8a07e8e1e209550b0258129046c11a718950a67a4743004874101cc0726235f6b0628da17cac7521d385fe0168b3a0ea550b0908a6e54d951a3b5a3f295e89ce2968abe535950a22e872a20381121d988824108bb6974893d))) (q (q (ReplayFast.packedGroup 6 0x9cca76a12ba4163a7a76e09095a63ed98663bf95822a598268aaa32e26a984a76384ee80f676f65799b19dae7164f3a7671a58e9e1c36763096a721250cd7e064a47216d8941905c6969d88ec23ae93ce90598dd9d8d8ce1a5a7164f3a417127a4159d7c1ce4f3675b1ca8fa580fc2aa80f675724c892628d99d99cec05206c487f29c887d9ccd8de3ae98cd80fc4c61a2a03d9cbc8f291f67234f893ee3ae93e9939d3c607093552bccaf22f746971a5a72e183558f017821d1a5e7324f3a7222a78696560958e939a7399d3cfde9ca64e79cc93ce9c88a9e1a59582563a4e68cba751939cea293998e63f7824256a64e73a8a4128cba74d563d3ea4fb8ea24f9a4124fc46979c8a7324f38e9e104958e4fa93c24fb8ea24f993f29958fde28093ca4d58ca618f869604da1167b1558f9ce958e8cb82423a795b25678ea256aa4e656d674b28799719d1c8ba9c6558f9c8a7324f3a73a8cb811621d84129cb8efe3a781369d2a74665c8a1e9d48242561958e56a80c618fa34603b9d9d9d4c24256c674f09095b59d2ce9e09aa747090a74356d8ea256c673b090a32e56b672b09095ad9c8ce9e93f8dce3a38a429caa7224f8824277c95a59cad8d64fb9df29ca67339cb86b6184672f9cb86024f3a73a8cba7319cde7363aa8eb263a673b9cb86024f3a73a9cfc2564fa673b3af82464fb673763b8ebe63c673356b8ebe56c672f9cb8e9e38e96319cbe72e63498d63af93ce63384ae660672f9c8a7259cac24a56c672709693ed9c8ceba9c7c25a4fa64ff93fa71e6368ea2635671f3ae8eae63c64ff634a4fe63a671b29b8abd9c5cec23af98d19c4ce3a004670f2cc8cd6316670b8a08135132d91a64e8ec265341f321584c9035cb3a921403707c803603544cf26f85921336373019a3720415acf4298c81212c31a2da87aa2c79ace402404701188499c1c09a0385ad30c08b6a0229ad15c5c7d20394b2b1ea833200e8b221cb90164368f6a4318b2a2eb8bb22b48d7630b475701987565c5a3095fed0ba43197fa3c680d59c0cb6a3ca5df70159df59bfc78603966fb09594f59bdcede92d657f111a54d930cb2e1cca43f93082858f6c04e0395a8f09594356a2d42e26f488b1d988ca222483f203883d6a1cd7236aa3d93c8cf220595a77025a3d5689ce9e38e587b189a43d578d5e261e56272788d7295f54631ca87b5302d6266898256518481f302881d699ce3a365a159684c5ae1c156274a19626090946165be6a23b496321c3528751892860969a754a1d2868d79a125189a8627a8fde53e9a8e6a2996e9778ea23f18a5e62c9a655fdcb165fd4f2b3ca82b51ceca721ce8871924ca9229ea491966c1263a68a3a29088b626d823d904cece88e638302a84520b75c0f6da8eba6db559335e85e2564594b9749c0d5c4cdae9664fe724b84f5281e27a8e0483b11e9949187ce1e35d864a17584c636b861e281a5ce3f1913625ea411187cdae187971220e8fe5970e5c24f3847e5dc66f39749605703dc0e582526b4979269974e5d25bd8d7e5b365d335d8d7a5b45a6b69a92ad703cd7257e59cf07f91c689459936d3872a6c658079209bd94c7d9926dd9b4e35f999d1e0c7c602887812cacb2a974526b4c7926a35f93455ffd9ce70f99ee35f9c0d5f8cd2212e55835ff93be601825609093ce5f895815d3c26a0f0974e3a260f78509ff20bea0717dbc11a64957f35fc8df637aa1a95fce1c637ba1ad43dd7f243d9f6d7edc5427ed45171459fd1147c51e14285367ee451f7f1851e83d47bf1ca87bd9bbc0520e189859bac41e32066e70178175908ca6a90866e33b5854d9b7ced618866db9b099d9383c4c6383a3999b5c36a03a66d336b9165938e4e23a666bf3128b059aec4522e1a2b11d6cb3a1d65aff20a87a21cb453f010853e6bf40b3267858e02c63bb9aea6bd6bfcb226bf40b71fba3b902cc0b60ba80b226f5aff0f89afe7cee2be0a353234c892be4cc8ebe4cb5c731f79759648d92271c993e3af991571ccec23ae991d648d9526508ec6648452371c8289144c5129b4a6d6150850e7ce45139b685127fb85227ee451314485467ef66db7c09f0a1459f119b5e6d27cd851e7d766d3152853e146a1099b3ceae551658b9b3a63a3a8a5899b3c25257dc25a57d5f4f9b380420129f4d9b3df0a0119fd97f0c59277657d71fb80ed1f8c7e22f857af2ca854a01082895e9cb1a0a2575b2ce8bdd43ec9f62ac4f374ec9fc25ee82565dd8a6e3cd97a65f1906f3b5a5793cdcf369b397893cdd3b209597767f097ba09095763f797d68cb975636e81be2a189e603287669b4906641b8f36456975a5eb90fa5d1575b4ec82565dd824255da32e5d59fc25ee8fde5f592068d78e3a5d68e9e8e666d34ec82565dd9fc25ee891e5eb8e3a3b597c59b3dfc25eea3f25f15fc309693b17cfced62b041cf09581cd05cc1720665c17705936a09494a97c5e6ce7cf9f161449fc17cfc53e1439f3d9b3dff27d8851a84366cb) (ReplayFast.packedGroup 6 0x462530f461825e461930b09591a14c1c0e21fd530327ca2a54bfcd724ae52d339aa6468b2518746192c1397ce5e400a39d461c6164b492fe4618a6e2a3801e24a802667399e9461c24246152ff4a592bd4b8c71a1c792e14b4d2964b492bd4b8c9f6241a6654b4ceca461801e00992d209091c692d899a26780f204c823d4b4c24267352b711781314a5c25a46152878cb928549ec9c6907525b09691b548fdfd248f9fb6147523f7f4852e147521b3898e1e4d351fb04c8239464c1be928a399459c71a1c8909729e8871382ce32369ca8e29b820694042a30a892b60959191364c72a7944d7b274864a3ff483339488310a8d30e4c28d7a4c08eba0a88d9216b90964bf8d7247e818a382a53a4c48da638c91663a351fb36485ae425930a4bf8d7a4c082a2081821e29e92e247493129939305474cd722958eba2769731425cd7a4c082a28a99192267824a88791d1364d3062bf86fe12784aa0f14d7b0a8930a1c68b022ba8a6e53f8da24c4818a3648daa3a8a2ca4bfa53a16b930625dced61c142a349692960a892fe2c08aea35e927a364930a1c6a2ca4c089da4c3863e35d8eba99d8a56452914242590ae2a988ba25d91fa178919147ed30a3aea3ce8569312459cece4c149774c2871a1c785ae180897647e8b9a2e9a66a4b44d7b671930a16e8dae1c6a2ca4c091664c342a300a8b0213d92964c2801e2bd8aea009893635ea392610927a16e84c683e801247e82ea0a8a0427ef82aa0bd827248fa08a1239219610d2964c3863e387930a2738afe4648ffe3a893064c4a4120f3583f0e099a528aca3228a89bd60ecbee2c88c328af9a9560ccc026a6581f0449931606d6f20449bf1322d9461999ae9321cc862b48c8956cd5b26829c3519ac66a6bd55b36e89b7e3ae9b65567ca6a2ac4c473138c45565cb121ea8045562e15613fa11d516c3ea77d507b0de90794fbca6e41b522f77b92170529d9d484dcce04c48831d9872a20387b68e3888115dc76615d87b5234cea2234515f35fa62d44cd1323ab8eba65651336558ea6654504b3a89a853fcc2662db8ff13f4ddbe0c29f7936ee59e0f18afa13c4a831a48dba2a0a3993d2d15e412a3c9170c5be17093e937ad13244f80e12a2ca462118105168ca8a6149a4e1684a8b4fb8a8a9d44a833f48a8132ececa94b4a8b60c93ee5f9a72663598ea4fb81be48b822e3f798f21e6a35e61c4a8306f84c678545a38cb95b1138cdc613885a11ecc90617d42cf1ec82ce4f44a0b049a3dd0b3c2ce5f949ff11399891ecc2ce8fc93ce09593e50b3c2ce1ec8fde8eb822e8cb89fe62a983e4f5921662b81be8d7985e1e6981d27fc7b28fc98e28cb8fde08b8a6230298de48994fa4f985ca8d789ea61a8fc660a47b31eca3f256a47b38eb82422a7822e4f5811a4fa42cf0b393d113bc8f67cf42cf627921208b82425658fde8cba35e628983a61681be1e6981908bc2ce08b84ee4fc8ea24fb44ef09082ce08ba7423a784ee1a5ca6e8e285f3267a20d0b3c22e9cd98de13b8e9e153989e13b8a9e3a786962a293ce9c895829b798aa08b98ee23585f2267a21e61b8e2629ba32e95e984e51698b508bc22e4f3825608b93ce4fa8ebe4fb422f27f82ce13b8fde2a78cba37a822e32a958204d87b23d28cba27f822e32a84ee3f782ce3a7854e37a8a9e56081361eca11631b86962329eb609089023378e3a4f7a4fe7ae47b313b8696567935623281160329eb676689025c1422f32e8dea1ec89fe13b8fde3a78a0208b95b2567958a4d58a821d98dae06f89e213b8e9e38ea6de568959a2478d72419904e7e6422f3a78a0277287b232e8dea27884ee3f78f4a04482424f193ca9398dae282822d3d2c2424f64cbb32e89fd37ac4ee3f78e9e27f854e56582424f44cbb329a5052a2e04e56b49ff13b8fde53095a90b3c2ce1ecc4ee9d393e917cccba13b42cf13b8e9e92d89fe3d287b213b8696266899e4f985ca17c8c0a3bf997292b85a638b82ce33349ff3d284ee3f787b256a8dea37d8e9e38ea7661a58cc22a28c0a3739972287a38a2af84b62678896169835e36589fd2a2c7b22a24f4b1ec8e9e2808c0a2a2c5ca4f947b39d984ee3a784ae3bf8e3a153a6de2a28df637a85c63d28a028789852611983a60f87b26104f4b9d984ae3bf8a8a17184ee3f78e9e33e8abe9d2a0992a2c4ee9b78e9e1538a9e127958212b8efe3f795ae62798aa033810e2358a8a33e8ca604d80ee7684a8b13b8e9e38e98c62478fde56b8a8a63aa6de6f198aa7728a02878986e6138f4a62d609b82693c5941c4ee3a7a1e3941a1e11ecca621ec609b090a09993fd3ee4fa93d24f593da3919ec166ed9ba98f609b56ba5264d5604f09093e91ecc9ca1ca88be1d987b17f3c43e0ef43070c1a09a81382f67f3430793f9f9e0c19f8193fc2fa0c7a03113bc4ee93f6723127870d9c5c252905c25a4d557f78af828513bc4ee9c997f580fc93636557f713b98d53edc03e5fd44ef9c8a7629c593ce)) (q (ReplayFast.packedGroup 5 0x49747634c08a4a46c82a2007a32e09691b6465917e2958dae1d8918e2308ace16b919a1bf476346d876206288ce7cb51c70969181470c99e88751bf097929539fcc761a08e7d369e31a8a24a4b46c8eba03c92aa46c8eae3ae934e3a7995d25dd1b225d80f247082a2476916a4798a563ae89da2338aa642490ae36999c646f818a7cb8a4a4754da73ae8a7636951bf47691e63ae916a1c6896a369d1d68d491bd292c206479872224aa2a629d89922918e3247a8daa2924977479a2b646c897647180f247091d635c8a5e3af8da638c91ea36a91de9489116400875e46f51df17591bd25dc0f247091b28ad8a6e4758da253f91e6273818a47a8daa3a8a3ea47785ae25d51e348e872a48d51cf0329461472ce322a5872224a820693351b303c92a646c870f8ad820629b802a67640f303c870e46cd32e09691b11c3c0f246c80f21c391e146ecd724c545f33a892f903cc0f20a88b022bd8aea00985f208891ba4728a6e47ea2b63b5a6de2af8d8e04b88ba9b184aa1d08bde47351d312a8105473d1ce474a34a2e9a36e35ca0e20529ef5474c24246551cf47c91fe47d962648251cb77985f146ee2fa17c51874b68ba648049ff4c68d724cf45f327f85f203c91e645a825a476a6de473916a1c6801e2c08aea00991fa8ad91ca03991d6363872a0328d72793514f09691d9292d81646f49ff17c80f20a880261c389fe127813266249ff519a32e07f8a9a185892a67a921a2928a7629ea6421bf870a16b8e9e27f8daa453928a4cc92f61a49af9453d14e4a093161a49a85453d14e1a4927e4749275453cdaa6a1914e23092e527fd34e4a3933646e92fa4c98dae17288c235ca3751c3c0f207f8a9a185892a29b861b3f799e917cc0f2185892a17c8a8e29b91de3f7918517cd1de03c802617ca2a6662861a00492e21bf461b03c93068aa89ba8cb861a3a5997627f860e1c3461b2ba8af62f59306888a2aa185802a2c0a32e13e871a00780263a780e205f89164599b924c3a1d6846861a863530f68ca4814c1e32e4c1860e03c8eda1c1530717ca2a603c8eda0048026662870e4b8c49604c51a74699e5d397cd7239751fb1c6801e1c7802627d92e22419305469c59e948518707f99e903cc0f2461825646940f346182a2009930e4c480f204b8eca2c08aea8ad8d8e09591b646c919645a8ebe35c81127be40f33b2802692d899a26780f247e531329b8b021858afe38fa6a6095824e45a51e309091e1462c256) (ReplayFast.packedGroup 4 0x43bc9ce99c4ef39a380f11aecea61ae45eb37490ed177c5ea1774e771a19a051cdc04a1cd488b39da33e22242d70b585a536fc6d63bc427f2c6804236f827d46eca7a29da3092c2cb2e2c28285117c45e6ae51b32c8a1fd468d1a246c9f9e0c3a00546cc3020bda0d5468e07a80c83267e042332a68a4626a8231465cb226a5483f231883d463c48a25482b105dc1fe01a81c62a6823226781b205d8a762ba871a940a49688251875b196e235c96dd460d6765998d7259c516f2b9a3d13a1ccc296649773308126578a59a3a1a4e11c3c70e3ae8eae4d3470f4cc8ea24cd42a346e933103cc2a203c9de5186c11a4ba40f31c382a203c824246042a346c80f245b918227a82a24a7897607f8a6e186929217b9df24aaa2b649c8ebe4a68dae8d0a3e945fc92a67a461b25d80f20a8916e4a78a6e07f8a9a24a861945bc2a225d91b21c391a24cca32e88792822678dae172a2a64c5916e062a53a3a78ea2657933545bc9762c08da22879701292cd7251a48c306c8da11d8cea24b342a325d91be03c91c6887899e8a9a3de3e78762009813200780e62a791b20a88af62ba88c2125849e111848e2f7916e4618916233829e98848c358c86fd1d8d1b21d89302))))) (q (q (ReplayFast.packedGroup 3 0x37e8c1a2e691f689691e145dd24609691754a5d2c211e92494a4cd06260528f22580aa4ad50e32c38b5e438a4462eb528b33e961d02cc9ba02c461f3af861d4a0c03e6034b0b0128b0920fca6220f527f012a4c149ecdce5d352772c79afd49cc5ba9b4525f29492791cdcb2e1cd523b2fda70d2c9c3925f540472c9804548dcea2910521b35287c13bcc7223bc48a328b88a141ec05641e5203100a1c9103c40e45e51fb87380f147de36203c51f3114a2b22bb9a9947acea290a51e785b9e05477c9ce8b34a7329ca5b1475c9ea60551c73afa33907bcea207b51bf3afa5cd) (ReplayFast.packedGroup 1 0x395cd727e64c1b03c871e1c8924a23d88a631b8cba4958aea17d924e494924236a8ea238592362738d7229791564568bb640090ae24f8e56)) (ReplayFast.packedGroup 0 0x306cc1a45d515729589da76c9235)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(3,31590016667),(4,28504847017),(13,4758338403678032390),(17,22280832846357),(27,121509),(28,28507736741),(29,14311925762056),(44,4151137043749097111),(45,4439755275991592073),(53,31326310597),(59,52514953),(60,105667),(61,15143297181332),(70,8812358572575),(71,25952604724),(78,29976239749),(90,14311925769224),(92,9714466960714244),(93,43335317),(95,15969947823752),(96,8636282449259699),(97,12252775786643),(99,28639313556),(101,27829026458),(103,12675254495530024),(104,64346803),(113,81555),(114,26086289028),(115,23126901292),(117,567737355584182770225186),(118,12528190827145),(123,2292234987869616190),(124,31327619716),(130,33603544223),(132,13356717902980),(139,45154860),(140,17209450118810),(141,12874479392927),(142,41757838),(143,21381065870),(154,34426681015),(159,970294069371837893141),(160,10280715588489253),(161,20075359784997),(162,10280715587439108),(163,10280715588487684),(168,7895894081202784),(171,10347922430381574),(172,10351222040580135),(173,10351220965264902),(174,10351428197436934),(175,10351222040579590),(177,4185544952321740935),(178,4187480712204341924),(179,30244114476),(180,1690909387534948654120),(181,8671254477102742),(182,199463),(193,3753480931387678761),(213,10351841726713381),(233,61167781),(234,2143972110662565974692),(240,33737497772),(252,16868546287793),(259,62214309),(279,32122162831),(306,8459668279591470),(307,1050361397559950229449862),(308,62740647),(309,16868545252520),(310,28642218644),(312,16723979890326),(314,9024754726586562),(315,16591649611457),(324,16791486146613),(325,4401999414872533555),(327,6486178573613109),(328,1025597568283200200196),(334,16789579000341),(335,4546426507119125),(339,34423030473),(340,2843054472614098266644),(343,15417622183993),(349,285751209015147019488996360),(350,16524545202376),(351,30097326111),(357,25818386487),(358,24744125606),(359,195449),(360,45152300),(368,11828489121324),(375,25813905977),(378,15898807721622),(380,4582848250959426124),(381,59091664),(383,27432946341),(390,4042416295539687455),(391,2256061597810978357),(392,34423030477),(406,62737039),(407,25012299413),(410,4584114269460921887),(413,4041640791935057439),(415,8948796440209439),(421,67224223),(428,7894097972984344),(430,13378805574976060),(434,48324673),(438,208749),(439,8317831791017020),(440,8598479468276289),(442,8598475693653052),(451,17484863046265),(459,11406618723912196),(460,11406619797654020),(461,22276404709925),(462,8318177032639689),(463,4348767320328992410),(464,17620690885289),(467,16315023724741),(468,14595962014340),(469,16798207543956),(470,16040144767620),(471,6849948454386434613),(472,4582531385452196416),(479,2217886738614036568218),(480,15833585258121),(484,4620674626440224943),(486,2310319747458951702),(492,32405564105),(493,5911824375046506504),(495,1071787896534285455880),(496,64349417),(499,1097520264104008523780740),(501,16383207117454),(504,16524004139688),(510,15970888681608),(513,25168269068846),(518,16799417866388),(519,32132143307),(521,14179574231055),(524,1568980704744424811825213),(525,11687544483519044),(526,16516059791921),(527,22831664241197),(528,62223532),(530,3842321375841801),(536,22280833894933),(543,4348978564537349786),(544,813190783305485917192),(545,8987161402103962),(546,1182883749945193304590),(547,8811240487490714),(552,16453804856975),(553,16383207118022),(554,14321487285390),(555,16383207117966),(556,16383207115918),(557,16383071587470),(560,15146788136068),(564,2292234984099442741),(584,4583551325958077983),(591,11970670340647492),(592,4403895599917593),(593,11970670340647444),(594,4088820295309897),(596,156455),(598,32805067465),(599,29046966420),(600,16659698002580),(601,16796599290004),(602,16797136160916),(603,6849983639559897645),(604,8811378329097365),(605,17551295594138),(607,8811377389573274),(608,32274487473),(609,22586135172),(610,22827235056196),(631,30120391252),(638,30115183736),(639,16521179755125),(640,34426707127),(641,25923503821353),(642,27832180383),(643,7516516383606217261),(644,6271416099695135),(650,17281662946454),(658,2292234987059063352),(668,7508381876430980),(671,185125),(672,4512334934207001),(674,2309849960703845282948),(681,12393708111573072),(684,17622442815696),(685,30256771280),(686,34418833609),(687,34418833616),(688,34418831568),(689,25028546304044),(691,1182775522677467684920),(693,17692776288423),(694,7011619336587609122),(700,16730165448872),(706,2678969353654309),(713,31329710729),(714,2111526947930786313),(735,17487962428086),(736,8213862748890262),(740,7296520127323780),(743,16383071558791),(748,24755145314344),(749,213845),(750,8531210907521730),(758,8636695169306792),(760,32273436840),(761,17692233142440),(764,59089097),(766,4620674970575816908),(767,196437),(769,1155104911853104697926),(770,63007798),(774,51207214),(775,17477328719903),(777,4330926565714339917),(782,13796678494083112),(785,8531211309384877),(792,32274487468),(794,196477),(796,125675),(801,25168269057070),(802,2346778278894571127359),(803,22962928652831),(806,17626474858690),(807,16592452820682),(812,8988677133934274),(814,34288812751),(815,8988677133927599),(849,6768202503454263),(853,29578851999),(862,2310249450926533145),(864,8812409389685402),(865,27030004868),(866,32677140652),(868,2364718857424806908424),(869,125652),(870,64345812),(872,57767572),(873,34288006815),(878,6592007924429970),(879,5480923567212484648),(882,17626474072258),(889,12803060560921),(890,1163753714160276422348937),(895,2364937141269246810697),(897,13237654558633497),(898,34284603067),(899,605636477998175472085530),(910,67224277),(917,11971292707461705),(918,26267918565943),(919,310076433066993405409667644),(920,8945712131785240),(921,34426698399),(922,30254925972),(925,6768205724679711),(926,54106315),(927,6886012573481468463),(928,55918228),(929,17556538482335),(930,17626477227246),(931,34426713334),(932,34426713326),(933,34426711278),(934,34291182830),(956,27968494750),(957,24472800911),(958,203559),(959,23129511976),(960,5912387943879447048),(961,221977),(962,32932193941),(963,3479087575113048270856),(964,8458015786717726),(965,6795584262119384086),(966,207625),(968,29216527621128),(969,221969),(970,1108699751950153960966),(971,204565),(972,59857061),(973,44101672),(974,6147102886848636936),(975,215833),(976,193305),(977,16524545476653),(978,26334344288841),(979,4620181354263436969),(980,55932564),(981,2292234982623837237),(983,201509),(984,64343780),(988,5480920266797766696),(990,5318793986412412462),(992,217897),(993,213805),(994,217901),(999,49114783),(1000,215893),(1001,1660426326808758280),(1002,64343764),(1003,605636533941257971198484),(1004,213813),(1005,22279223282185),(1006,2310249382204698132),(1007,17626474831519),(1008,25005965882),(1009,605618015212231006646325),(1010,215863),(1011,26083671686),(1012,2996169743511343652),(1013,4263160532193812),(1014,204601),(1015,34284602015),(1016,2256064555841002057),(1017,28368791186),(1018,7188482623814680),(1019,204605),(1020,7335878853892539431),(1021,16036111404687),(1022,121530),(1023,1182847719083229604377),(1024,213885),(1025,208751),(1026,20217631100425),(1027,201541),(1028,203589),(1029,207685),(1030,208709),(1032,17622442811081),(1033,215881),(1034,32946901716),(1036,4402417356131045948),(1037,217933),(1038,23381431069204),(1039,211791),(1042,2292234984105475128),(1044,4617535428354661929),(1045,15973171958408),(1047,219989),(1048,32125832847),(1049,7444104811786046486),(1050,7498148007314492438),(1051,16591650660033),(1052,4041355880981877287),(1053,9024756335609007),(1054,32931924617),(1055,7083676930625537058),(1056,9024753651254447),(1057,208745),(1061,16245767640260),(1062,25952345769),(1064,295536211217073629822477334),(1065,199535),(1066,7155734524663464994),(1067,215929),(1068,2292234641039718455),(1071,203625),(1072,64313509),(1074,201581),(1076,8174891275718697),(1079,156453),(1080,2237698385012348968),(1083,13238136261078581),(1084,17555867407561),(1085,8597653223927861),(1086,17622442811593),(1087,51730597),(1088,5588935808879710742),(1089,61437105),(1090,62236869),(1091,4151347050742374042),(1094,1155123526658519496760),(1095,34418830032),(1097,28497488530),(1099,4439367835568378503),(1100,17478134841902),(1102,605636534121101682309176),(1103,15147331818117),(1107,15419376679961),(1108,16040145817797),(1109,2310320030672798288),(1111,11971289486223892),(1112,32939022533),(1113,31730014915),(1115,32677941928),(1118,31854776485),(1119,8952115813512346),(1120,7472302259470366),(1121,7895889114087454),(1122,26894700609),(1123,941938772593326706727),(1124,605635974511324186832409),(1125,10281332988987913),(1126,53568132),(1127,15421642156063),(1128,4186670920545378345),(1129,605618015212230605567544),(1130,28506649177),(1131,4406369501080095),(1132,10281332988987908),(1134,30659676804),(1135,6849877880154915381),(1136,56981151),(1137,6777820216993808949),(1138,34279360187),(1139,5911824787632853529),(1140,16588824994436),(1141,6777926045398493721),(1143,1182775522678407211540),(1145,6780178051370102839),(1146,153009814998457154985993873951766),(1147,16796194261652),(1148,23129575055),(1149,31734471363),(1150,34288804035),(1152,61170341),(1156,14183638325391),(1157,9776435061256),(1158,64875241),(1163,12113722505224),(1164,10383794401466408),(1165,26267918594670),(1166,32140284588),(1167,8597655107168818),(1174,51181665),(1175,4511584128113225),(1176,7887904620439597),(1177,8495405234754184),(1178,55674485),(1179,16520106039405),(1180,4406374602403381),(1181,11407237869474308),(1182,17626459626668),(1183,2960444330364965),(1184,1894190812849786377),(1185,32262929974),(1186,8424486197093007),(1187,32132910735),(1188,31870785713),(1189,16518897294385),(1204,15490522110117),(1207,4583130353959238725),(1215,3825926647516031552),(1218,30115938369),(1223,28504549952),(1224,30115987585),(1252,14388855378564),(1253,23129574037),(1254,12529525097017),(1261,22581104671),(1267,25814925356),(1275,32405561025),(1277,57753236),(1278,26079992964),(1281,34288006839),(1282,59063956),(1286,47743545),(1291,26079997572),(1297,6849983638758520891),(1298,50937476),(1300,8354456611933320),(1301,1182883750152165175352),(1302,30648126089),(1305,34288796336),(1306,2292234987870138424),(1307,62941215),(1327,1885175287147858509336),(1328,32257366047),(1329,4349084185837261448),(1342,17487007117943),(1343,17553723327163),(1346,23395376777),(1351,2310108438563416601),(1362,3138039863450818351687),(1376,11980299590700),(1378,2365441125656799771189),(1379,57750661),(1380,1182775521026579378708),(1381,11407790846519817),(1383,17622441763021),(1388,17484862259838),(1400,17626474061454),(1405,8947705533743646),(1412,8949636802314815),(1414,34284602040),(1415,8460703375923343),(1417,2256062974621686345),(1418,24469106742),(1420,55669430),(1427,62995508),(1472,33617966751),(1473,53565577),(1474,13449243309403679),(1475,6128983214411520585),(1476,2688657583737434167),(1477,14388847512708),(1478,15421658409025),(1479,3470297994296363876917),(1480,66940575),(1486,4512129530722882739),(1488,8458015777018420),(1490,59853357),(1494,16042560686760),(1503,31319215759),(1505,8458015755743753),(1508,2069716193338273583135),(1513,10281059184822788),(1515,20081801185813),(1527,151333),(1528,9056771813760172),(1529,25814915097),(1530,65631922),(1531,8494924189161497),(1532,9023997977327673),(1533,25091881586725),(1534,1705439627506012945386500),(1535,63023221),(1536,1182874106877835327127194),(1537,8458294962213452),(1538,16317849112744),(1540,16524814698668),(1542,8953350875315215),(1543,4582917176171183631),(1548,31854775951),(1550,2237698376816675337),(1551,61164169),(1566,7826077127374515),(1567,2365440418530687476269),(1568,34410421929),(1569,8813096587072666),(1570,55391380),(1571,32273436867),(1572,13449243309407287),(1573,53545005),(1574,8495681052187332),(1580,55936159),(1597,23801711241),(1598,7048435406483977),(1599,17624997150333),(1600,125661),(1604,3717733458185305615),(1608,15418978271790),(1611,7259954494324239),(1613,8670639898832007),(1618,14589767248414),(1623,34426680991),(1624,13218598912057),(1625,32805857988),(1627,17553716243632),(1630,23932512403),(1632,50684033),(1634,81550),(1636,3826102568693828160),(1642,49102483),(1643,25949459073),(1644,7893140329486361),(1646,8635318493599909),(1647,8600202433871508),(1648,620110290868098563024445583),(1650,12393708110520397),(1652,13449243308357151),(1653,2273370874297187904661),(1654,29583553682),(1656,2364504165696546040368),(1657,4041816653405641758),(1660,17555872118447),(1661,25952611380),(1666,17480550772833),(1668,67207737),(1669,30113610810),(1670,32125833383),(1671,32936923333),(1673,59091585),(1674,25817575481),(1676,16522772804173),(1677,16241461853229),(1678,6203733590430247),(1679,4758337232893643780),(1682,62743212),(1684,31326309001),(1685,31328406153),(1686,26267918594622),(1687,583809385710567435652396698),(1689,9022685866682424),(1690,3826243866034473536),(1691,6486178581737525),(1692,62740623),(1693,44113545),(1698,2272956331817467199108),(1699,30089970228),(1700,10316525698324524),(1701,10280714513697289),(1702,31452122767),(1706,3465317336850131501),(1707,2346201817042747686455),(1709,53561988),(1711,30108892200),(1714,27690344073),(1715,13694362858331182),(1716,1895035234691074575),(1717,8459659811551353),(1718,10351427123695119),(1724,10351839440555526),(1728,20218434833935),(1764,16520376848465),(1766,12674015933009960),(1767,14584800111128),(1774,5299826304731077671),(1792,10351839440555529),(1794,8459665037886001),(1795,16518478086720),(1797,30115183640),(1810,27563746478),(1811,523249332865300922278940713),(1812,10386268703705604),(1816,9022686928863256),(1817,211839),(1818,8953353283631169),(1820,16042559885449),(1828,4511425704498927770),(1832,4583550082975330344),(1834,8178122433841193),(1836,16247773284397),(1841,8212346883627145),(1843,53565575),(1845,9022547363430445),(1846,12530342776457),(1849,4041356228758388782),(1854,8212343651896452),(1856,2310319753499799065),(1859,8952246255810600),(1874,12814753958238252),(1879,4403828864796645421),(1886,12530342776463),(1889,1200663916316393339105302),(1891,4006810749039628455),(1898,15418974074944),(1906,34426707131),(1907,12668992315049),(1910,31320526473),(1912,62217388),(1913,58820127),(1916,48053914),(1917,15691842407049),(1922,1958964517782580133918),(1935,3681492463885779519),(1937,188265),(1943,3507191623387966636603),(1944,16455825723560),(1952,15691170269833),(1956,31317904009),(1960,34156178102),(1961,6147422235541944380),(1964,32529540757),(1968,2183831177381321289),(1977,16036111405223),(1978,16524002021513),(1985,17626474049198),(1989,9019453372170293),(1992,4402421487757457456),(1994,3826243866300866729),(1995,4406374609231892),(1996,7857544456337449),(1998,12849174750972420),(2000,48589876),(2001,10351221367918095),(2003,13491067975685),(2009,9023447024861229),(2010,57767445),(2011,2069716404444506119199),(2012,4439367628213546645),(2032,17005032066697),(2034,125671),(2035,25010985103),(2036,8597655107201077),(2046,17487018132088),(2056,9023990740877365),(2058,55936663),(2063,125525),(2066,34288812749),(2067,23116929055),(2083,7258854982958095),(2087,29963083279),(2096,63029406),(2097,4583550490847247903),(2098,32271055902),(2109,4618171372370163753),(2111,8531211577296047),(2116,3507191623460580272700),(2120,24206461151824),(2130,13378874284209709),(2131,16524545215688),(2162,31319218341),(2164,8811378329097375),(2166,17555872135369),(2169,16383207119502),(2175,10280714513697284),(2176,32528492181),(2177,31586339477),(2178,16797136956100),(2179,81558),(2180,16523999670961),(2181,17556547420847),(2182,16524545476781),(2183,49102486),(2185,41756302),(2186,15285306875052),(2187,62747822),(2188,14113569836164),(2189,34418825929),(2190,17626474835631),(2191,15489718391438),(2192,15489719176334),(2193,27836912270),(2194,16524545479340),(2195,181077),(2196,26078940292),(2197,14177430941711),(2198,4187377981426866377),(2199,32936921749),(2200,17279518606523),(2201,65887404),(2202,16524812852398),(2203,16935246204054),(2204,16452052139151),(2205,217929),(2206,193353),(2207,16510019230313),(2208,8388202044415134),(2209,5216648635369992),(2210,34290130107),(2211,63530651),(2212,8953348988664441),(2213,32943220915),(2214,62741676),(2215,64344755),(2216,185137),(2217,56732355),(2218,66928278),(2219,53310636),(2221,59091651),(2222,203557),(2224,26486067365),(2225,31453436047),(2226,32808217284),(2228,29173575334),(2229,6903987312525075478),(2230,31854774916),(2231,31317905573),(2232,45174949),(2233,46485157),(2234,60644524),(2235,11980318527109),(2236,8386479889666702),(2237,16860746438821),(2239,16524813650088),(2240,64311461),(2241,31316855428),(2242,15696548432516),(2243,44124717),(2244,10313425657288744),(2245,8283612747764890),(2246,64845471),(2247,32931145365),(2248,13238136257932841),(2249,32931145362),(2250,1107159247668909791868570),(2251,93855),(2252,15489718126728),(2253,58029746),(2257,17624591612105),(2259,6849983638758520373),(2261,17556679805122),(2262,61436973),(2263,30249940639),(2265,6849983639429609013),(2266,8988949989127855),(2268,4511425704496552090),(2270,16593392079502),(2271,33752981709),(2272,24471752335),(2273,8953355324478158),(2274,34418833624),(2277,6837815472627332),(2278,26268053304887),(2280,10281058111080964),(2281,8458294292183661),(2282,6795940444041689148),(2283,59087561),(2284,8953353283631737),(2285,195405),(2286,17487018164353),(2287,11757088459230222),(2288,8670227180917398),(2289,17005043355816),(2290,22967089928777),(2293,44110470),(2294,52499078),(2295,49102478),(2296,55650951),(2297,3026854291336740506632),(2299,128660),(2300,63292105),(2301,67224265),(2302,59093200),(2303,16383207119558),(2304,16863704746628),(2305,32939020485),(2306,4512023976665494671),(2307,4477021452532756),(2308,17555863727791),(2309,11840981850142),(2310,17479216198263),(2312,30255718093),(2313,8495816872352361),(2315,11757088458445326),(2316,28506663561),(2317,25140472974),(2318,13449243308651070),(2319,22343102517285),(2322,1025761566907089049640),(2323,31998188233),(2324,2236405611061233683650),(2325,2180830838716248724680),(2326,32002907853),(2327,34426711227),(2328,26881102468),(2329,34291178679),(2330,26895258246),(2331,8389854532038313),(2332,23381421615641),(2333,46485129),(2334,28507738309),(2335,16383207118025),(2337,30655221957),(2338,21238940184),(2339,16589230019247),(2340,8812476094559374),(2341,65923812),(2342,16864779538629),(2343,6903672856501586966),(2345,6777925769837701673),(2346,23384653361749),(2348,3718015760085578776),(2349,67224280),(2350,2292234983700726331),(2351,16313948932740),(2353,11441799867419140),(2354,4401291452862454313),(2356,66942642),(2357,4186143707004490404),(2358,6777926182836940856),(2359,4620674970305546434),(2362,16384415342282),(2363,17555867409094),(2364,34290362002),(2365,17626474837679),(2366,17624583204521),(2368,17209723291290),(2370,16657541588652),(2371,27429527172),(2372,16589230792334),(2373,4620181425272742063),(2374,13483184410630670),(2375,8388132652801695),(2376,6777926045398510136),(2378,55939717),(2380,24469094966),(2381,26887656070),(2382,2310249386641485844),(2383,26887659145),(2384,1996074744839839223940),(2385,31602348200),(2386,16518485671961),(2387,23397743759),(2388,32262667328),(2389,25009670788),(2390,21238968345),(2391,7261196016713753),(2392,25811286080),(2393,2310319755110411801),(2394,41480244),(2395,41482360),(2396,121518),(2397,1182883712488643258900),(2398,17624591612111),(2399,23800396943),(2400,62995580),(2401,15414401744921),(2402,17484853346937),(2403,17475986585625),(2404,13769706606656),(2405,41482292),(2408,32405565645),(2409,4041640796380525119),(2410,6795940444041697372),(2411,33199580821),(2413,28509049029),(2414,28639308422),(2415,58801272),(2416,16518489395249),(2417,2292234985306615861),(2418,23395376773),(2420,14589766167070),(2421,13351211831940),(2422,6904026559683809368),(2423,32260026937),(2424,6777926045390630453),(2425,30106239028),(2426,16796193490054),(2427,10351839844781577),(2428,188199),(2429,10281334063779877),(2430,10281334062729737),(2431,62212740),(2432,4331844943832257678),(2433,64349349),(2434,2069500231590309035551),(2435,62976031),(2436,62995576),(2437,15417631883318),(2438,32271055968),(2439,34423014063),(2441,27400366111),(2442,27421874228),(2444,185157),(2445,62964276),(2446,17484853345376),(2447,32928516740),(2448,30120407641),(2450,1126029653132766202377358),(2452,16387099433670),(2453,17555863729847),(2454,8671741968487078),(2455,2226803125832959751834),(2456,4401292079525026345),(2459,23380216818244),(2462,8176542962242212),(2463,17553043578028),(2464,16934164587686),(2465,104613),(2466,14035033555513),(2468,53304492),(2469,28501166741),(2470,7332116822007816),(2471,53310638),(2472,34284612289),(2473,33612203679),(2474,65893548),(2475,17626460674207),(2476,2256065244646371381),(2477,8947705533481502),(2478,31316856463),(2479,4367980190951381698),(2480,27694540431),(2481,53577388),(2482,4618591518413066812),(2483,8945711997829656),(2485,8211725042388100),(2486,7755158083155087),(2487,32405560001),(2488,32405557953),(2489,50937493),(2490,6597182617747481127),(2491,12736898866825),(2492,14589766986270),(2493,17487018438848),(2494,17482160576577),(2495,18423023689),(2496,2165429058339360262),(2497,22588232324),(2498,8388201365978255),(2500,17622435721897),(2501,23126917676),(2502,67224272),(2503,23116956204),(2506,11840987879449),(2507,16593392080073),(2510,28493292681),(2511,23116939820),(2513,67224145),(2517,112851),(2518,1660426739395105288),(2519,25814973484)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31393,get4 s31393 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31393 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ed966e5bc96ee5ba964a92e96c97edc11a6da824654c595b0529ee13c4e1ae03b8f126ae9959601d80686b5f9b9869f8286e898282f8c6238e87428fda47a15e80ee86b9e3a3c498069b2833e5e2c11a5e25f8338ea3f691ea18a30987420fb80ee7d7e0be7cec15678e4c277cf8c261ca9f3a6eb5f3f53a82425a75f3b30a8c261ca82cd7cac3ce9a7a315374cdd270a58cf2c3a701374cdd263345ab16aa1717c4cc1238f4e5f36a8e163975e0b782965d773d7723029dce64659b766da2ad374cc2a6f342d737482d5624c6a66245efb54d8c2a53a5ef735f9b9e54f5ebb7f985028415eb76db8c2a6cc494b30a89497a9c4765ed581f043981d797c0ca031975d440c0ca7954fcb4568fca4405a0f1a686a66834a07281a4a5794ced638e5e4f045880d791c8f617d55bb365a1c519fc67e583868256e5c138319c125b942930a483a961ce1c261c9ee1785c2b697c8c7d781df2a8545db33af9c29768d4e221c5d9b03280ce4ee5d771a08f55469ca5e469483b20e9b696b4cb6e9ba594b652a6f1641e2b68d745cf1ad85cd638cb0e75251573ae91555feca5e6b44a17285a755412c9ce41240b326a80b149dc71e6414a2700e98e100fc03e49d41f301981f1228ca2622851a73af91a558fc0425fe4c8b58f8c896b4cebe79756272c69ad122fc8be5894fff2748ffd564c1925645d632d7a449187c6621875cfb3749cf9361cd862005cfb26c8dc69145c9f21e996b10c92f53d2d0fe4b44e7f31d8f4a39f480f2039c9d641caea2c0990541dc71e1c88e2513ac4ea41d45d31749969727c8be90b5c6b1158cd137ac92637a5c1b03b9e39259c746259488327288be2205c171bba125704c6821a195cd6fcc67a19b9a0d641c9221c8a51e03c563f1a0866e641563b58e872a58f585b29a98596f2c8e68ff5bc77a989456f0dc6a3b08eaa70b503f1d988be40fa3bd67ed6de3b096f50eacade2f183a91b1e1721b1a1413a1ce8607180f267e4e873a1812626e82396eee45e26ea4356e8c8462168a4516cd43616c945d6e5e4b251e4cbf33080f232f4cb332c81356dfe09282885628095b2b31d88c69469235567e45e266959d309cc267045ac32358005690e60224459b728e8a3e18b569709093dd538cc429af509b14a85469364e2722d80f1383c01242641fb1a781fa3898e0d4b9d2e66f0825a53852e74b99b963b49b2a09594e14b9db963a79b7e5a592e66f2a32e8d794e269099b66b0580338c980166dca8266d5b976df86965a55b7f09094e16bfc0121bf4e0f18f8e0d600c20e2a6a45e6009dc96bee43e1cd5af7018a3056aede3a7fc833286b45cf17985de17485ce4ec599f1779a29179c5de50f85e66675a8703c8a929404dd77bf85467eb4d4b3528dd52bccae62bc4b132c48de23ca5a4f1c7872222980f1682c37e8b75a0722999ff69c8cae9a488a94a6ca5a4a6492332b80f283f45ab67f8922573869a5b944e713985a9680c0568b659ff248964567ee3964fe4c9f2048c9d67ac0560d3829566ed9ba8824bdf2e08bdd673c3528b759c70158295669c0ca55759778fd890d65cce3a06c595b0468f355cad72a55b86ae5f05957236979555fe32e6af4c1f307957d64cc4a21834dfb3b78abd275d09242b908e2ed89d699b87aa37e592f2398a6a2af58f32978e163aa85ee36a8d728eaa5215d3dc165d3825a09096695d3c25670545c35d385c2613580326998015d5ceee7725753116809622581314e6d7524e7939a4ec57535d5975217297755d5c5be4e697553a3ce9a33d8e8d63adb96044968d638cb1a0cca1fd420dbd63aa9bd1333c0f2333908233158d793a8ab5277c9de99089c6274952562dd2724fa44eb38a8e2e32f84e962acd7696f58a378d9e3a3919e2d617dc2630291ae5b64a2b6179ddd076c1da28a45b716d8551627c602935588b2c38bee2ea9e4631f4f2b0228b6a1068f29617d85e8185873418a071617c3327de4fe724c8fe5616c8e6204a455614cb227ce8c35610c4520ef58178eb8ed9603db726db8ea26da570f107970d494ceb249457d77279d7624e9d615d3c5ee17093c5518c30e51857471059bb95cccb5e2c4833a37b8ba95c3cb6e0ac55b398c8bad449c92624c9125518cb6a7d153132c683024c4533728d98894c9c78603b53132da8bad4a7c41e97b453b4a7853a6829b5d4a0c7aa4a0530f35f8d766315307013809e0da9cf94c0c7ea94d492b013892a24ca5d5223c98e22352fb0bf92f72db9b024b8e5f232052b73488919179c5e65d14ccb2b78ae233252ab2379b8525fc92625f52a700981294a7d5b214e8eae3a89b614a6c9ca5c3525771092533aa9c3d493ca1a229524b4928eb23aa99f9492da023af99fd43dc72a706489f2a489a22278a4514ed5b23ad8eb23aa9c3114bd0f614b853a7c285367d7451f6c7872a6d44517145851e7f4524727888d148fc02204a4517145923d14bd0f614e852614b9f11490c28646ca17d478c79e2c25177043992d) (ReplayFast.packedGroup 6 0xf480360bc9aba0bf832a81ca1422e1843a0efa22a0b885828cd403786e9ff202c83d2692a1c22c89e3a2a780361e1807e867919a01780667d8a18a021a1ae05f9b9a58f807a0209ee281ca20e95f4087692a1c2347891221d808612d84ba0e28705021cbee104843e10e9ee24bea07101fc3d222e807e0519ee101fda4a8b1843e305a47e484403786e9a4a8708bee2c8803a0988a9e7539d5600da19e466891a242805e0198d1e21d9f62862a1ae1c591be1ea8b5e42d90ba58f8ada4298f5e403807e0218c7a97e97ae1cc8db2388851a27190a100dda4a43680d686e88ba20a803e5e09b864068d263c7919a00d805e7d840b37fc8a9e0a3a19e02c905212f40b37fc9e3a7549d5a0bc9aba0bf832a347a0728508912246977e2e187e202c876a26f859245b9d8e2df844a57844bf862a19e2c89e3a2a782863da8f6e3c6908646f891a1e1919a03e805e3bf9f6200da1ae6e6a1c24a284bd00dc35e0e2a072850808200d51bf3478cfa86ba1c21ea9b990a3c28e436e18a414c066466428f7fc8b2278e803a1e8882a00f8b0a40582f26ae82fe0ca90da3daa0728509d4a0a38b868708cee1129ee616084d68084fbf29d8d9d3c4c3d243f44072d2840677d4c630f498f52ddccde58748931e7872d1a6c3d2318457b2d1a485035c7ae1e8a1ae035a189108cc0231742bb15882b9105c41615e84220818a6e16cd58e94344231058a6e10885bd12fc13e7b8442315e841610884be0fba0be29ba3461a644bf16c8c6286e926e22484be970a0bd224e35e7e045b30eb85b212da0be1a7c70a97045b30fba0be8fd8699108c41615e869e22485b22dd849a82f8c8a4f38f1286e83ba5c18c66126945211484213c4c3da7fc80629434c2723d812d224c5b229b85bf7549d5a88a45b329ba34616c85be38e8742309469f105857a224988216f85b21a7497738c9c91224c4162248976322e7121c4497715e841616c9991224c57a10585b229b89762dd88922dd857a105897616c8c2738ea47a5b5a1892ddc57a16f841525dc5b28fd84a238ea47a8628c62309a1b9224d02204d810e7b8467338c8e9291788922668ab116fc5b216f45d352f936d16fe3f658e45b3470a4b5105c41615e8f9e16c459f16791bd16cc5be16c87061c284ae18345b316c9b5e68894aa172a03116fc41615e8f9e10585be17485b316ca031174db5a16fcf128cb870664c870916cc5b216f85d1024cb7602482b5105c57a199974e9878415108e0be7b8814278e804e943441719ca0be10584227ef847a25d4423573847a59a441719c8bfa82f95ce11d956e93e95ce82fa1721088416109987119cc672127974d19cc67212b84aa2fe95a655b95fe4df82720319ff26719e3925dd926046993d19ddc0a6d6467385c867219d826a704a60a6d9467719d9fbd19cd5ce59a9c1219c826a58846672fe96d915ec57a1a586651a2c15682f466715ea32e25d868a1998c8a683a171399c14a82f4c8b9878c8925dc57a199868a8cb89761c2897612a83bd1a2c57a8cb857a1998fbe15e8666399868a414a0be1b4a171414ce661a2998a503825641484a60ef50535179d7a41493a91a2d9166a79a221a2a171399c1fe399821e1c2805e4745aeb0f484bd5e4e6ca86b466715e869670d857a5e486666d69ade70b866e85c5a830959521683dbf26ba86626a04c8b6a79a2252a9b662a0999525de1723229bd66839915199d79207f89766d69ade1999939503d916095940d70dc9128679bce2319be96f5daea6a0868a65157933c485ab0fb870915ec57a16a979152fd4be53459a752680ce4e75913644936e0339351644c0c6669410f6f5810e6445bd7598811656f59f76f5811a70d57935d3a3f238ea47a862963a5b5e07a782563b38ea47a862824e570c2568014667199a1711a6c14a0559ee294f9e3916ad9f615e85aa29ba57a1a6a61e7cf469b8fda4b627ba47a8628a6e2afa57a5b5963a98781367b8814a82f84ae34780ee85ca1ae9b2869a57045ab67d857a16a849e82f816205281568679ee278e8096013812e23ca4613cdd7923cd59f715ea08a67d5f3f04d9ee2090a2567cf608b32e8a6e92d899a2afa21604d9ee2052a0be33e8e9567dc57a2fe937e5b896465a696de29889ea82296221728dae8508fc667d608b280a41232995ce5ac81360459ee181ec242810563b58e9641810d49e04694b180cc60a8505f3f500811a50556d75aa96d61ca968d601c00e2914d7f35fa1c515edf3e664980615e96d9601d9927cf857a2fe4f133188dd286e4bfb2fe811a96f4bfb09094e515ece3a8fda4b62669f8286e8c6215e8bfa60187422d28f11601cc6215e874260160074dc937a1ca936d7f4d68a1ca96d17efdb2e0469b5d664d9927edc24e09593817e6c2564dc59935d3869f38e99928fda47a1a759936a88e3a8fda47a862811a6645aa3090949d1a7de0a862466b6a8869e19a9b716a8d66e5bc866e592469f1a1869e6a85f3f7e6a61a38e9f3e)) (q (ReplayFast.packedGroup 6 0x86b98e243590120ab832a78e837251683ea2d48b56871a18a21893967d8432b0aba1c200d882263890d640490ce0b68fb6862832a81c900a10ba1710cac07a0d184028b042af870803620898e2435a2ba7fc8a2678e90be43382da0aba0720c093126c082861e19ee2862809691a42af7fc8a2678ea47601e429f0fb83c5023c08e4808079023e1ba870807a00d808e78e9ff22c88bee2089d5275683ee29ea22a104843e10e9ee281c8b6e084a19e752887a6b390cd084c38e3479ee9023dff28708b2201e83ee023a0720bf9a963bf8f5a0e282da850835685c408f01e83ee00d835e10e8efe0ef9ee60caa1421609c4901ec03682f9f5e023841a867807a08480562d282ae86b83fe0f4829e0bc834e81c842221aa189108cb6a2c5879e2eb90b60b6946269c9ee10ffc2120239f5e103837a16f42af0ab821301e841a867808e00d9ff2084a1ae0ff83d21349a7221aa57281c9ee286284121e796250ffdff282f821286b8326106a19e02380362088421084dff2023807a08483d248e421300d9f5e023807a82f821281c82f63358b7a208886a8628b0a1e1a14d084ccd62de8b322fd836a798845e8918ccd01ec41a867808e7d78036693807a0f49a020f4a1c282f88227569ff221aa18a0128b2e084a1ae0c980b71e780b61cb421321b88523fe8c0295c804e2cc83fe1188096084a32a8928bbe26143ff2cca5720279dda06683fd01ec07a0239f5e015a5fd01ec41a867808e82f80362089ff201ea1ae0c9842321a91e2862407b7fc841a867a0be01e84490ffc04e3fe8212992407b82f808e7d7842281c82f60ff8efe0e48079108c41a693808e7d780367549d5a0da9dda2e18b32013a53e07287ca1fb8bd626f8c423718bb9106c422023419b0daa6b9023c08e867a0be066841a054865a7b8441b133808e34ea19e82fa1ba86b819a7d7a1c26938bee10683d267aa0720c3841e01f9ee2158837a1a74563850805682f80961c4802e85c86c61588c0a77384de955441b86ea1c22fb808e133a19e82fa1ae7d7819a00d882210698e243390a6164a0720c39ad22329d61164c0560d38985023c4ce0669f5e00da1ba86b8b0e82f80562089d52756885a215a18a02385920f484d269ca29a303a0727b883ca0c394623ca82063dd8a8a4038e3618a859a41e837a4e5a1c62189f61166e17281ca10e15aa14216697f23028b52248459382f859281c830e0fd85be0de8efd16fc3f601e408f862a1ba86ba0be0159d4e755a1c234a859281c808e0f485be19e837a0a5467b870a0be81c841e86b830e0158462850a0be7549d5a025871285c86c64b08562894802e3029dce2a284de9aa408f107830e0998b5e2fb87162c39d6263887a61e390ce43586da0b690a62b690be3e6970e0ad8c7e36d8e222ea848a19e808e927a439164c056027834e038458f0f48295133c19a0abd83e7d7419b82f82ae06644bf0bd83da2c89d4a10790ce43582da8ae9af200091b1106c44a86742af86ea0be7fc83da2c89f5e00d8822215a18a01282ae86b832646c9afa3db89361b690862b18c3e2ea8d7256e42af7fc804a86ea0be0f68b222e6930681c82f646c8b0a6be8f5a3db89ca0b686da752a1c222e80be7539d565d49ee2106808a7d180920ab8b721ee901e419856e85c44232178035105e6ca3ed80b798c9b9901ee0be1b187024f34037105803602d80790e9cb1a2da931242d90ba0b68f5e0ad831f000a1fd02dc04e0ff810501ec06e01e407f21e92f501edff202da1ae2c69aba01fa19e78e807a102831e1fe8066041431f1eb828e15e8ce2862a1c22d78bae42e900e2368fb502dd29201e407f01e8d12260407b01b9e3a82f807a78ea0be7fc832200e8a9e01fa1ae2c680b61e1831e289828a0f481069b1a5723008842006805e0819f627c585325eba142871a3262d08d52160858a317910e248a6590c7cb1a0c88f6e42181426e69ee22dda1c102ddff22c69e3a82f83222468cde870857a862a6ca6e690b642e82da3d7828605083d27b898324a7a07101fdff282f8b32340807e0f4842101fc1f28628b2e2a783226a58f5a0b681427b88b76870929e81c845295c403700d807e013919901fc03602d807d035e70603a87c61f984cd02dc04e6ad407f82f80367549d5a7fc807e0bc831e0c982f6850a1ae81c809e7769fc216380b694d407f86ea0be7fc8036105807e03583a5112c1527b843a782f819b058a19d05bc82a2c240d71e183da2c89d4e75588ba1f487ea862a1ae012828649f8f663db89c68488f2e1b6908642290922eb8bb242b8ad22d88b6630c90667cba522078816e14c819901fe1ba82f9ff20f6807e86780d634e828f23692a9035da52862882a2378b0901fca9e246890a86e804e82f9ff221d80d601f8e667b840d70f69a5233aa18a87082862fb8f5a4299ad281c809e9b540b3051a19d00de68600d40870f483a501fd9c2246403778e841600d868901ec15e86740377fc9e3a86e9d5275680b2) (ReplayFast.packedGroup 6 0x82ca0b62fb85fa0f49cee73d868a158873329ea229158e0b22fb8452158a0251a2c68a82a46c71648423040822d105c5be10585be00d8032040842208b45bf00d8032211885a05588227e5a0b282d8bee17e85be101469f1c78e2516fc3d282c8bee73b9cf609d85be80945fb2c89a92465444b112835516fc56288a42776109a9a0b7820e8c5403f2c89d4900cc03600f827600c44230f685f900cc0327e5a0b682c8b2200ea0ae041805e0199f1e82987aa6e690ba3d7900e5eb873280fa0b900cc22e34a859210883567f99fe22c3810600c805e0199f0a7f687aa6e690b642e82da403929e56587320ab9fee24d8d9a6a6442308b83da86884222c683da00e810601780667d6a17e1ea9b9a42e963e3d7900e02097a61cc82ae14c8936120846e47c845284d801264642df114a54d09dc03600f83d20559f9682ca0b682b8b2260e91963918f6e82e90866e687861ea9a1e829408f8cb82dd00fc0360238d3209d803e08b9cb216fa0aa82c9cee82d8bee158a22a29b8aa237445bf00d808e09d803e16f85fb057a19116fc03608b83da105c15e7f7403f34c83d2105a0aa7e5a0b282d91962fb8b2260e8b6e3d68f6a3db8e4642990161b6a0ba00f9d4a2cda0a6019a30a44788da2318c7a3a89c25105c5be4a78f763d7815e7f79196864427700d808e34c841682a9f9682ca02617e83d209d868917ee0b682a919660e8f663da8e463f6901682e803e2cda0a6019a30a897911e7c785fa1a2c1467a745fb9ae84523fd83661569f068249bc28ec853217e4417023841619ec15e0509ecd16fc15e86544170238416057a05d105c45202a8ff68cb8129023c0360238156105822e82ca0b62fb9cee73d85620efa22a7728a6e166c70a14e459386c83da7fa45632db84127008f7a68d44cf2db92e2700445f898a6a9108c1427b5441707c83d20559f96829a0b282d803a4908b221c58bee3db8ff21b68d3e1f084190cacf763df82da43290063e382d330c8c7e3aa8489023c036023822e0ab82761018356112822d09dc0aa09d42af0ab9f7909dd8421148ef63e78129023c08e09d841610883d200d8b860b49f9682ca0b660e8e46135a0b90b4cb860f481427a284d60ca42770b48275101c13e7a742d30b481567e542d3023840607c83d200e92423db86da00d8b860d9845202a8ff604c9f061c082d28298b2e1068b368ee88ee2f442d30f48036084845e0b4a135117d83a84e82d31bb9b6d084e29220e408f00d821208b845e7e59fe67fa9f7a2e1808e47c9e8a10a82d268d8e7215842d32e19ee60b9a2ee5c9802230a82d1023df960238355117c036084822e0ab84ce47c845d158c10600582ea88e97da30a979d112c14211244cf00d822e023845f04f844b7a783da7b542af80983da819408f0d984523bd808e484421308484160ab442380981427a643ff0a190de36f42af0ff83d20ab8035106e0b282da0ba2fb8e4630c432b7b5832a3919edd0abc1f20ab82863d78f9204f9e9e7b68dbe7b144179ae8405084c212101c156809421308482750ffdf960d5c1427a2432b7b6983a7b542af82981427b2427704f81567a742130d9803611480aa3fd80b304c808f7c188f61c0853901ec15a867403700d807a01fc442303829d00dc07a00da1c201f82121019e3a023a1ae02ca0720c68b5e78e882221aa18a9b28b1656c8fb5084c07e00d9ff2023a1ae02ca072217886a084a19e86290161e790c64c442132c68822217886a867a18a012889102cc07e01e843a95c408f01e807e341808e300a249023c07e102807901fe1c201e8036023807e0f498f60f4a1ba2fb88227549d5a7fc82622c88a7a88a841210f843a7b8a0720228b6e02ca1ae0c0a7020ab9af28628f761c590ca403907e30b8736358893656e40b37fc804e29e83d27549d5a88a843a81c8b6e10f9ee2022a1721048b222fb88227539d560e380b209da0f60848b269c1a19e2e0887a32090ea4398efa40490ca0af8c2e15b857215a832a71ca1890cac2621c587361cb907e2728d661e28e1a42840b30228b222fb88226bc8f7602c82ae86240b34038b6e0988716012873641f83fe148407f02383d2870807e78ea1ba2fb807a00d88228b9a07202ca1ae2c3831a0ca82af7549d5a0ab40b3872807901fde3a02383d2870a1ba2fb807a00d88227549d5a7fc8b2202ca0720bf807e86b832a0abc8560aba19e7279ee101fe1c22db82fe86e808e00e8b220f48bee00d83567b884321489b023dd8416862885601fa19d105d00e86e8b220988bee20887161cd907e0ffc93635b8d3e40aa1c50d5c07a00d9d52756843e8b1a6922bb8afa2bf82ae0d5838a12d8d1e29e9da10d5dd5a75482ae10fa6920d590950abc43e0ab435710f8d1e1c184b902ce1ba0239ff22c89e3a0f4a1c201e80362089d52756843a02ca1ae6ae82ae0cade3a105a18902cc08e0f4807a10e83c62bb8ae25df835e7b88bd634780b10abc86688a408f870a1ba01e8036208808e))) (q (q (ReplayFast.packedGroup 6 0xc800a77b8096013a0b282d9f962c8971682982863db908691887861fa9b9a82b400b00c80360239a4e34c800a0b4831e164841672e9fde1088199105c31e164803600c808e34c800a0b49a4e0f69d3210584230f4804e0258a7a8949a3639c86d60ff9b7271197ce107cc8a8ec9c410ffddca221431f00d842200242d30c78421002c03600c800a0f485bd002c08e002803d066c1527a2403f0589fdd002c0360238032002803e066a1960549ed9066c03600c808e002803e06684160588b221f2a05e7b38b6e02282d20a191b285d804269483fd066c03e066841786481527b5419b0669a5201381622c8809e8639ece10a848a84b8362038419b013819a105841e10a9ed20849ec9107cb221b685f9105cb22863a1767b38b5e0a1842a0b4419b027836a038403f0138d32693878a025803e86ca196066a06a05ba182694a1a60ca87861f683a6104950a04c942e91fa3c28c6a69d0cac04e918416f1f4816d066e196114a71a0ca836284e871212f403f0139a4e34c819a00f9a521078416868a0661f483a5107c41e058a05d105cb222fb9a521e980960b491b200080420ff8416109812e21d8c8243a90a63be8f8e6bc8dbe8154427049a6e66e49f1a7d587860e9441710599290ffe18e8179f529c0a25e378a19900fc03e09fc162864403f00f827e816841e0ff44179c6841509fcb220a1882a158a05d066cd32693a71a13284269c6845206683620caa161066c2de9c6819a02587121f986ee2d7804e9b9a1260399f4a1e1853209f46ef84c86ee2a89b591f9e18e84b86c737d86ee6da44cb114972e20184c912fc6ee6cc88da6d6400b0238032789800a0549d9d002c03200d808e7899e2e78c800a777822e69382de02a8fcd105c8da64e432b6559ea65cb42131e7816d002cb222fb82622db841e12f82d220a91b20a09e22000800a0109af276b8f7689790ca41f9e3635a8c31023c03602386c600d808e00c82121f99dbe0ca9cb20f49cba1cc84127f988567f68b1e1c58bee72f9cb62168846208827668d9f7a39c84160998b6e31f9fe243a90e66228efa42a90ca37c8dda378970e0248c2e15a856e20bce4242847e772c83d221688460f69d3278b804e1cc87e61a784624c1809e34aa25268d8a8a39c86d69aa8e326dc97ce201c3621c047e772c83d20f69d32013885685f885a211882209d82ae105a1a21f387d31e1a4611f3cb2e012872e98c9311105c04e10547bb23fa461084c036108808d00fc03e43390d60b6a2ba0a191b2816800202cc41e6bc408f084808e0529ed9023c03600c821278c804e164822e7fa808e81aa4621e187ea1f4a1a686087ba4c4408f02c808d084c03600c821216fc22e041804e0c7ddbe0f69e2d084c2120c7832b0529e890c7c2127f98bee0f480360ca808e7de8b6e1079fd639c8dbe0c78c7d0cac0320849dbe03e841634a431f4018f99084c3d200d8032084831e34a832a1d087ca1e98b220b485bd1f2c41e10a9e9916fc28648585be1f4a47a38e89191e9cb5e2dba0610cac3d20c7832a1d0c14a7b5448b2d78df61bb8baa8a884890cac0fa0f48b220ca84121b6828616f939248546db3d782d23e48b5e36fa1650cacb2203e83d20ca828646c80421b6842a7679eca79f809e1f4871a96ea4791b6d72e16f92160d887cd0cacbee3d68f6e42986da4218c320ca842a7b48b5e6e68baa1e18ea2243887631e432b3d78f925cb82d21228b5e1bb9e2a0d8a1310c7c1f20c7832a1d09ed685f878f6c097de0a147431078b6e07c8b220b485fb0a185bf0529ec90cae05a7a6828610a8f5e3e486f6122431f07c930678882863d78f9236f9e1d084c3d200d80320849e2e0ca85be819841e85a8e7236f8f963e3a2ba3be90a66bc88060c745bf0f484520b793068688b1a1e38a6e086891a7d687861f480426e68a7e490432b00c9e2e02583d200d8d2a02c81f24c0a06685f8392107828684d8f5e1bb8c39084c03600c80fa0f48bee2c885fa023821210483fe1c985be2db82d246c80020ca9af10ffcb220ff42130238b2203e83d20848a7629b821a24687861e987ca107972e1d084c91f2e06216f87c76e687bb29f82851e9cb2207c87ea7d39dde49085632db841e0b4421302380fa158821216f841e5cb839e1e3950916fe05a77787d291842132c88bee1e283d20a18f5a3db8f5e0b690a61b68f9200f8c3220b8e4616f9ce2777950a07f82127ca408f11482de02a878e2878a7629b808e1d0a3ba7c18e8a2e382ed1e3c1fe087870a4a5a6e51e2c92a7164213600870a08445fb00d803234a80b215843ff0ff8b6e0b4828646ca15e0008dbe2549af10b4cbee3d68f6e3d790a61b68f920b443ff81683fe815456307c80fa0f485fa0a185623db86da00f45fb1059e21158cb222fb83d20a1882e3d68f6e3d782da42986da3e48c32391856216fcb6e107970e12290b231f456303e9dde105c7ea91840b334a845202aa6ba3fd836602c403300d803216f84162089f96) (ReplayFast.packedGroup 6 0x2dea26a0f3820638c8a9619c988691744bf00f848b112803511ccb3e8bf444b1c2841510aca9a6a2423f50b823d00fc00a00d803e10a8caa1c2810208b862211b992110ac03e00d870a1888539106d8fe8279c850eac1fe676403f9a1803d0e0e27207f8a6e9b6437f11683ae08b844a16f403f00d803e00242b3081897500fc70a00f416f962a5bd054c67a05b403f0ac861200f8a6e8d182b203b8a8e303815232a8ca60f3881e09a8e320819a1a29180324e69d11054c03e29ba34638e82b203b8c6e07c8d3a02488f60df8d5e05497625da975e5dd9ec25d9437f29b837e14b8516085817a0ea437f49297350acc03e29b8c0e0ac8caa32983ce2078e32081888e8e242b300f838200f82b20bc8a6e8d181f234e88f60df839e013a462039970600883d210a88f60df881e07c82f229b8a8e182855a1068a460818e3a88b84121bd931e86aa06e2da918d10add267379c822c49d45106ca6e29083ab38e99d90dfcc0e2e29c690acca6e8d1a67a07cccea9c6403f303932214e8caa0f3992200f82b207c4353657974d00fc35211c803d0d4c47610642b314e8c0e32a83ce14e826a18241f309a8caa0ea8c99002c48a07c8036002835282b82b20df43ff89fa0ba0e0e4b627b8d950dfe0b289fa30282e42b382ba0b20df8c8a0ac84150dfe0b20b982b389fa0ba2d482b298143370cd84be7098ec270f4353122837e0d4a3f62f8435307c800a0d4a0260e09dee0df8c8a0bc8a6e122a0b282d8bee00d83fe39b84150ffc08273b9cf608484120fda2290dfc1f2122800a00d9af60df871282486f20cd43a70ff83a5109cd9682e441f00f841b5db803e5de8eba5dd42132db9e1507cc03600281f2122821210a434b01881020a542131c2841e88d84260d280ee084434b0d2837a10791f688d842629e84168e2841a1bd8b526c594ae6db80ca09d44270df8be288d842510ac71207c8036002848a10a44bf3b19db110ac42a12f8102105856a2d58b524b497fe86aa13e37d8a0268a456b105842a12fa236040822e132a5c229e8e3a8e286f6266841a6db94ae6c58e8a0d380ca38a8d8e09d45632698a323a244bf04084be08b44cb12092c112fc4820cd448b07c800a34a842b2cf81023cc44278ee8a0218144238f880e1084c33e1848211107c6f60cd441b265899a2e5a4dd105d80e49492563af9c450ffd0823b08eb66f943a76ce9b3e3a99b2d0a1c28654f436b8fd80ed0d5d7fe365a1aa1b1a13d0cfd7ca5dc8ebe5f143377039b590cac30e777431f44c994673999410b9dffa8ec9ad671142b39258dc23a2403f00f97ba3b097d10abdd46746893a7264287398952509dde2e3919e35084c21278a833684c42130cf833a78341f39a18009067c15648541531b59c1500fcebe3b197bd002c00a0bc803e08481f2067a02668ea0ae054a0aa0bc9a76098c14e7a7415373b9cf6040815107cc03e07ca0aa34c82125c183d2013a0b282d8bee7e58b220989cee73d800a0bc819e8099a3a0be8b6e82ba0926948b269c1a0a62e08716012882a6148c3643390d62b690121cd872e35b87862f6a0b907cc21200f800a0bc819e8099a3a07ca0ad067c19e084c03e77b803e7e5800a0bfa0260cca0ae0bca6ba10141531cc93020258461023c3da868403f00282f2023821209d9f7a68e9fe200f9e8a07c81527f7403f025930200f4277067808d084c00a0bc83260bd819a0679e9a81881f2054a05d07cc7ea03b40d7027804e035419f027800a0bca3d5066c04e0bc898505bdd9e0549e25024c09276f833e7f840930c9832278a408f02380920d59dbd024c08e0028322485408f00280320bc84520b7a38202a82e60748aee88783cd00ccfd20c882f6777400b00d8032002a0b282d9dee2fb808e0f497060248d3282a816e7a7a1e621e9c9e5e882ae0d8a0921c09a361b39b4505bc09234c9a4e0f49706013a0b282d9f962c88bee73b9cf60258a7a1cca25210484520ff9a368098e722db8c7e5f39c4643a90be3be82b26df841e0e4a2922eaa0ad024c3d25c18822013a0b282d9cee73d8856211885a1cca0a6104816e0249e9e1a784624c1809e82b802e8949a368898b5e0ff8e72711981a62288e68ec40937e5804a1c584120f4a0b22c88bee0989cee73d9cea73c82768099a362db8e7231f90ea439a2ba3be901242a90ca0a280920ac872e1cd8c2e15a856e15c89ca35b882d05bc04e34a93061ee8461023c00a00d803277b822e0238d3282a810282ca0b62fb9f9605b9e9e727a026066a0ae694836a829882a5e5419b82ca0b62c88b5e084a0a606690ba0679b9a82e8786687419b82c8b223d790ca46c841a010a25e7c7416f0138b2205ba0a6694832a82b87864389b9a39190ba82e8f5e89791b20109f1d023c0320029dee013a0b282d8bee7e5819a0239e9e07c8d2a82b8286027a02610c92f60e982d321d878624342872c89716039a0a61e187c507cc1f24c1a0a61e3a025066cb22208885630d97f6829408f)) (q (ReplayFast.packedGroup 6 0xc09d91121d8f259f447322b89962868ab5115c0c603394d1112d8fa4ec4447766978d108ca5e35c89ce44e40370028035075cd4207542fb04e82f90b9cade0b944070539d9d0b9caee319403f76f9dae1469e01002c2e6002840600f8caa95c44070cd82e601f87090bee18e78987aa85d42e7002803e7728ff900fc2e6166800a300803d014c05210842f70bda02668ea0ad00cc2fa00ca025024c0927e59dee0cca0ad054c1521a29ded067d22e0678405106cb0e0228df610ca7010e0c15a86443532de889689a433f2c9a7062e043277439ca23ae8ea25f0421339c842e08442fb00c84727e5428701f82850bbc2524e042b3354a28e08740af77282e5002c35202b8102002803601f82e60a1ddca0bb40af0a1800a00d82e602b83520a584a201f82750a5c3ee12d428700280360b980ae0d4848e9b184ea2b8807e77283c902bc00a0cd8035002c0ae002828623f83520be849e12b810229e803613483c69a483be47c8ae22be873a7728d8e0c7841a88a9d3e720843674540af002828623f83520be849e00d810229e9a4a0f1a6920ef80ae3498ae22be873a21c9dca36387de0c7841a11282b20519c8288a428700283520be84ae0a5849e04083be0a19c4a16087050a5c35201f83520be84ae00280fe04082960d4800a0be849e12b81020c98d2621580ee208844a0e087327389cc2747833e74a43837379cba7469d260cfc7aa1f3432712784ae34780ee04080fe29e83c69a483be89980ae2fa8872081875a25f9ce27cc9d427489c9e72142fb0d4807e002810200d83520be88fe4598d262f08bce12c84ea14e42fb0d48382126800a04082760c9416f05b833e84c82fa7f8438300281020d484b20e08d2623a80f203f845611193fa5d3445700280ee040838203f84560a581f1115c41e00d438300d800a0408a7a0d48382126853a2a5856288a444b7179c5a1cc438300d83822ce853a8f18e950e0c00a0d48d1e00d8a7a21c8a3a0e044275e080ca4e942b30aca05d04ec13a85e87ae788413b1e787a278a400b002807e04e44030ff9fba1419f090ffc50214c9f350cfc33e05b43c317785ce17694b10cfc3160c09fc504ec13a018800a10081050b8c402018849a0a541f307c8a290adc97e36742878ba82e109dddca0f08e9107cc1f20c0831a76f423745d95d907cdfe278a82fe818416f8189f7a0cba04504ec03600281f20fb919a017804e01982b612b849e8bb813a86ca1a27f99f5a78ba17e81987a60c68b1a1ea808258f8bad04ec00a0fb80360ad849e0ef9dca899a69207c8d26466813a00d9dca002919a019804e08d890a05f816d08dc8b626d816f08e816d04ec2061278066013805e0069cce08b921204a813a23ca32e08d897e8c982863918c2a09da18686a87aa0cf42870a19c3a7019c3296986e90a1c25a9b382850adc3ee0ad853a0d5e4f60bbe6aa3a442b707c919a01383ee733829e12c8aee14e927a0bb860a0e840af9a49fce0d580a602b88a6887813507cc1f27f98d1e864a1b20fb919a733804e78b82b612b849e8bb829e0efa6928198bea0d582fe7279ed50adde2e347a1920ad843e0519ed50e9ca1a08743833a4853907ccd1e0fb919a733804e07c84ae127a2ee0efa69277283560c783a60ac83827b6814678c43a78179dde0519e990e0c42e10c9ec50d5c13204a88a626da21d07cd19a019804e0fb822e07c8d1e0ad841210f843a1268e920e98c2230a86de0d5838220a9fda8609e227b2887a4be438386580067f78e720bf97d90adcd1e693829e2b88dca14e41f307c8e3238b91050ace19610c9ecd07ccc1200fc29e1278539002c1f20d4803e00d800a0ada0b20ac8a6e73b9cf6303856a330838204080fe0f282065678e322a2438329b997682a8ab227d9b910adc1f212242b30ffa0ad07cc00a0ad835207c8d3a23d890200f8caa73b9cf629b82b288b42b70d481f234e8902241803e82ba0b200280360e082b617fa0a638e84263788e4611290f66f842b7104a0b22c39f96115845a38ea47a8099e9e8299a3a2da808a589804a0ad87aa3dd9dee3d797060f4a1fd0e0c8f60e0444b3788e466ed438382c8e3a0e09e9e112a0ba3668faa33441f300281f20d4c0360d4857111cc2fe77b444b3788e4665481166fd435300280360d4870a32a85390d4c70a00283260d4a22d0cfdb826e28eba6e3432714e80350bdc3260bd830e7f843277de8326818403f002803600f833e112837e1c2810203f822e12094ae0908e8659b437f040a2990d5e05e20aa0590cfc4be00f800a00d837e15b85721c284720cf848611d92c264684ea2d58b528b286120d5456f0df870a0cfa5c2121847603e94ae646845600c80e2026a20e952437f9a18c0e15c856e0bc859210484561168cc20df83ca0f4a3f62439b92863a05e7b3a1623dc895251845933228c0e29b83ce20e9802164847a95445936468ebe65345731c2833515bcb7a303870a0cd856a3308cce2f2890e9c6456b29b8c0e) (ReplayFast.packedGroup 6 0xeb80b905dc9ce29240bb02e81ba16b84363e7820e3f7a31a887899e26aa35e6418a6e0fb821e92d8aea2bd801e30681763b58bd6128920a481920e47f904a1a98c0910dc0ba06e81020fb843611d84c34ed957911dca6e081821e06294fe16b8476307824255d954e55884de2dc956a55989ee13b957111dca6e53f93ba4d48a9e4ec86664e9443702e81022a7843613084765bd96d238e8e9e3b586f111dc0ba29b84360408206087818a0908475130c0ba29b94fe10d8102081821e062847696385ae1c28e9e09096f6582a5765a944772a7867a53c953e3a7a3f638e94d63f5951910dc0ba29b820653f821e06e85aa130870a3a78ed62e188ae09095d203185ae11d86fa17d88ba58089ea35d8b96234946a44884363c846fb57e8d96014a5d277f46ab0469401199cea204645ab02e8a6e081821e06294fe06e85ae24d84c21c28d960148e9e16a84de031824265295d611d9dfd16ac2425be83b658344df36a8ea294e44c302e81022a7870a3a78ed61f3434324295410c7e35691740bb2f683ae06e9abe2f280ba29e831e0d08a76137826a16a96de5b996e23a884c116ac31e2f280ba29e82420d0d52654a8c160d044df02e8a7a29d8bca3a7834209084c35b796e25b195fe0edc0c60644343549937e04694e50c7c0ba29e8bca06e831e2fd83ee660431f2f280ba8cd84c20d085aa29d85ae3a786fa0c795ce5b987025b8431f29e8a760c799f61ab8c121aa9a7a4129a610d0c0ba29e8bca0d083b61c243433a78ece19943270c98bf502ecbca06e85ae2e38bb202e83425f0972a5ef97ba137973d0d0cb8e2ec80ba2f285ae25d95ce5b795fe5b996e227a8ea2031847635d88d22e5819251a91225b18c6e31d842e3e096da5ac83422e68ba65a0a37a542926525dc2422e3489b3d08b95137c9ea23440bb08181ba2a58e329348dce5019a8616184de16099da0408da22859f7225fa40a96e897603b889a02e431f64f831e7db44a312890d272aa70644b80e12e3cbca2ec952a4df95262e38c173a78ea209a952d304dbd20469c312fdcf3655b47031c096212f2cbca2f6e32e2ec4bcb0968bc22ec85ae09493864d78bca4e38daa9ac81023fa4bcb99593812f0c2524e243b70ed829d1c0cd9616b87021a98476652a0cd2eeda3253a4bb306e860d2e5cdaa4754b8b36a8e163a88d7296aa5211aac1c21aaa2d65c247030708fca5c244a37369c4d06ec1ba0049a2600481ba27ba2a6128811e180a7128d7996e0408ed60eba61230285ae2e28a9e1c089ea0908b9623486a65744b972a786f12e2ca9e2428b8709096f106ed9ae06e80121a8ca76887a02a35541bb96f860204781ba16b86a22e185ae180811e06e86a209689da4e293624e388d21a983ae4d646a3094811a1a88b892e1d37e5b996e258889ea23486a667946a327a86a298e86ea0409a451a8c11a0409bd106ecb86832a5be0eb811e18085ae0948b8e06e89ea046a4d213081026f499266918dae97886a23c54b8f0468b8b04094e52e1c4a251944f313c85152e0d74267b4b7f95c8871260d5f69ad48072018da5064c5e206447bf26095310f0ca5a1ef43630bc83c1035c36203548a324d9ef5149d41a22844233a884210a1c3ee0a1435311683510ffc5260ff4b0f2c39b9915ec86a15e4b773bf84ae4f34b730459b292dac12603ca395002c00a82f4b673a780092d8cdaa39f4b3b096825e52d4b130959529259c9f22594aef50f94263f894312b6c2425974ad30939f992b1cebe0464aa3095936d272d03e40b491b24694211b3c9ca1b34a7f298859d28ccdaa3f14a2b23da719289c9e603288d68f94a035ba96ee3a896f126fcebe4e2498726195423af9545261ceb23aa953d1f9d6121f9498354d8ea254e40a3028a2411a2ca5e1a2419327a8a5e064495306f89ea07d8f42479467b22d953d136d13e136867a0394193064a4723ce959124acc2a5a7475b1d694ed19ec09a028a26d164e20e026a3d9078c91e297842235c867a1648e5e078913645290664179549246c24257a490f2a19191242d38e04694f522dd38a04694f122bc2425ba48a36589a29224d67217895e921ec24259c467319c9b7920fc24252e483b55682424e7482f6a8965d1f9c7e66ab9a2d1f9ce761f9481f4008591201da728f747e735196151f6d48a1879531155cfb215547cf1c095311f2c24e4e047c709593651eec24e1ebc2564d7478f31d95011e2c25650e475b09196a11c0d38204694e91bdc1fe38c8da608c88a266246f35bb811a6f746ef24085f51bac6aa16e88d11b7c90247d86db3369a4d1b5e14a8ed883d1b3ca5a9d646c723d8599167ce1636a859e471469f09593891a2ca624b9467b2738d722979bc519cd67a0469b3d17ee0424da45db2ad89b649345bf095a489166ca6e883899e2ad4593297a11115cd67215bc24252c456b52e824259e4507095824e4d444eb095824e4e1447311c88b112fc242556448b1229da5123db1a2359b35122dd96)))) (q (q (q (ReplayFast.packedGroup 6 0x613986e250982d170c18e03498ee08b93ea60ba04e56b81fe77c99066138a8261b44ef06382ce27889e64fa41cf073a73d11dc1c62da9989073c0d207385ee11d84ee61d8246081818e10d80d229b85a208b95b63e7821e5c4985513bc476073818e10d80d229b85a209197fa56d914a07f905e92a821d11dc1ce17b818e168843663c86be41241cf06385a210d8a5e27381ce16793c1073d3f2034c18e03493ce0738a6e20181fe5c8821e170818a9cf85a208b843640e8fba3e8983645097f9034c18e29ba6a23f78ed253f80d256182424f040d31a482ce168822e4c38d9611d93ca61b819217880d2699a7123bf418f1bc9866488822e4f885a21be984a63489ea609894235d91ae978869256991160638fb213b46fb4f8a32e66c46f34f886f2636824220195a51bcd8d236a85a260998d208b91d64458bb691c86921a899b1187cd7295944371a481af06ba6a206b86f216893ce5f9935620197224f293c618793c106bc6f206b84365fb98e510dc6f210d95aa794a75d10dc6f206b89ee168822e5fb92269bda35e8cb928661aa5de10d982906bd3564f989ee29981fe968821e06b81051bcc24e4f39e5253046b317d885639a46931bc86b21a498be29b81fe087921e9b946f31a498be1bc98ca487822e4f38a6e0b398c61e189e25a595a28d781fe8cb98624f7821e611a39a06281be1729d024568ba63cf98c23bf81f63b5a6de2dd80121ea9e051bcc69262f86f24f38fde5a595a11bcc5a21bc986209395a25c898c6611861e60846f320186b309395a11a4c25a4f7465f81f82fe79a45bb10f84b516dc3be0f2a6aa32da46515fd0fe66e4443110843e41d452b4e1a40e4de44ff2ee95310ffda6e0ff852a13f9f01130c78e504428f0a384c115dd2a632c445727a8455131c2f2031a699130dba62359bcd12ad9de6ff84da6b7445717888d110acd7616e8fad0ede44e91840bb0fb80ba1bf43277629d6624e9ca507ecdaa35ca5da69641c32368a522b340f72948a4e4b940bb03d81fa0048a7607f81c212a94662a680ba45fa6e608741fb0ed80f711581c202e80f61c084c2180832607e96524e296e258b898213143273b5a71107ec25215f40f707084aa1bc845603d860207085b607e81020c941fb2a79abd03dc1c202e85ae183801204781fa03d842a79496de5b996465888ea210d442b2a786fa68540f729d8ece9a880f615d9646588863e2d9842915dda1618f8b6610aa53107ec576183801207080ba1979e5209081f9197c5ae3f0824a1a4457718380129a8811e02e8252090865d07ed48654b945e1ac94362d981f9115c45695b870211582f2070879a5bf8a8636a87e23a789825b88a6e41ba6e29b7a38a38e96be5a299124e296a627096d23f59fd224781de15d47e336a81c24e2810258296a654796d20969e525b8479b07084aa6608456040825209088b51c0c1c216dc4aa519445716d81c212a8102660870216b879a95a863e11593865b784da3b58e3a5b344570bc8bfa9b88ed60da84551e6d4660bc879a1f886f257f47e318f87e29b88ed60da991278e47e34df969a5b989ea2988a311e6c2f20468bfa3b5836a7d7863e98a44571159e391c0c5ae51986fb09686932a7a5be094935e971938d16dc69207084aa02e810251985b63798ea2090965516dc25a16d86f33b587091a4c1c202e869229b906e9b88ed69b7947e51d9b965238e3a51e87662e98c06520469302e9a1516ddae2591811a6b144c75828a825bf442b131863e84341c3070a32e58c80fa285a20e26789b626ea2a610a43b78cb860d070e612960a0c229b81c218080ba16d83b63a78e3a8e28abe8fd836a5ff8d961f886921bc80c65e146f379b9e3618f8b810edc5b683081c218080ba16b83b69a886921bc824255c46f327b89ea090960235d96f236a8fc6298969e8eba4225a18a065ad469309096490edc0ba070860216d83b609096ca13696010edc24259095e60ed955516de0c229b81c218080ba16d8e9e38ea38a2afa3f650e97fe4eb948a36587e2533863e2e9a1a9199ce3a4de45b78308a9e04087cd154c552096a585154cbc254a44db38785b5070c1c258a81c258c80ba136855295680ba9a88e3a3a78de619996fa2a09f41199ca7602e860e04780f6284455338e8e9e9a8953e523938655081fa7d044db96f81c3302963229d80ba199a6a238e8e9e07081be0909f4203d84da594879a5bf44db7d081be38e8e9e9a889ee36b85ae4758d764458fb2400964a131863e1e685528d9a10a06281ea2989ea278084da5aa41c358c8e3a3a7a6a202e85ae07093664e2938e10d9f41070d63238e8e9e9a88a9e02e81c2046860e047869276194911a4d1ae51e94968eb86ea2789475199c6925b682421994693096866702e860e047865e094936649c9389197c66652140f719780f5199d52a4df945e46b952516dc63e3ff45ab2d9a1ad13bc18a16d44a32d9a10d11dc63e35f44371a4879a25e88d106ece4e79c40bb) (ReplayFast.packedGroup 6 0x4080d1059c3fe1004107007a636677946e580a6e650240f3593a6366778fde1e2999900bc3ae034402b007802d009cb6685c401f009801e8ad80f24c292bd009c0f2009801e8ad802a059861903cca9e168802b007a2a62678a762bf8b021a8a2aa38fa6a5009ce9e0098e3a0074027009925a4cc402703c871e0098eba04193224ca870e02e8029041e2b600740274ce802602e8e9e03c871e116932e3a9934a00ae4ee9b14027007a2b64c8401f0a8802a00780263af9339009c02a4cf401f00a86ba03c81060ea801e0098a6e40880e62ba8af600a8bd20a88b02363871a87d9e7a87a87aa46243ab04180f20ea843623d86d910dc3aa1108aea2bfa2190eac10603c802a0ea988e23b84361668ef10eac02a04191f62ba80f289692da04191f600a82a21ad8ede4bb8e0a11a82a24a886362c08aea363871a4c686ba40c402b03c810623d9a4e32b8ef200a8a6e0ea446b09591b5110c4429b142a30a892ca02e846a110c1062bf8aea47d8442316446b0a886f24b242a30a8846a04180ba2bf8aea31691f69b1446b0a881063b584690a8c2a24bf92c511ac106116ca2a03c44431b786210a8c10603c871a1c882a211088f66938cae1168a6a2df445b03c810623d9a4e32b8afe4ac80ba0f144430a8844211686f24ac445b04180f22bf8aea29a91f62398c5a02e8df9110c10603c871e110857647da242049a571110c4420a881062c08aea3638afe4ac8c5602e8ed28e9a1f9110c2a20418e9e11092ee1b98105110c0f232e845a9b785f24bc42a304180f21c8871e0a8844232e88f611680ba681445b1d892c5110d2c202e88229b1443704180f21c888ee88f845a69342a320882a21bc92c10a8c10603c8cba23d9a4e31b82a210d8ed64b192ba4b392ae48d8bfe39544370a880f204188f62088b022ba8d8e1c68afe87aa1f220aa1fa31980ba69a42a38fc810703c872204193220a8843611092ca4b192ba4ac8d7249792ae11e90f29cb8ee231b846911ec10611092c111ac4360a881064c88b022ba8d8e03c871a87a846a87c915623c92dd11ac8da0a8444309782a110dc44210d8c1a04080d211b80f211088ea459926a170444349a81063bb93222c08aea363810203484ca83c844212e42a34ca810611e8a7a4cb82a24af80f21c6810210d989a0348c1a11a85c111ec1064c893164cb82a24af8b022ba8d8e03c871a1c8861a4ba932a49d8c1a11e85c213b86be3b890f247e92d64ad872a83446bf03c871a87a882a1caa1f223c92d5170c1064c88b022ba8d8e1af85c283c46bf3b88d0a47e44ef04193222c08aea363a1fa83a8ee234891f9041c1061bc816713b9329041c0ba2bf8aea0418c5a1be86be034878e3b681668e9873d059cafe2ba8c5a2c08d8e03c916622e88e205987011aec9fe4ce41674d0933a4c692da36a915627fa1222758c6e423909e41d90023c9810a1ae83de059478f02e8afe2ba810631686fa1af80d21bc916647288ba4ce931a4a8a1223878642207908d1cfcb022ba8d8e1c0d26a87e46fb4cf810702e801e04184ef03c88ea29e9a4e45984ee33687091bcc0ba9b146bf02e80d200786f21be93464cf8eae1af81051bec0ba03c801e1c78eba3a9933a4d2a4ee04146f303c87221c7932e4c593320a8932a1c390f293b91fa4b592ea22e8949186d32e18691d915dc0f22c0871e2ba9bca8908cbe15d46e764b80f11afc0f21c7a4ee4d346930f89fb1170cd123389a4d168dde6453916913bc0f21c6871e6268ce2994443703c88ea32b9a4d063c6e62d940d306380d210d825a4fc443710da32e13b80d216885c209693c662d93c9170c80610d44ef034825a4f042d701890c229c91ed06bc1fe06580f262c418f034825a063917206b869262c935506bc1ae4f3825e03442cf36a971d08bc2d644341af06381ae8cba41603441af16881ae4229c66170822e62484ee4ef93e612782ce4fa41af034825a08b80d284886be06b820603488da23391724f493d64f6873e4f946bf03486be09693c91afc5c2034822e096a39a45690ae4fa90ee4f045c3034825a4f141cf36a8bb644581cd0b3cdaa42490ae073c6fe16ba52106bc0d209681ae0b380d106bc1ce06b86b603489c6293893608b81fe77c84ee4f188de2a9909242ba3223bf8b766bf44ef09680d110de71603442cf0949355073e71e03441af63785a239b80d22a78eda06395aa06b818a68484dd06bd2860348a9e08b9a326298a7a368986a49c9829063c252034c22e06385a207393ce0b385c210d8d7229781ae06280d236aa40e13791de16b8ba61bf8efe2dd849656086ae1a9928656a40d306385c210d85a206b818a40e905a89d84ee07393ce0b380d229b98e69b7906e4fc98ae47398b906bc18e29b821e07f86be56a818e07393ce0b38a6e08781fe4d580ca17081ae10d878608ba6de3b5a47a5c18d9256646bf06381ce4f385c208b811a09093d69b793e5170d3ea9ca85c21a4818e48a85a207f9df28d793ea)) (q (ReplayFast.packedGroup 6 0x8bcb7a08b45770de8a150d8c36215d4b172cd8bdd028e3da02580a12c1c94e3654b032a6a1d12bfc6fa8a24af75c696660949b4924ac43e66247db065825a03c47cb3af9a791bdc25e0969421198cc0e8d644ff02e83ca1c442ef2d99d5102dcb1602d40f313f80ba52b80f229b8af503cc0f213f810103cc4fe02e94ae54d87ca4e082ee54e97221bd8c0a1f680f113fc4fe52b892a1f293820bb953a5c8880613b8c0a522869a7be866285a44ff24a87ca4e082ee54e8fde2d984ee13f492b1f293820bb953a24a953619088065224af7097819524ad53602e94ae19281051f2c25206587ca24a8c0a54d80ba0bb953a3b4826a522864254ca6a2544961a35c860203c8d968c3a4ca4eb492b54c82ee54e825206587ca54d8a6e53f948a46b81051f2c24e52b42ef0bb94ae1f2892a108819524ac92a0bbd53639b81922bd84ee0bb4af739b81923a98a9e13f492b09794ad0f4c3d224a461b0f48d890b5c3d20b545bb0f4861916dc3d216e457f0f485b50a4c3d215f40d30a480d102ec0ba03442e70f482e52bac3d236e48070f4880509dc3d209d4acf0f49ccd2a2c3d27a043570f4835529cc3d266d4a4f0f48dd11ccc3d21cc445f0f4845d292c3d23d24a330f49de1285c3d26714a130f49a09282c3d267f4a030f49a0527fc3d24b449d70f490c1271c3d267349bb0f491f126ac3d297048430f48841207c81e03449830f4939525ec3d248449770f48a8925cc3d28dc494b0f497e1251c3d29ab49130f4a6a9243c3d29a4489b0f4a63d221c3d299f47e30f488851f3c3d295547bf0f49e911bac3d273146d70f4a2dd1afc3d28a646bb0f49a491acc3d269c46970f499e1187c3d245e45e30f4a509164c3d25c1455b0f48ef5134c3d28b144c70f484d1130c3d28ab44bb0f4a2f512dc3d289942a70f482a50fdc3f6034440b10280d103ec0fa03443fb0fe80d10fac3ea03443ef0fb80d10ecc3b2034429b0f4829912cc3d212c44a70f484b50efc3d20ef44970f484b9124c4a6034444f12480d110acc5203443c70f48c6507dc3d20f141cf31380d106fc3d288a419306581921ef81be0908a0106fce9e1a5419306581ce06495324e0953a54d928650287e2522818a06f419302e80d206481f670f96ea7109bda1f892861ae9aed07dc0ba06480d210896ee10096f25a781f629880ba0348b8a5b285f622e81062e58d762839115108c71e50241938eb81926ea96866eb9bb24a1940a1f8818a6ac81bf10a8105064e3ae032819222e88e611384c25bb96f25ad81be07dc5e204141bf36a8a6e02e80d206f96ca94e84220628642368964906fc0ca27981be3028e1629b80ba27b86b215f818a0418b9635d8a063c3945655c8b9a31d989e57441bf29b81be17284965b286b2062810622681f5130c9e6032a32e4a1940a53e81be172818a21581f63c1912a3808d5e8b297fd113c9e602e80d270f96ea7109bee1f8928616487666bb8642715890d064ca6e2ad899e064a20e5ba419329b80ca2ad899e11385f688396ca0648105125c5ca187894a3ee444f88396ed073c2420658a6e1318ab627d89c226585f608880ba03495321f3953a54d951253384961308a5e35c86be916a242368844e06281ce25144c709095360888196983824213187ce239849654e44c3544948a2978d7219099d231a9445125cdaa38589e20418d761ba8c0a5408112281888a4eb84c212586021bf44c706587ce23e94cd065c972065928698644ab2d9a141065c4aa25c819698681ae282a21e11d84ee383952226789b6013806624483fe5ed87f613141971569c2a6b781066179c2a25c80ba03486422d984aa07f819613b9bea1b59bcd12ac106548a61a156897202e81fe12a99aa36e44ab25c80ba0349c2a1948b6623484a925cda826d6494b7da9649023c85e02349438159e1e857a166212a16924ec7fa23f8eed0f2c3ca00445579788d7615591150f2c3d20b5a2060f2492b7c99f5a03483d68b89f0d242cb6686e48ef086897123ae1927f783da82a422f30386dd007c01e08b48d300798b1233c01e2e4431f007831d117c01e11748b700793f908fc01e08f48af0079cf9228c01e768487f00794e120ac01e326481f0078c451f8c01e8d7479b007942d1e3c01e97a478b007a65d1d8c01e8ca473f0079a5d1c8c01e21f471f007a6e51c6c01e96e41cb00781c91c3c01e88c4703007910d1bec01e8d546f3007a2511b9c01e89846df0078b051b6ce9e04644c313095391afe45a332981261646bb8e68c6a85246a368e9f79023c6a27f8808e82b46a31a883d60f8a0dd1a8e0120f79fa1186c2e660245f302ea2e1177dfee80683de7eb45cf3759f95170c0ba0ef45a37a19ebe1509ead167c652191977915dc5de173977513bc0fe132c01e512447b3f9980511ac8a2545445b97984430948437096935d100c92a5bb42b72b88afa0ad43ff0ff88c62339bcd0ffdbea2369bbd0ebd97a2da43ab848a24e45742a329589da1674103) (ReplayFast.packedGroup 6 0x82f849a6449c19077ce9e07781ee0918e16079802e25b864e30a91463e284820f9424705d81ee10881de3a780a28fc820629b821e017a50e09396f657696be2d89689089c42213a41e710881de0288a9e0798e6e1a186820c495da575830a19f41ef10881de3a78a9e13a811a079866e1f141e72a78e9e07784ea046869e3d587b9077c42202881de4b98e9e07996a64dc8e1635e95f1079c0a207792e63a78a9e1a1875a9a2904a0918679077c7b20288e9e10881de29981e678f820616c41df39b81de1a081e71d681e65a9937211595f1079c75a9a28a9e1a18246174867a4919429077ca9e0c4824657140a3240859a028415f64280ca4ff40a30778622028a242265a5a1028c0a232ba459028c90207980a22048a6a9c2a5ca48f8cf63368ce62dd989a05781023c4839d079c81224089f6891876a92383965428801078cea236a8e162a189e607841df81289021338596057849a15b81ee07786ee8fc8102120864e82a81e608988ca121968d089d6c263c96ad079c59e4dd41df07b85969b7856e133815e1269662240a6de4da89ea812967a17da3f25999182596891e297876647a81e607784dd07be04a16589029b7856e15a84ce057849a1688e1636a824e09085f68fc94a2529949a46a81121d9891e2978d7222291ea31b822607ba42607e45a3093a04a9b7883d15acebe3a8856915be6de15b9672095938515be6de13a856d167c8ca4db459716fa6de958423708d9176823434b89588264d6415f0d2a6de18484ce240a6de040859a96889f603b89ee165815e10f859d057c15e36587ba19185a2783814684b459f27d89ee1b285970578d9603b931e1509e19133c4ce040454379799a514ac62a7c444e71399cae73283de72e44e713983d60f89cfd139dd320f69ced133ca8e1cc898e96841bb62884ce06e9e79133ce4a3949e75112db3e2359b21109d2e62359b0d0eddb3a2359b1d0e6c90e1afa2810e5e44e339a23505dc1761b1812223d8a6e0e58a3e48f85f667643972a388f60488a6e0e583ee2a388f6048817629b839604086c6542a6860b7a28295e8ce60e790d2141439724381be2688a0105dc17626588f68fe417723d88aa2868ab623d88b231b812289086c632e8a9e27b83960c4817613a439723d83963a789ee22a8a1a048a69e89086c632e8a9e368818a0e683b309583410e6c68209385be09585290e5c8f62e088a905dc5ee09195de576817657243134d6941626186a90c2c9ea29f43070339ac1048c8f632b812211c4127049a0d9060c2be0c288d60939561057c362179413b04e815e0c49db9057c3da0f79dbd04eddfa77483d678b41270f89f9d048c8f6114843e2de813a4fb81220bc86120c1412332b843e2de839a29b81220ed818204e88f60018126114815e2ef8bc60e5845e0ec889e22984c21c086090ecca6e28f98d5057ca6e23da5468d68206057a3fe2e18789057c15e10941832a3a72e8cc8a2e28e8a3e25c415f23d8cba2a7991211185ba34c9a363a786860469775048c13a29b88f632b843e0e68b7a04984520488a9e34ba5164688c022108e9e08185da060839e41580066448426046844904eca6e23d8cae10f839a2de812611481220578d2e9458c022108ed608185da0e790d241581820f18b460af830a235813a19397990c2d55e09193a10afd75e2359761060c812312873d057c39a32b83b60af81820f583da139815e78b41830af83b223d85a632b843e0e683b623d887634c8ed60c2818277e83130f89ded0c2e0b60f8a0e5060c2fe00e841270084ce3dd8bea2b28bee3d7a35a82c828a081859e150850e2ef8bc683aa0861c081810afccae10f8b7a0e683b60ec841221d830a76e9faa0208b6e28a8ed633f9fa62fb8c8213390ea0bc83123be9f9216582bd0c2ccae2de839a0ed83b210488761dd9dbe7f59fea0c2929e1338f7e2fb90067f98c8633f8e727fc43b701383b616447770f784e60579dd1139c8f616943b30e68b7a10f845223d83b213987767de9f760f785a67e2477723d877680983e2169a0391ddc8f60f583da81985a733fa719139e0367e183d681843b329b88f632b843e0e68b7a04984520488a9e2e68d2e94588423a78206176839e434905616984e60ec879e5e2955d176cc02176a46a2d1a44e0f145db0818a6e1e28591169cb9a0e790d241584e60ec87261e7878a5e044e776d815e7dd43b30ec857a80b43b30f5857a816439b0ec85a62de843e11480ba18283960e68bce03ea4610ecc5a60ec843e32b88f617687e6371812211488f632b843e0ec85a617687e603e802a07284e5176c77617647e720786de2f18d2d176cbbe91b45a700b843e114812232b87e626688f607388ae02e86128b485da169499b23d8d2e03e8a6e8fc86f22ad8af20879eb22664b871dd97592e0ca1a95e47e702e802e32e81261f9843e04880ba18188f68f5999e784a096057a1452deccae916a6850fec8420fe4b7702a80292dccc7207d499b266a681))) (q (q (ReplayFast.packedGroup 6 0xac80fe02e873211d8a7a05e8f0a8c7821600a862a1bf8586160a3e26e88356180894e17d993637a9abe2c590d1003c0ba00385de18982e629e99da02e800e17782e629e817a087462700382e629e80ba24985de189a20a264865f3fe862a360462721a82e5177c62621045cf8a3821e05e99d9147c51e757400f02e839a00385ce3b3849a1b385de29e8a4e0969ef9177c5de234a0c1173c0ba0e6800e14784e672c839617386b617745cf02e839a1478a6e29e821a3b68592033813a05585ce0f8854a7c7400f02e839a7579cb20038ece12686c61b3847a201865d1b3ce3224445df02e9cb211e85de36846c729d97fd003c0ba0e69d5e14b84e672c83960038a761adc8d211e862625ca2ca197c45a62a855111ec4c20f4c47a8d6400f0e6839602e801217783d215080ce3b68a6e0878da2003a359177c4e672c817a0178216086a73a25d813a151c15a0494543151854a7f9451f17783e20f6a0b9145cc728d644bf096825e4e744b32868a7a690449f0e182e1126ced21ad448b346a211041c0ce041444f67e8ec61c144470018eed0acca7a0ac431b93487e10c1c096027866211842e312c80066ba42bf2178699049c8ea04983de0f5a009060c8ce2e78029001c2e200140c715081e61119d9a03194d9044c0626254007127873e113849e12680a22b384228f583060448e9e3488d1a0c6800610f843a625812201987fa06082be12281e69be88d663a431b0288a9e0c685fa03184bd0c6c0a22a781e60d080c630741139c68d1e34480a21138a6e8d18e3a91e83061268ace8f5849e104843a044875a0c68542079844619781f10c6de3a0f89e75044c44e0288a6e9c68d1210e8ace10888f604b8d1e8d18e3a91e849a8f5849e0c6854220e81f2122865e04486ee7718e4e147431b9c688f63478d1211380a229ba34638e83061268ace8f581e60c6979e5e397b25ea84461b3431b10e81f219786c20c643071138caa3b286c5044db26044965d0afc8ba03b82be14583062329b25145db062319b0913cc51613c80cd1ebc2ee73483e275f479b028a6851ddcb661dd478b0ee8afd051c3e28039e960519dd51dde1ba16aa18a81c884a78e475b805a0027e39dd6212a01d009dffe00983e2877464719186a9197c3e210e865e0cc830277a431b10e9ff67df831a770473f24a974d1c4c06662547073af96e11c0c2564ea46f76d9825a52e46ef7e2a0120c69dd11b7c39a25246c73a49dca24445ef01885ed1adc2861c2458f004858d1aac6526aa41670599a6d1a7e0a677ba0ae4a0a0251a1c0ee04d810e1509d9d1a0c0a203c467f5c8974d19ec09600a466f3a7a719192c9261929b526d58ea26d3464b0799c223af9c1d188c62275f46334499335188c3de741451711a817a14580cd186cb6687145ef0a980b90b9c2e602e869a127a57113dc0ce13d8511179c65215445db01780ba15b99710b9c2e6017989602e42e7300806e02e861a1a683c62d082e616942eb73483d674142e717685963fe8c0202e83c62d0881a0048b321a6861a0b9a57201ba3361c28cda2b385e611885820ba45e7004a33629b8452434957e17880b9176c59202e45d341c9a7d169c21e8a3859b14480cd165c70614bc39a1bf446b14b80cd100db9e11a424b1009efa0928a4d162c56a830439b16580ba0ef858a02e859612d859a2a4890e0ef820625f807e15a839a34885a648f812a9728ace29e88c1169e492980459b02e85961698ece15a8599169c56a169859617684ae02e85d2662829e1549abe96f80ce31ca661174c5d225e45db15a8ed9166c5da25e8599176c5d2166456b3b58569174c4ee04d45cb13b989506cd96606c45bb66f8969169c59616980b916cc79a88745a70a783ff2b897490a3c8ba0ff87d60a3459712785961f641976558195168cc023d1459f2448a45166d98a8304597127856b2a78ed2064411760796c204595dd10dca4a02e40cf15a84363b5870a10d856a0338ed612b860e1c1456f0069895110c11e1bf4437116856a02e856e16283bd0f0d26266140cf8cb845a033856a9b883c27948ed602ea71a96588ba30a82422bb43c3028a625033c56a11095fe9b8844257f856a3b595ee38e843655480ce5818ba611095fe02895f223595fa65283c110dc59610d95fd165c56a04784ae3b5871115ac56a1bd99961088919162d9aa8cb81fe2ba80b915be32e1279f421bf456b15a9a8e10887b915ac6b61bd452b193863266344df08784cf0179895121cace8f542cf3ac82cd07ecea207e40d312480d10f2c3ca02e42bb0c582b9115ca7202e439735685290d4ccea0d44357162a5ad0cfcd521b7431317289510c2c3920cf424732a8355089c72a40b904e20c9299050c8c61ca86ce05089ca20d41ef41690361ca8a5a26241e7079842216f41e707984220288a9e089824e39b82560c4937275d935d079c24e077842229ba3463aa81e611381ee19287ad07bceaa82f9f3a3aaa0be8f6809665641e71938482) (ReplayFast.packedGroup 6 0x2180621f389d686a9d2674a989629e820625d8e320e5a10282b81560419e2a142857684c401b117833e18b40170058126008801a001802629e83be2218ee1009c01a466801a00183be005801a017859a008812618a8ee215b8145006c02204980161478ee200681ba0578a7629e88066258066009415f005812600681ba368401b00580220498ee21b384e672c84c215f88ee166801a11040230498016008815e0918539057c022091817e1399cb2068839605784c219888ee10d8d31057c126005815e06ec71e5d3415f08183a605f862a08184e672c851e049801623b8a4625f846a29e9896019831a009c9fa2bd8d721b89da9008c17e1399cb2049801624386be1cc84b623b8d2a09d859211a853a04e80261848bce5d380228cb815e19383c905fc12600580060ef890e12d820605f859229e82325d3417f01f80060498016077827606e853a07798fe001829e2b884b6243807e00582e204987ae1cc88ee11a875600982760e2974e8cba20e05f815e193a1c686ea18a7fc85aa30a8b29057c6f605786a60b19a21077c0160498021068e0220334127068a7460288a6e068a34638ea47a2a38126001823608292e662581be01782ae0c98e4e5f5412704988f6077423729b8a8e00182362ac898e06f423710880a22b3800604a8a6e2a388f633e823662581be0179c7a7209c8a7239c7e14f9c95082c0a229b81a28d18e3a91e80162a38c2a0ec88f6077800633e989606f805e5f59d7e1588649077ca6e06880a22a384e66258e7a06f805e16682460e58a4608183d1068c42200580a22a78e9e06885fa0a1820a09096760778c2a03283b21648d2204e43b329b8a8e0499d6e00181bd0a1c0a20058ad9082c0162a78e9e10880a206885fa2358242077e3f259641a33b28e9e02884222a781de0ec414793c8e8d005c00e1c2800e082800634784ae01f82860ef829e24384b62bea54691f8bf211e8016017804e259813200da3de96f81a2962814687e447b46697ea29e895a173420b003847a00183be12d829e2be820a00380ce5c085e600d41b3017821608697ea223817a06c447b34aa61e1af40232ce8b126d8401b008801a1c3856d115c2060ef444313e8afa8d644378d68afa166847a13d885a15b43cb1b480090c7c0061e4431b88381d218243076ee906277242d701386790b1c25a513429b303831d0a4df267c783e27bf4273215871109bc1e604541db2d085a1047c1da003849a2a7811e0a7a61e064411f2be800e38e80ba365811e5d2849a2a78192082c0ba02898960178a6e16941db0038709047c11e02e8a4a076a30d047c20a0b98ade2b9811e0038a6a02e82be2af420b003826e38e8a6e2b985ce3658b5a08280a2176859909bce3a29b8aba96d8abd082c00e38e8aba2f881db0048595059cd12343911d047c87e0b940e31aa997e19099a102dc00e3b8408f130859d01adcb21398731014c97633c86ce3b9400f02e839a02d8166047804e1648a7a01a800e72c84e6115873211d80e203b809e0c1a3ae368855203ba3ae6af8052076873a09c86521fa86a202341db03ba3ae116411f05980b60e6852e0de804e02e800e29c9cb20048926180811e15a85ca164820a8308a7a96f8ece35d82921478a422449fca352a37e08787221e08b06076420b15a855106bc65204140570158899059c1ae02d839a01a80ba1399cb2003816601798961cc821a08584560c68a462448e36383871a0b187c208288728b28d163b6420b215874a17d86e62ef8ed9059c1ae0e6806a003820a11081663d48011082c1ae0e6806a003820a1448441082c51602e41af01a800e09b829a11d805e06b851204141af09b806a003829a11d805e8fb826e01a800e0a680ba082a35a06b8d990a6c0ba17084b6082426f0a6839a01a80ba0038a7209ba4962cd858a3b580ce6af855219480910a6c52e18380ba01a80b60e6800e29c826e1b3891212d8a42287813a13780fe07285ea1b9829a21585450a6c8722d68d166058be50a4d7ea23b82928d6426f15aa0c209b80b601a839a02e84e672c800e23b829331c859909bc06a02e800e5faa35901ac52e09b80ba0a6801218083ca3c485b2887806a26785ba0a484ba8cd426f14b826e0a6c0ba26085820a6426f14b85ae09b80ba3a7801204786020f284363c485ee2758ae60b59966062a20227097ea934a5be1548e129068d761948556446a6150d5dc6e0f79c59068c55296f8d72068937a096918509ec16282c41a3094919d02dc3563fe81a20b9885e5faa37e934805e16c806e21a882202e858611685521948eda96f8cfe3368d7686a9fee866a1be861827a09c80b5161cffa068a4d22a78ed606445831608ae229e8da28d6458301880ba17b8b5247b858d0d5c2e621b8da23fe42b329e8b7d068c06e003c00e354839a02e81a272c84e60aca28e160817a3c2a31e086805e18a86fe161802a72485ce0d5877a67545830038d528a3990208742b30e680ba00381a21399cb2)) (q (ReplayFast.packedGroup 6 0x3c4886a005886608c8956087423321a801608c8b4e3538d9d08cc00e21a884e2158066219888e08c89a224c892618c84e600582e200aa40603694c508cc84e21980a2291800e2a6974d076cb665e440c700380c506ec81291f81b707681b610881b906dc1b64db420b0038609077c00e182a09106dc24e06d41db09581b506ec1ba06d41cb07980f106dc00e07281b60969499072c00e108a591071c50a12841bb09781b70039b1209594c906cc00e3bb8035064c00e6578da63bb8cf618286c905ee0aa77b87a282941270038839047c00e18140eb1a094f102ec29a77240af0038335006c00e5d340130068009003c00e02e811e03a8012049870a1ae80ad049c17a02ea61e95c80162dc80b9004c11e05e80ba004a61e95c80160029f661eb829e06f8ae22be8fbd004c17a02e8126047800a01f80ea06c819216580ba29d84b200485b506cc17a02e8126047800a01f859606c8a7a29d801212985b624a828e092a1ed06cc11e03a8193368871e830412704780ea05e80ba0b981da1688a7a13b8b46368885206c862a8088459002c00a04981927fc4127049987d002c00a049a0ed068df661eb873105ec17a17c419b18882ed05fdd0a75683de760417b003988202e815f0ff81f503ac0ba057817a2d9817e03a800e7fc800a3fe81930f6800103ac0ba05f80ea8c3417f0e6815e02e803605ec3c2194863a6b9415f003815e02e817a190803505ec15e02e8036194825a507415f0969492096800e02e944218e8035051da7622d41270f7869103ac00e13f401b00680ea0b9989601781262d0861211a41431088c25049c0ea050401b03a8126340801a164839d006c0ea30080ce006a5720b083c62b985e1049c0ea30080ce00684ce95c8f4e04984c634d83660518469049c0ea049814330083c5049c59251440eb10aa5723fe8852735886e03a8c4a310885e04940eb10a9cd6028814203a85de19741273d38125050c2ea0bb4127081876103ac0ce187801b808801a7c540d72c89a9297d40bf12480162a5829e24384b611582b5022c0be09380be29ba1da1088aa2108808a02f8cba02880ea5a488d603540eb23280d73b2a19e29ba1da0288e3a96d95c286240bf0228a6e8768eca1088cba12680a22a78002958882e30a8a6203aa0be035811a598965a05080bd035c49a10880a22a7808a21e85f9022c422126808a15c849a32e842229ba1da02280023b2a562028882e39180d64da94a25268c8e4108bb64a69c61035c49a32e842202280d695740eb00184921a140d700084223b28cba1268a6e876808a95880a220b8e46231824259680ca03589ea3b2849a0c7a23a2e696163c0a27a38140d7126965a20b810e22080bf38e9665022c42213a8ebe16f40570038edd000c05682c8742000a1b202f80d62428cf2225961e24588221e180ea7f9928e0d497521ac885607c808903ac002196a1b1035c05682c874210880be000a1b2225805682c9aca04940bf015815d022cb0a85f40430db8041015c00201fa1b1000c0028648056022815a78b405782c827e000c00278b80be055a0b1000c0020fd800202fa0b21efa1a22d780d60de834e84da066015a1b65cc90b60b6974685a40570158001035ca1600040bf00083ea02f9e2e0dc81ba0b840bf0688002035843e02f40d70faa686125894a05f408b000837206e80430b883e9000dfe6022804200080ea78b80960bc9d3274e930286883020cb80d681940eb0cc83220bf81b502cc1c6953400303a8002022a0b20559e2e0b581c6542400305e80ea82c808a7f98412114802e819a16a1b4815678b82d6071923282c86d20559e2e2db80ba5c3974602ca13600081925568392868a3128e84193090868e51c417b02280ea82c804204980960b5859201381c604b88e291841270559e2d03ac0ea010808a0fb81a2125894a24280a223d897903ac43e022401f072801d010c08a7f9a1920e09e2e025817a066815e064a6ee0e181261279f5a86880422c68b5e8e88f6e4218bae1e1879e03a805a85f415f09ea191049dfe69bb9f5a01081921279d3274e8b26049a17e2cb804e94f830a1e1815e86e8d1a135a1b6150a4c601141b782ca1a25dfa06505ec08a0e09e2e84d81067f99eba14c9f5a05e82d5035c0d684d408b022874282c408b0fb80be78b81921199ed67f99d2e74d82e212781de0bc835a0e3a136864a0668689c9e02284322c68bea9c096260f989e23778dee1e787960a7a35a3e1906a86da17e001820606d85662d3801e30241930e681ba24284ae2a7849a06441df02f9e2e7f986ea0b8849e868835a2c685920bc9ed68199b023dd900e84d9fe6208885685f804a1cb8736148878624d853290c9f5902fc0be7b5813e78b41bb0e6836a24241a30e6811e24241271f79a56122812505fc0a2242415f3a78ac22d941472cd833d049d11e242401b3008b423d8a35a0858019008c06202182a62b880223189e2a04f84d27b440230218022863816282b4023) (ReplayFast.packedGroup 6 0x9b081861e38d5224840d707e82320fd408b009807b0e7804d009c08a07e849208d802601985fe92fa402005402707e849208d807a01c910a458802501ec1fa1d1849208d919901dc0b203581fa01d8236414407701d80d601e8492013407b2d9807a78e40d701d8b6602c85ae3488d1233e85aa78ea072000a1c2020808a12483a20358b0e42d82da0aea171035c786076823617f408b0b883ed01dc08a01d40c7010826e043408b0228d0e00080b234881fa33d8eca02885ae1e185fe0e882e20319e3276f9e260d88bee23580d5022c04202880b216b800629b84228d1813606d80ee17f83a212d81e6049808a0318116767412702881661d340ef001813602c81fa5e482263448cfa000824603b80ca0d280fb7b487aa7b240ef78a841a76740b30018d063478cee02c800201080ee7779e327898bee7279d9e108813503bcd06346808a347911e028800603b84920dd8bce00581b692680ca01084220d281367b387a27b240ef15380c502ccd1a2d99e3a3468b66347807902ac6fa02d40931019e25013c196013809207780fa02a80ee051a3f200640ab0138126024819607780fa02a8d220018d1a0fa81f20589e260539d9e02c8b75058c15a7f783328634127049842205b40ab02a8143058828102ac19e34582760559e2a07a8156108814204980aa0ca427777b81ea022890603141eb1328019077c2e22b384860679896044805e04e815605689ba0a4a0aa00c81ea05084be4ea419701380a2006810203f82e208c814605e847e12084be0f6417b77ba0a6056a0aa23f8d1606581b5013c04e05e81020b8849e77b815a82a885682981b28eb81b62f881971eaa0ad05ec04e0248002065844203e80f209082e607f9df205e84ae04781de0559e0d065c25603c417b11d829505bc4be1c083d9013e3d6027817a065804e0c8816d013c0ee0138146006a3ae121a3d6027817a69d81960fa82fa0bd832209d42fb82b814a7b442f70ce8316809427784ca0920c3a045065c19603b426304f9ed9024c09209d8262067428f1eaa0a5098c276103a3d603b809e05e82f6065c7ea1fb804e051a3fa006417b0138146049409305e82761039a760248ad600c417b69d826205e910a21a80662d191ba04989262a681fe1df417b05e885e06580fa13281271418125065c2621a6417b09d826205e81b61fe8b320658102127828382a815a77b419705e81b61fe81961fd876e2f5419727d819612f845a82a42770b8840905ec17a058c1620559e25098c2623438276058815a69d9ded09dc2623438d0a82a815669d9e25098cd0e3428262058814a7b34263098a0a9092c06208187cd091de3286087aa8694227777a05a1eaa06107ec7fa0be81b5038c0e212e8529078c7aa06d417772c84e606f40db03681b505ac76a06d412b2ae81b5048c9f606d40e743e81b5010c04201de3f206d404305d804210881fa0d9404301082461e18076108804232e88f60288a9e03e80e6918824a17d877a31b88aa202816a130866e11e811a0ab82c61a281e248d9c66089407723d80a22a7842219b8469010c27632e88f60288a9e05d812204a8c9211c8422010828e01d84c60d6407706d8ba22e980ca01d816b23584c101dc0767969e2605a83e214382823d98fee19586160f3428f06d848e0d982fe0a382ee03286ae790404311c81b6791817623d80a201083c612383660e180ca1ca9e564549e49010c4ce11c81b6791812205d8cba23d80a22a7842201083b64408359010c1b627884c60329e5610988d611283ca0108319133c12a23d8ce69c644c711a8ea20cf447379188f6028876a27da332019a54104aca6e23d8122108a28228f9e4608784728f8812907ec2420bb40431ab81f9003c00e01044c3003882d105c00e10540530038051111c00e11144bf00384bd038c00e03844bb003864512dc00e1a144b3003867d0edc00e0ed444b003844912bc00e66743630038361109c00e10944a70038939128c00e5d5449f00389a9126c00e2ce43130038311123c00e12344970038891122c00e149447b003867111ac00e17e441f003841d119c00e19a445b0038675043c00e04344570039181110c00e7ad443700385390ffc00e64843e7003a3690f6c00e5db42e300382e10f4c00e12543cb003965d0f1c00e6cd43c30039b2d0ecc00e52843a700396610e6c00e6d0439300394a50e3c00e6d243870039b4d0e0c00e6d8437b0039b750dcc00e556436b003949d0d9c00e52c435b00394b50d4c00e52a433f00394b90cdc00e6a9432f00394710c9c00e6a7432300386110c7c00e3ba431b003990d0c2c00e645430300393fd0bfc00e64742ef00396710bac00e59a42e7003966d0b5c00e58542c700396650b0c00e58d42b700395bd0abc00e59d42a700396790a6c00e4da428f0039b790a1c00e6d7427f0039b6509ec00e6884277048a571092c0e6918877a22c4247028859108cc00e08c8a4228f8a3628880a22c0974d08dc0061158233))))) (q (q (q (ReplayFast.packedGroup 6 0x34cf9e01c40c72d28a89011c12229b842202c81e62ac96c21b6804501bc99e26d806d030ce3202d40bf34e803902eccfe0288011022d40601c408334b803901cc07202e8082022842209082c102cca6e3b280b102ec25a02240b301880e501cc256022405b016807102bc0a200e408b0cb808a00e832e2a78422028936651e948e2b19491024c42a00e408b09780830c98256521403b00e84221f6403b035803901aca3201a40035628001002c01a002407f27382cd01dc78624540731e1875101bc7f206d406703781b5018c90606d405f23e81b5015c24e014c24211a40130068011012c00608d890e0ac40470108eca6fe403f09083b100dca9e11a81e60d04033006827e0c983522a08279006c03200684363a7a5be657804500cc01a0638379006c01a3ae8499006c01a06380460e0401b006803211382e900cc0323a7843625180ae20a81ce09a83060148036107803e2d98e4e012a07681486c21718285014c036107843602b8e9e93d83fe09a82aa01285d100dc18e0068e9e10d826a02ba4f600f803625180d202e404b1f28279006c222006403700d82ad011c18e02b80ce2d9863e0c98eba0cd403700d82ed00fc20a12c843500dceba0ba40330638381005c0ae00540278d681f6008c3e6007c0b610d8009005c31e002400f01181b20058032018920207e80522d489fe00f882223e81b600380269a58049003c06200c8016480800e0b8834601183d21048036000801e01480222d482f208980c21ea98ce37ba185011c032005806248081fa0b883460bc800e01180762419e0e84a81e284c40535d28015009c036000802600c801601892020b883460bc800e7889e327839e2a78d9dae2c787a637b886298c8ba9012c036000802600c801601892020b883460bc800e7889e327839dde78a9e3678087162c787a62fb826637b81d500fc112005403700c8062005920201c402701f8031007e13284a884a811401700c807e018803200781fa005806e00d802610f83d1005c03210ea57200583d100dc032018801e07e806e00f80260af803200983d200d8446009806207e894200d8aaa1088aae03c80ca06d88fa1ff84de26c8a420818e9a119403700d8a6e03c80ca04a402700c806207e800601980261dd8a8e29b890606f80be06d403f018801e07e803201b82e20bc9dde78a9d9e6b68f7e421803e0018066005c01631c829d00fddbe0189e220128b2e78c803200781fa0b882f21489e2a014a28600f9e36354a28e01583f20008bee2c382d265a4057216821d014de1e1c7822a00edfb60b9401f01880320b882f20e2835e00e9e2276f9e327839dde0128b2e01d83d210f9d9e148853214d850276b9e36780805e2cda31e3c28216007403b00c82e20d782f201880b20f4843e09883d210f803a04f9e8900ec2e20bc838a0d783d2104843e014805600080827008f763d7a5fa04f9c827219eae00e8536140805e7b79eaa625821a3c2884661e408304f9e9900ec03a7b29e9a7ab9e7e2cb9c0214c9c5101cc0660af81f9019c06200c8d1234181f9011c2f20d1836e0dd8026011406300c871208d83d2215843e0248053056813e7b3404701d84a900cc032014886a1a6814200c805215e886a011405305080322178056014806606d80460af8031015c85e3408699011cd0a241807100cc08200c80560188046271808a01981b6050811223e84a600d408b09c8141020c032015806201189c60508272014406373b81560d5405700c9cf60218f12014404700c806205082729a1882229e8732031841208189761b380461b58b3e1178bbe10580567d74047014869d00cc13a055803206782de8cb855900cc14209c804606d806604ea026020803272c84e600080ee0178216086819e25d86b21b3808a82f8d1601540ef06d80ca7e59f1e03b851a152a0828a7851d03bdf1e7e5803a000a5fa3d68f660b68f2e06981727c8a0822cd8d5208ba0b6700842e68d404704ea02602080320009f9600e814209ca0a61e180ee625805e94a9f1e58f931282b810e011851e03ea5fa3da8f1a68f40fb2cd9f9614680f9043c0027e58b2200e90163da97ae0a2851e1468b3603ee29682040ef05088fe23e81b102fdc5a74687aa749408b82da0a22fb8211014c48207e808a0559c5a71780be216885e04e8062031820601484220b980d709080f1014c03601484a20c740c7092808d02fc69a9a18139022c08a02880421088ace04b819d022cb6607e81567169c5e78e8026342813a01898961cc8452067407b23f81b501ccb66044801101bc4120b886de0f48d1202f806e01c80422418422031897a06d80fa767407310486de0f4806e2b38cfa2d981da81ca1c206d843223c81327b8406f23f80a207681b5009c026348807a1e6802601ba68621688460559c5a71783f60928a461b380b501bc0269a18d222158179019ddee0a3a0ad009c02607e8152019808a01b8b5634b80d617f807249989f22008d8626d877208081aa) (ReplayFast.packedGroup 6 0xcf835a004836a2368a52006801604183662768d762a9908e4008a0e8d3802e00340230978013004a32e0064013001952a00195265178dae1578352006871e00491a63a0950d004c006549945e36b855e0d4801a005801229d950e94891120598021004c01200640237198e5a54b401f0978369006c00603b825e0948299001c0020058a9e1088006006801e11a81ca0d080b203588ca86780260398636008953d009c002006801600184222a7801e11a81ca0d080b223280d601081360d29ef1008c0161088a9e007938a04680e9007c0021088a9e005805610882560bb89ea007801a108812227b8021007ca6e0018ab5006c00200184220108a9e005801a00783a65a4815201196c223580ca035911e79996ae0168dfd007c242006c00210880422a780164dd8026537400710880422a7801600680060079376009c11a5414007000801a0018422010824e5a4401b00080061088ad200680060548062108801e4e1938e035938a22f8665007c256001401b09380070008422130842201080de10880620068c8e79382b68f28c6e20384220a689e600889ee0bb8006032810a00582ae2988fa61c9895e659818a35781060c48a060b5a2f20dc401b00084222a78016014801a41190260188766108829a0a98a260358e3a0b1401b411902642b80621d98422005801a0a689e60328a261ed82c61c989ee6598d5e0bb8496936401b0008e6e10880160908035003c0f2028800d005c016007801a108802626f9385009c256005c01e0058e9e0068a6e04a84220a689e638e802300083ca0b18a5a1ca81ee115893d007c24200080163a7801a29b812a093836a32390422ed835a0d98e5638e8391005c016006804200f824e005c01a10880420e996be3af96b9002c2ea000801a0f0811a0a14003040800a0008049002c00200280ae008807628c812600580fa05680b5005c022049801628c80e201d801e29e80ae00680c20269d0a2148111008c00200280ae02080be1af80a602d401f0458162002800200781ae07e401f12080ae009835200782420ba401f00780220008162002806e08e401f008848202b847e00983da036806611b830a007812e00ea32e3a18032041402703f802600a801e025812e00e8b6a24c81fe29e8a9a023403b2da89322a68a7a1c783ae05b800a00088521ac808100ac47e00080ae00280fe00a803a01380c66af404f0458642013402b008848203686f200a893229e805e2a6808e031405f094825a0a64027120846e0968301008c0262378022052800204581ae7b34027000801e008848211f80ae0f6839a232814a7b380260f5834e7a3402712080ae11b830a000801a7bc9ece0f79eee0308461008c09603fa6fd007ca7a0588002204817204f892e03f801e2a487d204c81bd007c00206e816a04e401307f871e087400b04080ae0078a7a004800205888722848816002838a0b8400b05d800a051806a00880b6373811d007c012024805e2848071004c0120008a7a009801e040816221c881605140270098002022807a021809e0518101022c0260538071021c0020df8079009c0060578101004c10229e80ba02b8002058801200780ce21c881602180b6009808a370921a055406b007806a02a8025004c0ae021801102ec002012810101cc0ba02440030008101003c00e01c40c7043807100ec0c600e40bb02e8039011c04600e40b302c803905ccc9e00e404b012803900dc03600e4023008807100cc61600c416f61e8071059c19201c416308c8039004c01200e415f18583bd023c616023415b1e28071055c4f200e41530798039053c6160fe4147185a359050c4e201c413f228803904eca0a00e41339448039049c61621041131d88071039c03a67c807100bc02e01c40e33108039035ceca00e40cf3398039030ccda00e40a732a8039028cca600e409f3258039026cca200e407b34c803901dcc4a00e406b2f18039017cd0600e401f33f8039005c20601c400f887a3de0298131000c002038800e02b80fe049885e211885a01a86628d689121f38afa72c84e6002973a02388ee01386f20398c72036859a01d400302b8206000801601a83e60818002006885e049801e6e880b605f401f006885e04980b606640172698111000c12621780fe003801600e8e320e5801a226857603380c200086960f7a142071a1c5005c00e08180fe049885e211885a72c84e66e8987a38c80160078e32049806a0ee80a223993269bf809e025809a1188cc68e185ea08282c9005c12601e805e005400f03f806a11d803a00380ce19480d5049c00601a411713b80d501ac06a0f48d120288d2200681a201a83d2028801a08c807a3478d2218c8c6204581261ea9d6a1cc412771d8731045dd721cc406b0578069044c9ae6e8410f083823d031cd3a031801103ecd3600e40f3369807103bd37e0938351039ca3e0808181035c5be03540070018039037c3b209083a5035c35a09082ad018c06200e40430108039)) (q (ReplayFast.packedGroup 3 0x6800e001801200082421c782e9006ca76003800600493f600240130968001003c256000c002267a20e00640030048106000800e35d8021003c00e00440030048002003c25e0d94003000810600380120058daa007835a53c85d6070401f000800e36a8012276801e29d8106006801629582a20da88da672a6b242385ae12290021c781d28d38142258401f000800e39b800602d8106004801603d8d96277801e423909240090ae100861a009836a0d683920d988da42683a9009c4021d7951a01f953d007c00200189de00480f60058aa6236801d008c25e0d6400f0008022) (ReplayFast.packedGroup 1 0x4180020038006004801a0e389d20e0801691c8bb6445800a09ea5e20a1400b005800e0018012006838e0e0800213680d20038006002401b))) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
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
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2714:=zu 52 1 [53,48,20] (by decide)
  have Z2720:=zu 52 1 [54,48,20] (by decide)
  have Z2725:=zu 52 1 [48,60,20] (by decide)
  have Z2726:=zu 52 1 [48,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3064:=zu 59 0 [57,63,43] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3606:=zb 30 0 (by decide)
  intro h8 h16 h56 h70 h76 h78 h85 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u69 := (R u85 (R u70 (R u65 (zu 4 1 [5,0,20] (by decide)) 65) 70) 85)
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u21 := (R u85 (m.sepC 20 (by decide)) 85)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u81 := (R u113 (R u85 (R u65 (zu 16 1 [20,0,48] (by decide)) 65) 85) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31393 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 30 2 (by decide)),(zp false [17,33,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u70 Z1133 70),(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1888,(R (zp true [21,22,55] [] 0 0 (by decide)) u56 56),Z1888,Z1888⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 56 1 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1309,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u76 76),Z1309,Z1309⟩,⟨Z2089,(zp true [22,26,47] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2878,(zp false [23,53] [46] 0 1 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [19,55] [32] 0 1 (by decide)) u56 56),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1444,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1444,Z1444⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3075,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z993,(zp true [38,47] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R (R Z1673 u94 94) u95 95),(zp true [19,21,22] [] 0 0 (by decide)),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3325,(zp false [9,17,24] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 1 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u85 Z1178 85),(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90) u126 126),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1969 u6 6),(zp true [21,26,38] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2763,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u124 124),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z359 8),(zb 61 2 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R u8 Z359 8)⟩,⟨Z1325,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u124 124),Z1325,Z1325⟩,⟨Z2177,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z2177,Z2177⟩,⟨bk49.2.2.2.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(zp true [22,41] [32] 0 1 (by decide)),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1528,(zp true [14,28,41] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.2.1.2.1.1,(zp true [26,37,41] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3160,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z3160,Z3160⟩⟩,⟨⟨Z1014,(R (zp true [55,62] [32] 0 1 (by decide)) u56 56),Z1014,Z1014⟩,⟨Z1771,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.1,(zp true [31,38,47] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3437,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 44 4 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨(R u8 Z1215 8),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2018,(zp true [21,31,38] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2810 u56 56),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.1⟩,⟨Z1388,(zp true [14,21,22] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2968,(zp false [53,63] [46] 0 1 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z905,(zp true [26,47] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1581,(zp true [14,35,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [26,47,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3237,(zp false [6,9,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1031,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u76 76),Z1031,Z1031⟩,⟨Z1833,(zp true [19,35,37] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.1,(zp true [35,37,47] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3512,(zp false [17,18,39] [] 0 0 (by decide)),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(zb 51 3 (by decide)),(R (zp false [23,30,33] [] 0 0 (by decide)) u95 95),(R u8 Z148 8)⟩,⟨Z1254,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1254,Z1254⟩,⟨Z2051,(R (zp true [21,41,55] [] 0 0 (by decide)) u56 56),Z2051,Z2051⟩,⟨Z2833,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.2.1⟩,⟨Z1420,(zp true [14,22,35] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2242,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z2242,Z2242⟩,⟨bk107.2.2.2.1.1,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z967,(R (zp true [31,55] [32] 0 1 (by decide)) u56 56),Z967,Z967⟩,⟨Z1629,(zp true [14,38,62] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨(R Z2486 u80 80),(zp true [28,37,41] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3280,(zp false [6,27,63] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u76 76) u90 90),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1866,(zp true [19,47,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2666,(zp true [37,41,47] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3572,(zp false [17,24,63] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 2 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1148,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u76 76),Z1148,Z1148⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u126 126),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u8 Z309 8),(zb 59 0 (by decide)),(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),(R u8 Z309 8)⟩,⟨Z1313,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u76 76),Z1313,Z1313⟩,⟨(R Z2099 u72 72),(zp true [22,31,38] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2882,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2882,Z2882⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [21,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(zp true [14,26,28] [] 0 0 (by decide)),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2312 45),(R (zp true [26,28,55] [] 0 0 (by decide)) u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R (zp false [3,27,30] [] 0 0 (by decide)) u95 95),Z3105,Z3105⟩⟩,⟨⟨Z997,(zp true [38,62] [32] 0 1 (by decide)),Z997,Z997⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [19,21,47] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.1,(zp true [31,35,47] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3337,(zp false [9,17,57] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 1 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u85 Z1186 85),(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u70 Z1979 70),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2776,(zp false [3,23] [46] 0 1 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z363 8),(m.conC 6 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),(R u8 Z363 8)⟩,⟨Z1330,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1330,Z1330⟩,⟨Z2200,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2200,Z2200⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1537,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1537,Z1537⟩,⟨bk45.2.2.1.1.1,(zp true [26,37,62] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3176,(zp false [3,33,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z1019,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z1019,Z1019⟩,⟨Z1779,(zp true [19,26,31] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3464,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 47 2 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨Z1231,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u126 126),Z1231,Z1231⟩,⟨Z2025,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z2025,Z2025⟩,⟨Z2816,(zp false [6,63] [40] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z475,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z475⟩,⟨Z1395,(zp true [14,21,31] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [3,6,17] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z922,(zp true [28,31] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1585,(zp true [14,37,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3261 u95 95),(zp false [6,17,57] [] 0 0 (by decide)),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z1035,(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76),Z1035,Z1035⟩,⟨Z1841,(zp true [19,37,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3546,(zp false [17,23,27] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,(zb 53 1 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),Z161⟩,⟨Z1276,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u76 76) u124 124),Z1276,Z1276⟩,⟨Z2060,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z2060,Z2060⟩,⟨Z2839,(zp false [17,63] [40] 1 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u95 95),bk107.1.1.1.2.2.1⟩,⟨Z1425,(R (zp true [14,22,55] [] 0 0 (by decide)) u56 56),Z1425,Z1425⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z979,(zp true [35,38] [32] 0 1 (by decide)),Z979,Z979⟩,⟨(R u16 Z1633 16),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3300,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z3300,Z3300⟩⟩,⟨⟨Z1095,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨Z1876,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1876,Z1876⟩,⟨(R Z2675 u124 124),(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3579,(zp false [17,27,57] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 1 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1156,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u76 76) u90 90),Z1156,Z1156⟩,⟨Z1943,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1943,Z1943⟩,⟨Z2744,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2744,Z2744⟩⟩,⟨⟨Z345,(zb 59 3 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),Z345⟩,⟨Z1317,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u76 76),Z1317,Z1317⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2886,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z724,(zp true [21,47] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R Z1492 u21 21),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1492 u21 21),(R Z1492 u21 21)⟩,⟨bk109.1.2.2.1.2,(zp true [26,31,47] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z1001,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,21,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.1,(zp true [31,35,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3395,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 41 5 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R Z1199 u95 95),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u76 76),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z1986,(zp true [21,28,41] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R Z2784 u126 126),(zp false [3,39] [40] 1 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 62 4 (by decide)),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1365,(zp true [14,19,37] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2204,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z2204,Z2204⟩,⟨Z2947,(zp false [33,53] [40] 1 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1573,(zp true [14,31,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.1.2.1.2.1,(zp true [26,41,47] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3182,(zp false [3,39,57] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z1023,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1023,Z1023⟩,⟨Z1784,(zp true [19,31,37] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.2.1.2.2,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,⟨Z3491,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 0 (by decide)),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk65.2.1.2.1.2.1⟩,⟨Z1238,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1238,Z1238⟩,⟨Z2038,(zp true [21,35,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2820,(zp false [9,57] [46] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z484 u14 14)⟩,⟨(R Z1409 u95 95),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [3,6,39] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (zp true [28,55] [32] 0 1 (by decide)) u56 56),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1589,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨(R u16 Z2455 16),(R (zp true [28,31,55] [] 0 0 (by decide)) u56 56),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3265,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),Z3265,Z3265⟩⟩,⟨⟨Z1039,(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76),Z1039,Z1039⟩,⟨Z1850,(R (zp true [19,38,55] [] 0 0 (by decide)) u56 56),Z1850,Z1850⟩,⟨Z2642,(zp true [35,41,62] [] 0 0 (by decide)),Z2642,Z2642⟩,⟨Z3555,(zp false [17,23,51] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(zb 54 0 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R (R Z188 u72 72) u76 76)⟩,⟨Z1293,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1293,Z1293⟩,⟨Z2076,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z2076,Z2076⟩,⟨Z2870,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z568,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),Z568⟩,⟨Z1429,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1429,Z1429⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3063,(zp false [3,18,39] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R Z984 u81 81),(zp true [37,38] [32] 0 1 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u16 Z1639 16),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1113,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z1113,Z1113⟩,⟨Z1880,(zp true [21,22,26] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2679 u124 124),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3591,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 37 1 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z35⟩,⟨Z1167,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),Z1167,Z1167⟩,⟨Z1964,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1964,Z1964⟩,⟨(R Z2756 u56 56),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(m.conC 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R (R Z349 u69 69) u72 72)⟩,⟨Z1321,(R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u76 76) u124 124),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [22,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2890,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(zp true [22,31] [32] 0 1 (by decide)),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1521,(zp true [14,26,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.2.1.1,(R (zp true [26,35,55] [] 0 0 (by decide)) u56 56),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1005,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1005,Z1005⟩,⟨Z1755,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk113.1.2.2.1.1,(R (zp true [31,37,55] [] 0 0 (by decide)) u56 56),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3418,(zp false [9,24,27] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 42 3 (by decide)),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z1206,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z1206,Z1206⟩,⟨Z1990,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1990,Z1990⟩,⟨Z2801,(zp false [3,57] [46] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),bk1.2.2.2.2.1.2⟩,⟨Z1378,(R (zp true [14,19,55] [] 0 0 (by decide)) u56 56),Z1378,Z1378⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2958,(zp false [51,63] [46] 0 1 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z894,(zp true [26,28] [32] 0 1 (by decide)),Z894,Z894⟩,⟨Z1577,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk109.2.1.2.2.1,(zp true [26,41,62] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3220,(zp false [3,53,57] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z1027,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1027,Z1027⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,31,55] [] 0 0 (by decide)) u56 56),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.1,(R (zp true [31,55,62] [] 0 0 (by decide)) u56 56),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3498,(zp false [9,57,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 5 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨(R Z1248 u72 72),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u76 76) u124 124),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2047,(zp true [21,38,41] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2827,(zp false [17,23] [46] 0 1 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (zp true [11,59] [32] 0 1 (by decide)) u76 76) u124 124),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R (R Z509 u76 76) u90 90)⟩,⟨Z1414,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1414,Z1414⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk43.2.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z958,(zp true [31,37] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1593,(zp true [14,38,47] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨Z2482,(R (zp true [28,35,55] [] 0 0 (by decide)) u56 56),Z2482,Z2482⟩,⟨Z3271,(R (zp false [6,27,30] [] 0 0 (by decide)) u95 95),Z3271,Z3271⟩⟩,⟨⟨(R u85 Z1072 85),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u124 124),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1858,(zp true [19,41,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2653 u56 56),(R (zp true [35,55,62] [] 0 0 (by decide)) u56 56),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3564,(zp false [17,23,63] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(m.conC 3 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2081,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z2081,Z2081⟩,⟨Z2874,(R (zp false [23,29] [46] 0 0 (by decide)) u94 94),Z2874,Z2874⟩⟩,⟨⟨Z579,(zp true [19,35] [32] 0 1 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z579⟩,⟨Z1433,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1433,Z1433⟩,⟨bk107.2.1.2.1.2.1,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u90 90) u126 126),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3069,(zp false [3,23,39] [] 0 0 (by decide)),Z3069,Z3069⟩⟩,⟨⟨Z989,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z989,Z989⟩,⟨(R u16 Z1644 16),(R (zp true [14,55,62] [] 0 0 (by decide)) u56 56),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.2.2.1,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u126 126),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3318,(zp false [6,39,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u85 Z1125 85),(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1884,(zp true [21,22,37] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.2.1.1.1,(R (zp true [38,55,62] [] 0 0 (by decide)) u56 56),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,⟨Z3599,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 5 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1134,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1134,Z1134⟩,⟨Z1889,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨bk113.2.2.2.1.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u72 72),(zb 57 3 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R (R u70 (R Z296 u69 69) 70) u72 72)⟩,⟨Z1310,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u76 76) u124 124),Z1310,Z1310⟩,⟨Z2092,(zp true [22,28,47] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2879,(zp false [23,63] [40] 1 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.1.2.2.1.2.2,(zp true [26,28,31] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3076,(zp false [3,24,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z994,(R (zp true [38,55] [32] 0 1 (by decide)) u56 56),Z994,Z994⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp true [31,35,37] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3326,(zp false [9,17,27] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 2 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z1180,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),Z1180,Z1180⟩,⟨(R u70 Z1973 70),(zp true [21,26,41] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2764,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u126 126),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z360 8),(zb 61 3 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u95 95),(R u8 Z360 8)⟩,⟨Z1326,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),Z1326,Z1326⟩,⟨Z2178,(zp true [22,47,62] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2916,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z783 16),(zp true [22,47] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1530,(zp true [14,28,47] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R u109 Z2328 109),(zp true [26,37,47] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3169,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1016,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),Z1016,Z1016⟩,⟨Z1772,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(R (zp true [31,38,55] [] 0 0 (by decide)) u56 56),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3439,(zp false [9,27,57] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(m.conC 4 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨(R u8 Z1218 8),(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2020,(zp true [21,31,41] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2811 u56 56),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z455,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z455⟩,⟨Z1389,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1389,Z1389⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2970,(zp false [57,63] [40] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z906,(R (zp true [26,55] [32] 0 1 (by decide)) u56 56),Z906,Z906⟩,⟨Z1582,(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3238,(zp false [6,17,27] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z1032,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u124 124),Z1032,Z1032⟩,⟨Z1837,(R (zp true [19,35,55] [] 0 0 (by decide)) u56 56),Z1837,Z1837⟩,⟨bk113.2.1.2.1.1,(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3528,(zp false [17,18,51] [] 0 0 (by decide)),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 51 4 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u95 95),(R u8 Z158 8)⟩,⟨Z1255,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1255,Z1255⟩,⟨(R u8 Z2053 8),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2834,(zp false [17,51] [46] 0 1 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.1⟩,⟨Z1422,(zp true [14,22,37] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z968,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z968,Z968⟩,⟨Z1630,(zp true [14,41,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.1.1.1.2.2,(zp true [28,37,47] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3283,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3283,Z3283⟩⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1870,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1870,Z1870⟩,⟨Z2667,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z2667,Z2667⟩,⟨Z3574,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 4 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1153,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u76 76) u124 124),Z1153,Z1153⟩,⟨bk109.1.1.2.2.1,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R u8 Z310 8),(zb 59 1 (by decide)),(zp false [24,33,57] [] 0 0 (by decide)),(R u8 Z310 8)⟩,⟨Z1314,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),Z1314,Z1314⟩,⟨(R Z2100 u72 72),(zp true [22,31,47] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2883,(R (R (zp false [29,30] [40] 1 0 (by decide)) u94 94) u95 95),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [21,37] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1466,(zp true [14,26,31] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z998,(zp true [41,47] [32] 0 1 (by decide)),Z998,Z998⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,21,55] [] 0 0 (by decide)) u56 56),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [31,35,55] [] 0 0 (by decide)) u56 56),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3339,(zp false [9,17,63] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 41 2 (by decide)),(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.2.1.1.2.2⟩,⟨(R u85 Z1187 85),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u70 Z1982 70),(zp true [21,26,62] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2781 u126 126),(R (zp false [3,29] [40] 0 0 (by decide)) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 62 1 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1333,(zp true [14,19,28] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2201,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z2201,Z2201⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1540 u14 14),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3179,(zp false [3,39,51] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z1020,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1020,Z1020⟩,⟨Z1780,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,⟨bk113.1.2.1.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3465,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 4 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),bk65.2.1.2.1.2.2⟩,⟨Z1232,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1232,Z1232⟩,⟨Z2032,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨Z2817,(zp false [6,63] [40] 1 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z479,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z479⟩,⟨Z1400,(zp true [14,21,35] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [3,6,18] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(zp true [28,38] [32] 0 1 (by decide)),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1586,(zp true [14,37,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3262 u95 95),(zp false [6,17,63] [] 0 0 (by decide)),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z1036,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u90 90),Z1036,Z1036⟩,⟨Z1843,(R (zp true [19,37,55] [] 0 0 (by decide)) u56 56),Z1843,Z1843⟩,⟨Z2626,(zp true [35,38,62] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3547,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z165,(zb 53 2 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z165⟩,⟨Z1278,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),Z1278,Z1278⟩,⟨(R u8 Z2062 8),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2867,(zp false [17,63] [46] 0 1 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [30,39,51] [] 0 0 (by decide)) u95 95),bk107.1.1.1.2.2.2⟩,⟨Z1426,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1426,Z1426⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3047 u124 124),(zp false [3,17,63] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z980,(zp true [35,47] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1634,(zp true [14,41,62] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk49.1.1.2.2.2.2,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3310,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z3310,Z3310⟩⟩,⟨⟨Z1106,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z1106,Z1106⟩,⟨Z1877,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1877,Z1877⟩,⟨(R Z2676 u124 124),(zp true [37,47,62] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3582,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 35 2 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z1157,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1157,Z1157⟩,⟨Z1949,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1949,Z1949⟩,⟨Z2751,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z2751,Z2751⟩⟩,⟨⟨Z346,(zb 59 4 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z346⟩,⟨Z1318,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u124 124),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [22,37,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2887,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z730 16),(R (zp true [21,55] [32] 0 1 (by decide)) u56 56),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u85 Z1509 85),(R (zp true [14,26,55] [] 0 0 (by decide)) u56 56),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨bk109.2.1.1.2.1,(R (zp true [26,31,55] [] 0 0 (by decide)) u56 56),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1002,(zp true [41,62] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1731,(zp true [19,22,37] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.2,(zp true [31,37,38] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3399,(zp false [9,23,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 42 0 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1201,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u76 76) u124 124),Z1201,Z1201⟩,⟨(R u70 Z1987 70),(zp true [21,28,47] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2785 u126 126),(zp false [3,39] [46] 0 1 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zb 62 5 (by decide)),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1368,(zp true [14,19,38] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨Z2205,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z2205,Z2205⟩,⟨Z2952,(zp false [33,63] [40] 1 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1574,(zp true [14,31,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.2.2.1.1.1,(R (zp true [26,41,55] [] 0 0 (by decide)) u56 56),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3183,(zp false [3,39,63] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z1024,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1024,Z1024⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,31,38] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.1,(zp true [31,47,62] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3493,(R (zp false [9,30,33] [] 0 0 (by decide)) u95 95),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1240,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1240,Z1240⟩,⟨Z2043,(R (zp true [21,37,55] [] 0 0 (by decide)) u56 56),Z2043,Z2043⟩,⟨Z2821,(zp false [9,63] [40] 1 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u76 76),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z485 u14 14)⟩,⟨(R Z1411 u95 95),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2999,(zp false [3,6,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1590,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1590,Z1590⟩,⟨Z2456,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z2456,Z2456⟩,⟨Z3267,(zp false [6,23,57] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨Z1040,(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),Z1040,Z1040⟩,⟨Z1851,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1851,Z1851⟩,⟨Z2648,(R (zp true [35,47,55] [] 0 0 (by decide)) u56 56),Z2648,Z2648⟩,⟨Z3557,(zp false [17,23,53] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 54 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),(R (R Z189 u72 72) u76 76)⟩,⟨Z1296,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1296,Z1296⟩,⟨Z2077,(R (zp true [21,55,62] [] 0 0 (by decide)) u56 56),Z2077,Z2077⟩,⟨Z2871,(zp false [18,51] [46] 0 1 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z571 16),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(zp false [33,39,63] [] 0 0 (by decide)),(R u16 Z571 16)⟩,⟨Z1430,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1430,Z1430⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3064,(zp false [3,18,51] [] 0 0 (by decide)),Z3064,Z3064⟩⟩,⟨⟨(R Z985 u81 81),(zp true [37,41] [32] 0 1 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u16 Z1641 16),(zp true [14,47,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R Z3314 u126 126),(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R (R Z1119 u6 6) u21 21),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u76 76),(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1881,(zp true [21,22,28] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R Z2680 u124 124),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3593,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 37 3 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1168,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),Z1168,Z1168⟩,⟨(R Z1965 u6 6),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2757 u56 56),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(zb 61 0 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R (R Z350 u69 69) u72 72)⟩,⟨Z1322,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u76 76) u126 126),Z1322,Z1322⟩,⟨Z2155,(zp true [22,41,47] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2891,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(zp true [22,35] [32] 0 1 (by decide)),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1523,(zp true [14,28,31] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1006,(zp true [47,62] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1756,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3432,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,(zb 42 4 (by decide)),(R (zp false [18,30,53] [] 0 0 (by decide)) u95 95),Z88⟩,⟨(R u8 Z1207 8),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1996,(zp true [21,28,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2807,(zp false [3,63] [46] 0 1 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨Z1381,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1381,Z1381⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2959,(zp false [53,57] [40] 1 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z895,(zp true [26,37] [32] 0 1 (by decide)),Z895,Z895⟩,⟨Z1578,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp true [26,47,55] [] 0 0 (by decide)) u56 56),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3232,(zp false [3,53,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1028,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1028,Z1028⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.1,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3500,(zp false [17,18,23] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨(R Z1250 u72 72),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u76 76) u126 126),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2048,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z2048,Z2048⟩,⟨Z2828,(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),Z2828,Z2828⟩⟩,⟨⟨Z512,(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z512⟩,⟨Z1416,(zp true [14,21,62] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z959,(zp true [31,38] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1625,(R (zp true [14,38,55] [] 0 0 (by decide)) u56 56),Z1625,Z1625⟩,⟨(R Z2483 u80 80),(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3274,(zp false [6,27,39] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨(R u85 Z1077 85),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u126 126),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1859,(R (zp true [19,47,55] [] 0 0 (by decide)) u56 56),Z1859,Z1859⟩,⟨(R Z2654 u56 56),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3566,(zp false [17,24,27] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk1.2.2.2.1.1,(zb 54 5 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk1.2.2.2.1.1⟩,⟨(R (R Z1305 u81 81) u90 90),(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2083,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z2083,Z2083⟩,⟨Z2875,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z589,(zp true [19,37] [32] 0 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z589⟩,⟨Z1434,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1434,Z1434⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3070,(zp false [3,23,51] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z990,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z990,Z990⟩,⟨(R u16 Z1645 16),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3320,(zp false [6,51,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R u85 (R u70 Z1127 70) 85),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u90 90),(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨Z1885,(zp true [21,22,38] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.1,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3601,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(m.conC 11 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R u70 Z1137 70),(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1890,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z300,(zb 57 4 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z300⟩,⟨Z1311,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),Z1311,Z1311⟩,⟨(R Z2097 u72 72),(zp true [22,31,35] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2880,(zp false [23,63] [46] 0 1 (by decide)),Z2880,Z2880⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨bk45.1.2.2.1.1,(zp true [26,28,41] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3077,(zp false [3,24,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z995,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z995,Z995⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(zp true [19,21,26] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨Z2522,(zp true [31,35,38] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3328,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 3 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u95 95),bk1.1.2.1.1.2.1⟩,⟨Z1181,(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨Z1975,(zp true [21,26,47] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2772,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z2772,Z2772⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 61 4 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u95 95),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1327,(zp true [14,19,21] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2179,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z2179,Z2179⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [22,55] [32] 0 1 (by decide)) u56 56),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1532,(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),Z1532,Z1532⟩,⟨Z2329,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z2329,Z2329⟩,⟨Z3171,(zp false [3,33,39] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z1017,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1017,Z1017⟩,⟨Z1774,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1774,Z1774⟩,⟨bk113.1.2.2.1.2.2,(zp true [31,41,47] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3462,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 0 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z1223 u56 56),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u76 76),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2021,(zp true [21,31,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2812 u56 56),(zp false [6,53] [40] 1 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z459,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z459⟩,⟨Z1390,(zp true [14,21,26] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u43 Z2225 43),(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2971,(zp false [57,63] [40] 1 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z907,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z907,Z907⟩,⟨Z1583,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u126 126),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3258,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z1033,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u126 126),Z1033,Z1033⟩,⟨Z1838,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1838,Z1838⟩,⟨bk113.2.1.1.1.2.2,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3531,(zp false [17,18,53] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 51 5 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),(R u8 Z159 8)⟩,⟨Z1258,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1258,Z1258⟩,⟨(R u8 Z2056 8),(zp true [21,41,62] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2835,(zp false [17,53] [40] 1 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [30,33,51] [] 0 0 (by decide)) u95 95),bk107.1.1.2.1.2.1⟩,⟨Z1423,(zp true [14,22,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z969,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z969,Z969⟩,⟨(R u16 Z1631 16),(R (zp true [14,41,55] [] 0 0 (by decide)) u56 56),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.1.1.2.1,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3298,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z3298,Z3298⟩⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1873,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1873,Z1873⟩,⟨Z2670,(zp true [37,41,62] [] 0 0 (by decide)),Z2670,Z2670⟩,⟨Z3575,(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 5 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1154,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90),Z1154,Z1154⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2734,Z2734⟩⟩,⟨⟨Z320,(zb 59 2 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z320⟩,⟨Z1315,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),Z1315,Z1315⟩,⟨(R Z2101 u72 72),(R (zp true [22,31,55] [] 0 0 (by decide)) u56 56),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2884,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [21,38] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1467,(zp true [14,26,35] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.2.2.1,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk45.2.2.2.1.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z999,(R (zp true [41,55] [32] 0 1 (by decide)) u56 56),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3357,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 41 3 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R u85 Z1190 85),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u70 Z1984 70),(zp true [21,28,35] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2782 u126 126),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 62 2 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1360,(zp true [14,19,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2202,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z2202,Z2202⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1543 u14 14),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨bk45.2.1.2.2.1,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3180,(zp false [3,39,53] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z1021,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1021,Z1021⟩,⟨Z1781,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1781,Z1781⟩,⟨Z2574,(R (zp true [31,47,55] [] 0 0 (by decide)) u56 56),Z2574,Z2574⟩,⟨Z3488,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 10 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1234,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1234,Z1234⟩,⟨Z2034,(zp true [21,31,62] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨Z2818,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [11,47] [16] 0 0 (by decide)) u76 76),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R Z480 u14 14)⟩,⟨(R Z1407 u95 95),(zp true [14,21,37] [] 0 0 (by decide)),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [3,6,27] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(zp true [28,41] [32] 0 1 (by decide)),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1587,(zp true [14,37,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R Z3263 u95 95),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z1037,(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),Z1037,Z1037⟩,⟨Z1847,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1847,Z1847⟩,⟨Z2628,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z2628,Z2628⟩,⟨Z3551,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z177,(zb 53 4 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z177⟩,⟨Z1279,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1279,Z1279⟩,⟨(R u8 Z2064 8),(zp true [21,47,62] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2868,(zp false [18,23] [46] 0 1 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R Z559 u76 76),(zp true [14,47] [32] 0 1 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),(R Z559 u76 76)⟩,⟨Z1427,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1427,Z1427⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3057,(zp false [3,18,23] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨Z982,(R (zp true [35,55] [32] 0 1 (by decide)) u56 56),Z982,Z982⟩,⟨Z1636,(R (zp true [14,47,55] [] 0 0 (by decide)) u56 56),Z1636,Z1636⟩,⟨(R u49 Z2505 49),(zp true [28,41,62] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1108,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1108,Z1108⟩,⟨Z1878,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1878,Z1878⟩,⟨Z2677,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z2677,Z2677⟩,⟨Z3585,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 35 3 (by decide)),(R (zp false [18,23,30] [] 0 0 (by decide)) u95 95),bk65.1.2.1.1.1⟩,⟨Z1158,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),Z1158,Z1158⟩,⟨Z1955,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u90 90),Z1955,Z1955⟩,⟨Z2754,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z2754,Z2754⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(zb 59 5 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R (R Z347 u69 69) u72 72)⟩,⟨Z1319,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u126 126),Z1319,Z1319⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,37,55] [] 0 0 (by decide)) u56 56),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2888,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u85 Z1510 85),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1003,(R (zp true [47,55] [32] 0 1 (by decide)) u56 56),Z1003,Z1003⟩,⟨Z1742,(zp true [19,22,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.1,(zp true [31,37,41] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3413,(zp false [9,23,57] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 42 1 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1203,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u126 126),Z1203,Z1203⟩,⟨(R u70 Z1988 70),(R (zp true [21,28,55] [] 0 0 (by decide)) u56 56),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2786 u126 126),(zp false [3,51] [46] 0 1 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z406,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z406⟩,⟨Z1371,(zp true [14,19,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2206,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z2206,Z2206⟩,⟨Z2953,(zp false [33,63] [46] 0 1 (by decide)),Z2953,Z2953⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1575,(zp true [14,31,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.2.2.2.2,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3184,(zp false [3,51,53] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z1025,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1025,Z1025⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,31,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3495,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 2 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1242,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1242,Z1242⟩,⟨Z2044,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z2044,Z2044⟩,⟨Z2822,(zp false [17,18] [46] 0 1 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [11,59] [16] 0 0 (by decide)) u76 76) u124 124),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u78 Z492 78)⟩,⟨(R Z1412 u95 95),(R (zp true [14,21,55] [] 0 0 (by decide)) u56 56),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,6,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z941,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z941,Z941⟩,⟨Z1591,(zp true [14,37,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2475,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z2475,Z2475⟩,⟨Z3268,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z3268,Z3268⟩⟩,⟨⟨Z1041,(R (zp true [11,19,47] [] 0 0 (by decide)) u76 76),Z1041,Z1041⟩,⟨Z1853,(zp true [19,38,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2650 u56 56),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3559,(zp false [17,23,54] [] 0 0 (by decide)),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 54 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R Z190 u72 72)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u76 76),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2078,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2078,Z2078⟩,⟨Z2872,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z576 16),(zp true [14,62] [32] 0 1 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨Z1431,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1431,Z1431⟩,⟨bk43.2.2.1.1.1,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3065,(zp false [3,18,53] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R Z986 u81 81),(zp true [37,47] [32] 0 1 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u16 Z1642 16),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.1.2.2,(zp true [28,47,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R Z3315 u124 124),(R (zp false [6,30,63] [] 0 0 (by decide)) u95 95),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u85 Z1122 85),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u76 76) u124 124),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1882,(zp true [21,22,31] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2681,(R (zp true [38,47,55] [] 0 0 (by decide)) u56 56),Z2681,Z2681⟩,⟨Z3595,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 4 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u85 Z1175 85),(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u76 76) u90 90),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1966 u6 6),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2759,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2759,Z2759⟩⟩,⟨⟨(R Z352 u69 69),(zb 61 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R Z352 u69 69)⟩,⟨Z1323,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u76 76),Z1323,Z1323⟩,⟨Z2175,(R (zp true [22,47,55] [] 0 0 (by decide)) u56 56),Z2175,Z2175⟩,⟨Z2892,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(zp true [22,37] [32] 0 1 (by decide)),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1524,(zp true [14,28,35] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.1.2.1.2.1,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1007,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u124 124),Z1007,Z1007⟩,⟨Z1768,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3433,(zp false [9,24,57] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 44 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u8 Z1209 8),(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2006,(zp true [21,31,35] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2808 u56 56),(zp false [6,9] [40] 1 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [11,25] [32] 0 1 (by decide)) u76 76) u90 90),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨Z1383,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2962,(zp false [53,57] [46] 0 1 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z900,(zp true [26,38] [32] 0 1 (by decide)),Z900,Z900⟩,⟨Z1579,(zp true [14,31,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3234,(zp false [3,57,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1029,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1029,Z1029⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3501,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,(zb 51 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z139⟩,⟨(R Z1251 u72 72),(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2049,(zp true [21,38,62] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2830,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.1⟩,⟨Z1417,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1417,Z1417⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z960,(zp true [31,41] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1627,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨(R Z2484 u80 80),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3276,(zp false [6,27,53] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨(R u85 Z1083 85),(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1862,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1862,Z1862⟩,⟨Z2660,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2660,Z2660⟩,⟨Z3569,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(m.conC 9 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1306 u81 81),(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2086,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z2086,Z2086⟩,⟨Z2876,(zp false [23,51] [46] 0 1 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [19,38] [32] 0 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1435,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1435,Z1435⟩,⟨bk45.1.2.2.2.2.2,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3073,(zp false [3,23,53] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z991,(zp true [37,62] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1669,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1669,Z1669⟩,⟨bk113.1.2.1.1.1,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3322,(zp false [6,57,63] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1128 85),(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1886,(zp true [21,22,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.1.2.2,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3602,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 33 1 (by decide)),(zp false [17,39,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u70 Z1140 70),(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk45.1.1.2.2.1,(zp true [21,22,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R u8 Z308 8),(m.conC 2 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u8 Z308 8)⟩,⟨Z1312,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1312,Z1312⟩,⟨(R Z2098 u72 72),(zp true [22,31,37] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2881,(zp false [24,57] [46] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [19,62] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨bk45.1.2.1.2.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3078,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨Z996,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z996,Z996⟩,⟨(R (R Z1676 u80 80) u95 95),(zp true [19,21,31] [] 0 0 (by decide)),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk49.1.2.1.2.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3335,(zp false [9,17,53] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 41 0 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1184,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨(R u70 Z1976 70),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2773,(zp false [3,17] [46] 0 1 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 62 0 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1329,(zp true [14,19,22] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨Z2197,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z2197,Z2197⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1534,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1534,Z1534⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3173,(zp false [3,33,57] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z1018,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1018,Z1018⟩,⟨Z1778,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1778,Z1778⟩,⟨bk113.2.1.1.1.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3463,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 47 1 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1229,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u76 76) u124 124),Z1229,Z1229⟩,⟨Z2022,(R (zp true [21,31,55] [] 0 0 (by decide)) u56 56),Z2022,Z2022⟩,⟨Z2815,(zp false [6,54] [40] 1 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z469,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z469⟩,⟨Z1394,(zp true [14,21,28] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [57,63] [46] 0 1 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z908,(zp true [26,62] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1584,(zp true [14,35,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp true [26,55,62] [] 0 0 (by decide)) u56 56),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R Z3260 u95 95),(zp false [6,17,39] [] 0 0 (by decide)),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z1034,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1034,Z1034⟩,⟨Z1840,(zp true [19,35,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3545,(zp false [17,18,63] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 53 0 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),(R u8 Z160 8)⟩,⟨Z1275,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u76 76),Z1275,Z1275⟩,⟨(R u8 Z2058 8),(R (zp true [21,47,55] [] 0 0 (by decide)) u56 56),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2836,(zp false [17,53] [46] 0 1 (by decide)),Z2836,Z2836⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [30,33,57] [] 0 0 (by decide)) u95 95),bk107.1.1.1.2.1.2⟩,⟨Z1424,(zp true [14,22,47] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z971,(zp true [31,62] [32] 0 1 (by decide)),Z971,Z971⟩,⟨Z1632,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1632,Z1632⟩,⟨bk49.1.1.1.2.2.1,(zp true [28,41,47] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3299,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z3299,Z3299⟩⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1875,(R (zp true [19,55,62] [] 0 0 (by decide)) u56 56),Z1875,Z1875⟩,⟨Z2673,(R (zp true [37,47,55] [] 0 0 (by decide)) u56 56),Z2673,Z2673⟩,⟨Z3578,(zp false [17,27,39] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 0 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1155,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),Z1155,Z1155⟩,⟨(R Z1939 u69 69),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R Z1939 u69 69),(R Z1939 u69 69)⟩,⟨Z2742,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z2742,Z2742⟩⟩,⟨⟨Z343,(m.conC 8 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),Z343⟩,⟨Z1316,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1316,Z1316⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2885,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [21,41] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1489,(zp true [14,26,41] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.1.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk45.2.2.2.1.1,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1000,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3359,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 41 4 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1193,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨(R u70 Z1985 70),(zp true [21,28,37] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2783,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z372 8),(zb 62 3 (by decide)),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),(R u8 Z372 8)⟩,⟨Z1361,(zp true [14,19,35] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2203,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z2203,Z2203⟩,⟨Z2946,(R (zp false [30,63] [40] 0 0 (by decide)) u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1545 u14 14),(zp true [14,31,37] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk45.2.1.2.2.2.1,(zp true [26,38,62] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3181,(zp false [3,39,54] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z1022,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),Z1022,Z1022⟩,⟨Z1782,(zp true [19,31,35] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3489,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 5 (by decide)),(zp false [23,27,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1236,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1236,Z1236⟩,⟨Z2035,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z2035,Z2035⟩,⟨Z2819,(zp false [9,53] [40] 1 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z483,(R (zp true [11,47] [32] 0 0 (by decide)) u76 76),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z483⟩,⟨(R Z1408 u95 95),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z932 u81 81),(zp true [28,47] [32] 0 1 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1588,(R (zp true [14,37,55] [] 0 0 (by decide)) u56 56),Z1588,Z1588⟩,⟨Z2435,(zp true [28,31,47] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3264,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z1038,(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),Z1038,Z1038⟩,⟨Z1849,(zp true [19,37,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2636,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z2636,Z2636⟩,⟨Z3553,(zp false [17,23,39] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z183,(zb 53 5 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z183⟩,⟨Z1292,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1292,Z1292⟩,⟨(R u8 Z2067 8),(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u124 124),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2869,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z566 16),(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),(R (zp false [30,53,63] [] 0 0 (by decide)) u95 95),(R u16 Z566 16)⟩,⟨Z1428,(zp true [14,22,62] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3061,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R Z983 u81 81),(zp true [35,62] [32] 0 1 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u16 Z1637 16),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.1,(R (zp true [28,47,55] [] 0 0 (by decide)) u56 56),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R (R Z3312 u124 124) u126 126),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1110,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1110,Z1110⟩,⟨Z1879,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u126 126),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3589,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(zb 37 0 (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1166,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u76 76) u90 90),Z1166,Z1166⟩,⟨Z1960,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1960,Z1960⟩,⟨(R Z2755 u56 56),(R (zp true [47,55,62] [] 0 0 (by decide)) u56 56),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(m.conC 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R (R Z348 u69 69) u72 72)⟩,⟨Z1320,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1320,Z1320⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2889,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z2889,Z2889⟩⟩,⟨⟨Z750,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z750,Z750⟩,⟨(R (R Z1515 u94 94) u95 95),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk109.1.2.1.2.2.2,(zp true [26,31,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1004,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z1004,Z1004⟩,⟨Z1754,(R (zp true [19,22,55] [] 0 0 (by decide)) u56 56),Z1754,Z1754⟩,⟨bk49.1.2.1.1.2.2,(zp true [31,37,47] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3417,(zp false [9,23,63] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 42 2 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨(R u8 Z1204 8),(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1989 70),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2787,(zp false [3,53] [40] 1 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),bk1.2.2.2.2.2.1⟩,⟨Z1377,(zp true [14,19,47] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2956,(zp false [39,53] [40] 1 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z883,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z883,Z883⟩,⟨Z1576,(R (zp true [14,31,55] [] 0 0 (by decide)) u56 56),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3211,(zp false [3,51,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1026,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1026,Z1026⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,31,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u126 126),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3496,(zp false [9,51,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 4 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z1245,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u76 76),Z1245,Z1245⟩,⟨Z2046,(zp true [21,37,62] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2823,(zp false [17,23] [40] 1 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [11,59] [32] 0 0 (by decide)) u76 76) u124 124),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u78 Z503 78)⟩,⟨Z1413,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1413,Z1413⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z957,(zp true [31,35] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1592,(zp true [14,38,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2478,(zp true [28,31,62] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3270,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z3270,Z3270⟩⟩,⟨⟨(R u85 Z1070 85),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u76 76),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1856,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1856,Z1856⟩,⟨(R Z2651 u56 56),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u126 126),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3563,(zp false [17,23,57] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(zb 54 3 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u76 76) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2080,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z2080,Z2080⟩,⟨Z2873,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),(zp false [39,53,63] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨Z1432,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1432,Z1432⟩,⟨bk107.2.1.2.1.2.2,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u124 124),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3067,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z988 u81 81),(R (zp true [37,55] [32] 0 1 (by decide)) u56 56),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1643,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u126 126),Z1643,Z1643⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R (R Z3316 u124 124) u126 126),(zp false [6,39,53] [] 0 0 (by decide)),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u85 (R u70 Z1124 70) 85),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨Z1883,(zp true [21,22,35] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3598,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 0 (by decide)),(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),bk1.1.2.1.2.1.1⟩,⟨(R u85 Z1177 85),(R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u90 90) u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1967 u6 6),(zp true [21,26,37] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2760 u56 56),(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u124 124) u126 126),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(m.conC 7 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1324,(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u124 124) u126 126),Z1324,Z1324⟩,⟨Z2176,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨Z2893,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z776 u95 95),(zp true [22,38] [32] 0 1 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1526,(zp true [14,28,37] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk109.1.2.1.1.2,(zp true [26,35,62] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3153 u126 126),(R (zp false [3,30,33] [] 0 0 (by decide)) u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1008,(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u126 126),Z1008,Z1008⟩,⟨Z1769,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1769,Z1769⟩,⟨bk113.1.2.1.2.2.1,(zp true [31,37,62] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3434,(zp false [9,24,63] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 44 1 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk1.2.1.1.2.2.2⟩,⟨(R u8 Z1213 8),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2017,(zp true [21,31,37] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2809 u56 56),(zp false [6,17] [40] 1 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.2.1⟩,⟨Z1385,(zp true [14,19,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2965,(zp false [53,63] [40] 1 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z904,(zp true [26,41] [32] 0 1 (by decide)),Z904,Z904⟩,⟨Z1580,(zp true [14,35,41] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3236,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩,⟨⟨Z1030,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1030,Z1030⟩,⟨bk107.1.2.1.1.1,(zp true [19,31,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.2.1,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3506,(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,(zb 51 2 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z141⟩,⟨(R Z1253 u72 72),(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2050,(zp true [21,41,47] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2831,(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.2.2⟩,⟨Z1419,(zp true [14,22,31] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u107 Z2241 107),(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z962,(zp true [31,47] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u16 Z1628 16),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2485 u80 80),(zp true [28,35,62] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3277,(zp false [6,27,57] [] 0 0 (by decide)),Z3277,Z3277⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1863,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1863,Z1863⟩,⟨Z2661,(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),Z2661,Z2661⟩,⟨Z3570,(zp false [17,24,57] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),(zb 56 0 (by decide)),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1308,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1308,Z1308⟩,⟨Z2087,(zp true [22,26,41] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2877,(zp false [23,53] [40] 1 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [19,41] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1437,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1437,Z1437⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3074,(zp false [3,23,57] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z992,(zp true [38,41] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3324,(zp false [9,17,23] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R u85 (R u70 Z1131 70) 85),(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨Z1887,(zp true [21,22,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u56 56),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3606,(R (zp false [17,30,63] [] 0 0 (by decide)) u95 95),Z3606,Z3606⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
