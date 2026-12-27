import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s20713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065222279222) (lf 57349) (lf 57349)) (node (lf 66524279021593) (lf 9298276000423524368428) (lf 66524279021593) (lf 66524279021593)) (node (lf 132506789159081) (lf 129754184122416) (lf 132506789159081) (lf 132506789159081)) (lf 3318163)) (node (node (lf 114361021636744) (lf 864785690750451736) (lf 114361021636744) (lf 114361021636744)) (node (lf 15369576645) (lf 113255335444538) (lf 15369576645) (lf 15369576645)) (node (lf 132507192107185) (lf 8560118002699601379364) (lf 132507192107185) (lf 132507192107185)) (lf 136352529252472)) (node (node (lf 97318121808009) (lf 94561892663326) (lf 97318121808009) (lf 97318121808009)) (node (lf 15101206729) (lf 8560036922513145774088) (lf 15101206729) (lf 15101206729)) (node (lf 8389615675) (lf 1098979471933276216) (lf 8389615675) (lf 8389615675)) (lf 864785697394393132)) (node (node (lf 26941189365801) (lf 7084369471799921393704) (lf 26941189365801) (lf 26941189365801)) (node (lf 17181712600) (lf 114354578489356) (lf 17181712600) (lf 17181712600)) (lf 3440927) (lf 138551552344148))) (node (node (node (lf 9597689991) (lf 927847086018904128) (lf 9597689991) (lf 9597689991)) (node (lf 11584834534455804051498) (lf 1135012667535654958) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 68727060930667) (lf 12751192124) (lf 68727060930667) (lf 68727060930667)) (lf 3162479)) (node (node (lf 1288081174635470862) (lf 864791188308672536) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57729259970569) (lf 927847081992372288) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662515) (lf 7010528451209908797478) (lf 16443662515) (lf 16443662515)) (lf 123151745048600)) (node (node (lf 15704875170) (lf 100059450884126) (lf 15704875170) (lf 15704875170)) (node (lf 974937) (lf 1153025967338799112) (lf 974937) (lf 974937)) (node (lf 17181884654) (lf 1071971067906097212) (lf 17181884654) (lf 17181884654)) (lf 100066497347638)) (node (node (lf 132504104607913) (lf 8265042157312772997160) (lf 132504104607913) (lf 132504104607913)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283)) (lf 3244331) (lf 9664364568))) (node (node (node (lf 110512261177481) (lf 131951059927124) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638576148527) (lf 7379562420672666271798) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980484269) (lf 130855843250256) (lf 16980484269) (lf 16980484269)) (lf 3539321)) (node (node (lf 1026915284316102818) (lf 105558753935384) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8560262142083443769480) (lf 9150593976835685220424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135043461982863588) (lf 8707655929791062081578) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10939219998)) (node (node (lf 59927477755949) (lf 1080969471201902622) (lf 59927477755949) (lf 59927477755949)) (node (lf 8120901717) (lf 2097164) (lf 8120901717) (lf 8120901717)) (lf 141304224751841) (lf 123156241842234)) (node (node (lf 1515685) (lf 1135001672419229740) (lf 1515685) (lf 1515685)) (node (lf 15906676933) (lf 11006345252) (lf 15906676933) (lf 15906676933)) (lf 3506491) (lf 136349106503710))) (node (node (node (lf 25840603750411) (lf 136347495153688) (lf 25840603750411) (lf 25840603750411)) (node (lf 1441187619047669808) (lf 9298167919530025418806) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 62129856946281) (lf 1153012775078117412) (lf 62129856946281) (lf 62129856946281)) (lf 94568939913260)) (node (node (lf 22542605918217) (lf 136347495596056) (lf 22542605918217) (lf 22542605918217)) (node (lf 130855776862350) (lf 74770817318920) (lf 130855776862350) (lf 130855776862350)) (node (lf 13872496543863466164280) (lf 1153035865225297962) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 92369915953192)) (node (node (lf 129754184655012) (lf 774711498777133096) (lf 129754184655012) (lf 129754184655012)) (node (lf 12765696389844770111562) (lf 855777391849848844) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3227913) (lf 1135014321366990912)) (node (node (lf 100617327796375) (lf 864785692092792876) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076870068535266164902) (lf 96768432144426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457353) (lf 900814493138354220)))) (node (node (node (node (lf 1335431) (lf 1008906381753581622) (lf 1335431) (lf 1335431)) (node (lf 12416639145) (lf 1080963973643681838) (lf 12416639145) (lf 12416639145)) (node (lf 8855486620552901755048) (lf 11945869362) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473761)) (node (node (lf 2080563219) (lf 1080958476085461016) (lf 2080563219) (lf 2080563219)) (node (lf 15503794375) (lf 123151745450042) (lf 15503794375) (lf 15503794375)) (node (lf 141303419363505) (lf 936838887815741476) (lf 141303419363505) (lf 141303419363505)) (lf 107213658325016)) (node (node (lf 128105521225897) (lf 1008900880973791262) (lf 128105521225897) (lf 128105521225897)) (node (lf 16174948497) (lf 7010564463514253410312) (lf 16174948497) (lf 16174948497)) (node (lf 14020088513050675347548) (lf 1153051259327840312) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 1008913530458210348)) (node (node (lf 62125695688745) (lf 9297978760649094119464) (lf 62125695688745) (lf 62125695688745)) (node (lf 106994141370981130044981282) (lf 17180360716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789) (lf 1117024662070427760))) (node (node (node (lf 10134610055) (lf 1116998270368809024) (lf 10134610055) (lf 10134610055)) (node (lf 68723839311931) (lf 123151745450030) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175177963) (lf 15838576700) (lf 16175177963) (lf 16175177963)) (lf 3408241)) (node (node (lf 352291) (lf 1116992771199516696) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 1080969471202066496) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727329415253) (lf 1153022670817132582) (lf 68727329415253) (lf 68727329415253)) (lf 131952334995480)) (node (node (lf 26941055131661) (lf 1008906378532012062) (lf 26941055131661) (lf 26941055131661)) (node (lf 581655) (lf 78069352218636) (lf 581655) (lf 581655)) (node (lf 16510730430) (lf 140753326932028) (lf 16510730430) (lf 16510730430)) (lf 1008906383028650038)) (node (node (lf 1080969475564863656) (lf 1080956277062533160) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7852597349) (lf 765690006005432334) (lf 7852597349) (lf 7852597349)) (lf 3359023) (lf 138548129792024))) (node (node (node (lf 109962438246537) (lf 1117015862554853472) (lf 109962438246537) (lf 109962438246537)) (node (lf 11732417495893935570990) (lf 8855301946572114755638) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 13503521126143666995278) (lf 130857453863016) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 1135012667535654936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1704132) (lf 8855446074954330406990) (lf 1704132) (lf 1704132)) (node (lf 2040055) (lf 828755793951522858) (lf 2040055) (lf 2040055)) (lf 109964249595934)) (node (node (lf 59926403915789) (lf 109956800512030) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510288921) (lf 828752495148040204) (lf 6510288921) (lf 6510288921)) (lf 141304224555201) (lf 136350381572154)) (node (node (lf 134152768077988) (lf 8264961094718503436332) (lf 134152768077988) (lf 134152768077988)) (node (lf 7449944167) (lf 129753378816036) (lf 7449944167) (lf 7449944167)) (lf 3375425) (lf 819747500822282280))) (node (node (node (lf 113809185431687) (lf 92362869375000) (lf 113809185431687) (lf 113809185431687)) (node (lf 141300197695665) (lf 927847081589604410) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856913457) (lf 765702100633337892) (lf 62129856913457) (lf 62129856913457)) (lf 10939924538)) (node (node (lf 57728185999399) (lf 1135030259721961496) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 114358336749576) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872496542763149099064) (lf 1062946276330930224) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 927833893154439208)) (node (node (lf 61026184060967) (lf 774711500521963560) (lf 61026184060967) (lf 61026184060967)) (node (lf 794719) (lf 140748897206284) (lf 794719) (lf 794719)) (lf 3195149) (lf 1080973874818842696)) (node (node (lf 9076626847213796245654) (lf 9298023798844391161900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66528037642281) (lf 104465013653546) (lf 66528037642281) (lf 66528037642281)) (lf 3293521) (lf 1080958478233501740)))) (node (node (node (node (lf 2483101701) (lf 105562780467258) (lf 2483101701) (lf 2483101701)) (node (lf 16711688377) (lf 5637619758) (lf 16711688377) (lf 16711688377)) (node (lf 7315742795) (lf 17181327410) (lf 7315742795) (lf 7315742795)) (lf 3162467)) (node (node (lf 1261038683667218440) (lf 3892690968) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8486430125394151096454) (lf 1117015860944044090) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141303419347121) (lf 140748494700580) (lf 141303419347121) (lf 141303419347121)) (lf 13086703640)) (node (node (lf 8560118005452542083208) (lf 100059182383134) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8855446076609906933904) (lf 1153022668803866632) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140754468897004) (lf 1062953972912341052) (lf 140754468897004) (lf 140754468897004)) (lf 13086703662)) (node (node (lf 62126769446953) (lf 1008898681950650408) (lf 62126769446953) (lf 62126769446953)) (node (lf 1876163) (lf 140753058463756) (lf 1876163) (lf 1876163)) (lf 3162407) (lf 92368640737304))) (node (node (node (lf 13356032135) (lf 1008916277358231624) (lf 13356032135) (lf 13356032135)) (node (lf 1423205656265465900) (lf 1135043453861691438) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 139104396091621) (lf 127556100358206) (lf 139104396091621) (lf 139104396091621)) (lf 3506545)) (node (node (lf 1400995) (lf 113254932627480) (lf 1400995) (lf 1400995)) (node (lf 128107668906181) (lf 9150666030031676768320) (lf 128107668906181) (lf 128107668906181)) (node (lf 13724936101522781798484) (lf 1044926379994873894) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 138551552344088)) (node (node (lf 59926403964965) (lf 105557411708958) (lf 59926403964965) (lf 59926403964965)) (node (lf 2023641) (lf 11811553292) (lf 2023641) (lf 2023641)) (node (lf 17249050817) (lf 1153055660595642472) (lf 17249050817) (lf 17249050817)) (lf 1116992774085738550)) (node (node (lf 1466419) (lf 819749693805674540) (lf 1466419) (lf 1466419)) (node (lf 7315693605) (lf 936826793187835918) (lf 7315693605) (lf 7315693605)) (lf 3309875) (lf 100065222246430))) (node (node (node (lf 5033287691) (lf 1135043455203901560) (lf 5033287691) (lf 5033287691)) (node (lf 35738356260921) (lf 8855337975369133785142) (lf 35738356260921) (lf 35738356260921)) (node (lf 13503521126143398363182) (lf 17181802604) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3539325)) (node (node (lf 127005875298439) (lf 1080973869248479256) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028331806735) (lf 1135043453861691476) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880247) (lf 936842186350624810) (lf 16577880247) (lf 16577880247)) (lf 131954482479134)) (node (node (lf 97318390292645) (lf 1135017065582231582) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101272265) (lf 1062939679260966924) (lf 15101272265) (lf 15101272265)) (lf 9482761497348356702400) (lf 900827140743299136)) (node (node (lf 34638307680295) (lf 864785690750566444) (lf 34638307680295) (lf 34638307680295)) (node (lf 6912794663) (lf 101166210285606) (lf 6912794663) (lf 6912794663)) (lf 3506497) (lf 1008898685172187176))) (node (node (node (lf 13825597574) (lf 92364614205464) (lf 13825597574) (lf 13825597574)) (node (lf 140750441922736) (lf 1116998268757737530) (lf 140750441922736) (lf 140750441922736)) (node (lf 62129454063665) (lf 8781415881189735350308) (lf 62129454063665) (lf 62129454063665)) (lf 109964250185800)) (node (node (lf 57727112224777) (lf 92362064068638) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206735) (lf 6125057697579801018376) (lf 15101206735) (lf 15101206735)) (node (lf 141303956185305) (lf 1153049059767681072) (lf 141303956185305) (lf 141303956185305)) (lf 1080971124227833896)) (node (node (lf 61026049810471) (lf 9297933724652820332584) (lf 61026049810471) (lf 61026049810471)) (node (lf 12986944728738600517712) (lf 140749299908620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326223) (lf 1008919577168183374)) (node (node (lf 35737953558553) (lf 9150512896649229615148) (lf 35737953558553) (lf 35737953558553)) (node (lf 136905372803303) (lf 129753781469226) (lf 136905372803303) (lf 136905372803303)) (lf 3473749) (lf 9664151598)))) (node (node (node (node (lf 4630814725) (lf 131951059927098) (lf 4630814725) (lf 4630814725)) (node (lf 34638710399027) (lf 900825483422728238) (lf 34638710399027) (lf 34638710399027)) (node (lf 15906726059) (lf 127555697705016) (lf 15906726059) (lf 15906726059)) (lf 3195245)) (node (node (lf 10330573028832560988168) (lf 123151745138712) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729796874311) (lf 1135043453861691450) (lf 57729796874311) (lf 57729796874311)) (node (lf 141303419117745) (lf 1153051257985663012) (lf 141303419117745) (lf 141303419117745)) (lf 109964249595928)) (node (node (lf 32438747504683) (lf 5637521438) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308438262711230546) (lf 1044909887320457224) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140754468897004) (lf 1044942872669356092) (lf 140754468897004) (lf 140754468897004)) (lf 123158389325870)) (node (node (lf 106114751766673) (lf 864783493069537320) (lf 106114751766673) (lf 106114751766673)) (node (lf 1892547) (lf 101164599672846) (lf 1892547) (lf 1892547)) (lf 3309863) (lf 9664151576))) (node (node (node (lf 9740205152082650513412) (lf 113259362025550) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35738356244511) (lf 1008906378532044854) (lf 35738356244511) (lf 35738356244511)) (node (lf 16175177901) (lf 114362363281476) (lf 16175177901) (lf 16175177901)) (lf 3408249)) (node (node (lf 88255274378863047984037892) (lf 136347495383064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013001) (lf 9298086864632337252424) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104933028069) (lf 1153035864956862502) (lf 139104933028069) (lf 139104933028069)) (lf 107213926793246)) (node (node (lf 33538393350181) (lf 131948912001054) (lf 33538393350181) (lf 33538393350181)) (node (lf 135254427353238) (lf 13959299084) (lf 135254427353238) (lf 135254427353238)) (lf 17248952545) (lf 109962102112314)) (node (node (lf 16443187379) (lf 94563637510188) (lf 16443187379) (lf 16443187379)) (node (lf 16443580645) (lf 1153052356020912142) (lf 16443580645) (lf 16443580645)) (lf 3178809) (lf 113259361976350))) (node (node (node (lf 147337511018506) (lf 3892559896) (lf 147337511018506) (lf 147337511018506)) (node (lf 11806208975238779568176) (lf 1080963973643927606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040943823) (lf 6567788577942053109796) (lf 16040943823) (lf 16040943823)) (lf 13087408152)) (node (node (lf 8486322021408760414342) (lf 1080977167783411736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967695) (lf 2097235) (lf 131405666967695) (lf 131405666967695)) (node (lf 2039929) (lf 140748897353770) (lf 2039929) (lf 2039929)) (lf 878296496611885096)) (node (node (lf 96768634470564) (lf 1117024657037197342) (lf 96768634470564) (lf 96768634470564)) (node (lf 778333) (lf 792726996127137804) (lf 778333) (lf 778333)) (lf 3350935) (lf 1008911880586788928)) (node (node (lf 105015777091751) (lf 1116987273641410604) (lf 105015777091751) (lf 105015777091751)) (node (lf 15638257831) (lf 127554489745446) (lf 15638257831) (lf 15638257831)) (lf 3195205) (lf 94567664042028))) (node (node (node (lf 96766755192968) (lf 1134999473395925016) (lf 96766755192968) (lf 96766755192968)) (node (lf 1614019) (lf 1008916274136809530) (lf 1614019) (lf 1614019)) (node (lf 13577312605488242360368) (lf 1153018272636338212) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 123156242235488)) (node (node (lf 97318121824393) (lf 1080956277062172702) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912858284177) (lf 1153011673687425032) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445854497302812229816) (lf 8560145031993947045938) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 819749701120606252)) (node (node (lf 34637770711055) (lf 92364614254632) (lf 34637770711055) (lf 34637770711055)) (node (lf 1585320401457315920) (lf 1062950674377408524) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490073) (lf 123156241842260)) (node (node (lf 66524279136281) (lf 8855446056262632734764) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904835899561) (lf 11811651632) (lf 136904835899561) (lf 136904835899561)) (lf 3424599) (lf 123154966773806))))) (node (node (node (node (node (lf 90117) (lf 864791193677463606) (lf 90117) (lf 90117)) (node (lf 11511308769138242404392) (lf 100059450884142) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 136904835670185) (lf 130853695766576) (lf 136904835670185) (lf 136904835670185)) (lf 3375457)) (node (node (lf 1237015) (lf 900814488306286616) (lf 1237015) (lf 1237015)) (node (lf 125357748953282) (lf 1080977167783411770) (lf 125357748953282) (lf 125357748953282)) (node (lf 141303419363561) (lf 8707691955289546227748) (lf 141303419363561) (lf 141303419363561)) (lf 138551552508028)) (node (node (lf 128104984289445) (lf 864785690750451742) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027399313) (lf 1153012773199069192) (lf 14027399313) (lf 14027399313)) (node (lf 8255332411) (lf 140749836877880) (lf 8255332411) (lf 8255332411)) (lf 878307491996762156)) (node (node (lf 35737416622125) (lf 819747496795750440) (lf 35737416622125) (lf 35737416622125)) (node (lf 17181712592) (lf 127550328635404) (lf 17181712592) (lf 17181712592)) (lf 3473695) (lf 1080987068958376032))) (node (node (node (lf 10134560903) (lf 105562780631104) (lf 10134560903) (lf 10134560903)) (node (lf 11585104751533025091634) (lf 927851479636181038) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68727060930605) (lf 13153894460) (lf 68727060930605) (lf 68727060930605)) (lf 3211631)) (node (node (lf 10551960982613777367054) (lf 100061195714584) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874249) (lf 8265069192104676802624) (lf 57729796874249) (lf 57729796874249)) (node (lf 135256306770098) (lf 792724797909237798) (lf 135256306770098) (lf 135256306770098)) (lf 123156241842200)) (node (node (lf 1417261) (lf 864791188308672542) (lf 1417261) (lf 1417261)) (node (lf 729111) (lf 1153049057083326472) (lf 729111) (lf 729111)) (node (lf 17181884606) (lf 140751447654460) (lf 17181884606) (lf 17181884606)) (lf 107214597996598)) (node (node (lf 132503030800529) (lf 9298059825442386935848) (lf 132503030800529) (lf 132503030800529)) (node (lf 1990851) (lf 738668408241160206) (lf 1990851) (lf 1990851)) (lf 3309867) (lf 123154966773784))) (node (node (node (lf 92368641532038) (lf 136349106503764) (lf 92368641532038) (lf 92368641532038)) (node (lf 34638576148511) (lf 7600923349557583544374) (lf 34638576148511) (lf 34638576148511)) (node (lf 9298240007368016167084) (lf 134154378182736) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3187075)) (node (node (lf 1368103) (lf 1008911876090232856) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 9298167929425630068808) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2023543) (lf 1153018273038991402) (lf 2023543) (lf 2023543)) (lf 13086703646)) (node (node (lf 59926672416781) (lf 1116998268757737502) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973385241) (lf 765702099425329164) (lf 5973385241) (lf 5973385241)) (lf 141304224751809) (lf 123158389325882)) (node (node (lf 16443187365) (lf 819749694074175532) (lf 16443187365) (lf 16443187365)) (node (lf 15906676901) (lf 104464611000356) (lf 15906676901) (lf 15906676901)) (lf 3244349) (lf 138548129792030))) (node (node (node (lf 25840603750407) (lf 774711497837576216) (lf 25840603750407) (lf 25840603750407)) (node (lf 1441187618913452080) (lf 9150666024534118629430) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 62129856946257) (lf 6494019616045590200356) (lf 62129856946257) (lf 62129856946257)) (lf 107213927612460)) (node (node (lf 57727112241189) (lf 138546787287064) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 639585917903945736) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466033208) (lf 1153049059365027882) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 107213658472488)) (node (node (lf 26941189349391) (lf 7084324435803647606824) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510321749) (lf 936842186350477324) (lf 6510321749) (lf 6510321749)) (lf 3293449) (lf 927851487487967304)) (node (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1908841) (lf 97867943788586) (lf 1908841) (lf 1908841)) (lf 3359055) (lf 927836090902626348)))) (node (node (node (node (lf 1597575) (lf 1080963975791640630) (lf 1597575) (lf 1597575)) (node (lf 16711622839) (lf 1135007169977434158) (lf 16711622839) (lf 16711622839)) (node (lf 9150666052579047833768) (lf 104465550524466) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490145)) (node (node (lf 3691241495) (lf 1116987273641295896) (lf 3691241495) (lf 3691241495)) (node (lf 13490512007) (lf 131948912214074) (lf 13490512007) (lf 13490512007)) (node (lf 132507191877809) (lf 1044925280483246116) (lf 132507191877809) (lf 132507191877809)) (lf 13086605336)) (node (node (lf 128105521160329) (lf 1080958476085461022) (lf 128105521160329) (lf 128105521160329)) (node (lf 123709085524113) (lf 8560090965708674318344) (lf 123709085524113) (lf 123709085524113)) (node (lf 14020088513050675216444) (lf 1153055657374416952) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1116987276527599660)) (node (node (lf 62126769446959) (lf 864783491727310888) (lf 62126769446959) (lf 62126769446959)) (node (lf 1892581) (lf 1062953972912341004) (lf 1892581) (lf 1892581)) (lf 3227941) (lf 1135039060579942512))) (node (node (node (lf 11208351879) (lf 1135012668878323776) (lf 11208351879) (lf 11208351879)) (node (lf 68723570860077) (lf 1080987063388209198) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980484331) (lf 15972810812) (lf 16980484331) (lf 16980484331)) (lf 3441009)) (node (node (lf 417827) (lf 1135007169977434136) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 1135012667535818816) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727597867093) (lf 855775192826740774) (lf 68727597867093) (lf 68727597867093)) (lf 131954482479128)) (node (node (lf 59926672416811) (lf 1080963973643681822) (lf 59926672416811) (lf 59926672416811)) (node (lf 974871) (lf 11006148620) (lf 974871) (lf 974871)) (node (lf 17249050873) (lf 140753461166140) (lf 17249050873) (lf 17249050873)) (lf 1008913531129298998)) (node (node (lf 1080961228892078224) (lf 8855446054063609479208) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 7047258181) (lf 1153014972625010702) (lf 7047258181) (lf 7047258181)) (lf 3457327) (lf 92368640737310))) (node (node (node (lf 1006739467) (lf 1135030261064368224) (lf 1006739467) (lf 1006739467)) (node (lf 12953575607) (lf 9150449851752004452406) (lf 12953575607) (lf 12953575607)) (node (lf 13503521126143666995246) (lf 134155988795496) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 927851479636181016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1933520) (lf 1080987063388209236) (lf 1933520) (lf 1933520)) (node (lf 16712130791) (lf 8560118005998136262698) (lf 16712130791) (lf 16712130791)) (lf 113262784528414)) (node (node (lf 59927477723149) (lf 1008916274136809502) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120901705) (lf 90163980304396) (lf 8120901705) (lf 8120901705)) (lf 141303956250817) (lf 136352529055802)) (node (node (lf 1499191) (lf 8855256905078282829868) (lf 1499191) (lf 1499191)) (node (lf 7047274567) (lf 17181212708) (lf 7047274567) (lf 7047274567)) (lf 3408193) (lf 92368640884776))) (node (node (node (lf 9664848006) (lf 864783491727163416) (lf 9664848006) (lf 9664848006)) (node (lf 106115624272048) (lf 105558753935418) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129722695761) (lf 7010528450110397169700) (lf 62129722695761) (lf 62129722695761)) (lf 13087408186)) (node (node (lf 57727112241161) (lf 1117024657037197336) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192777) (lf 127552476479496) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303956283625) (lf 140749300006960) (lf 141303956283625) (lf 141303956283625)) (lf 927848736896958504)) (node (node (lf 61026184060943) (lf 8264916056523206393896) (lf 61026184060943) (lf 61026184060943)) (node (lf 778319) (lf 96761050169356) (lf 778319) (lf 778319)) (lf 3244301) (lf 1117002671837872200)) (node (node (lf 9076653869361651826838) (lf 8265042159511796252716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62129453998121) (lf 107763548586026) (lf 62129453998121) (lf 62129453998121)) (lf 3375445) (lf 1116987275252531244)))) (node (node (node (node (lf 4630585349) (lf 109960827043898) (lf 4630585349) (lf 4630585349)) (node (lf 16711622825) (lf 123151745237038) (lf 16711622825) (lf 16711622825)) (node (lf 7315742763) (lf 12348522552) (lf 7315742763) (lf 7315742763)) (lf 3211625)) (node (node (lf 1261056275853262856) (lf 105557411610648) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1646665) (lf 1135030259721961530) (lf 1646665) (lf 1646665)) (node (lf 132507057660081) (lf 8560145024297365651492) (lf 132507057660081) (lf 132507057660081)) (lf 105564055535640)) (node (node (lf 8560118009301034123400) (lf 3892690974) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 696403) (lf 855758700152324104) (lf 696403) (lf 696403)) (node (lf 17181942004) (lf 1098982770468175932) (lf 17181942004) (lf 17181942004)) (lf 107215269134382)) (node (node (lf 106114751766697) (lf 1080956277062320168) (lf 106114751766697) (lf 106114751766697)) (node (lf 1876131) (lf 140753326931980) (lf 1876131) (lf 1876131)) (lf 3211559) (lf 94567664025624))) (node (node (node (lf 7305658333200028598407) (lf 1080973871396290632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564735) (lf 864791188308705334) (lf 1564735) (lf 1564735)) (node (lf 16175177957) (lf 129755123646526) (lf 16175177957) (lf 16175177957)) (lf 3195253)) (node (node (lf 1466531) (lf 5637619736) (lf 1466531) (lf 1466531)) (node (lf 119310502109321) (lf 9298239982621621616704) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104933028083) (lf 1071947978161750054) (lf 139104933028083) (lf 139104933028083)) (lf 92369915805726)) (node (node (lf 33538124898317) (lf 109955995090974) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777815) (lf 12348489740) (lf 1777815) (lf 1777815)) (lf 17249018097) (lf 1135014320695902262)) (node (node (lf 11289920813158002606098) (lf 94561892679724) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852564517) (lf 1044913185855340558) (lf 7852564517) (lf 7852564517)) (lf 3359031) (lf 9664151582))) (node (node (node (lf 5033517067) (lf 94560953024536) (lf 5033517067) (lf 5033517067)) (node (lf 35738356260913) (lf 9150485880549023481910) (lf 35738356260913) (lf 35738356260913)) (node (lf 16175194347) (lf 17181818990) (lf 16175194347) (lf 16175194347)) (lf 3383707)) (node (node (lf 819747502366670982) (lf 1117002666804314136) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100948774286038799349235726) (lf 9150666047623862812768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023655) (lf 1044928579018129450) (lf 2023655) (lf 2023655)) (lf 136352529055774)) (node (node (lf 130304007577771) (lf 131948912214046) (lf 130304007577771) (lf 130304007577771)) (node (lf 16711950553) (lf 1071946878649925644) (lf 16711950553) (lf 16711950553)) (lf 3187075) (lf 927848738507571264)) (node (node (lf 93696104730989123407855638) (lf 900814488306401324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040927463) (lf 11140562982) (lf 16040927463) (lf 16040927463)) (lf 3522881) (lf 1080956279210246184))) (node (node (node (lf 97316511015049) (lf 1008898681950502936) (lf 97316511015049) (lf 97316511015049)) (node (lf 140750441873584) (lf 1135012667535654970) (lf 140750441873584) (lf 140750441873584)) (node (lf 13577312605488510992464) (lf 1153014974101405732) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 113262785069134)) (node (node (lf 57728185999369) (lf 819747494782369822) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948559) (lf 6789140484234552836104) (lf 16174948559) (lf 16174948559)) (node (lf 141303956185273) (lf 1153022671622438962) (lf 141303956185273) (lf 141303956185273)) (lf 1116999921246863400)) (node (node (lf 34637770743823) (lf 819747494782418984) (lf 34637770743823) (lf 34637770743823)) (node (lf 12986944728738600517712) (lf 97860561813516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375385) (lf 1008919579315667022)) (node (node (lf 66524816023607) (lf 1008900880974118956) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904835915945) (lf 130853293113386) (lf 136904835915945) (lf 136904835915945)) (lf 3490133) (lf 105562780467246)))) (node (node (node (node (lf 1006706695) (lf 136349106503738) (lf 1006706695) (lf 1006706695)) (node (lf 34638710399019) (lf 105558753935406) (lf 34638710399019) (lf 34638710399019)) (node (lf 16040943787) (lf 129754720993336) (lf 16040943787) (lf 16040943787)) (lf 3244397)) (node (node (lf 1261056277933662216) (lf 131948911902744) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 57729259986953) (lf 7600959383852160712768) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445818464107210014928) (lf 1153052357497307172) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 113262784528408)) (node (node (lf 90068884478223274941366282) (lf 123151745138718) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308436063486623812) (lf 1071931485487333384) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249001663) (lf 1071964470836232252) (lf 17249001663) (lf 17249001663)) (lf 131954482479150)) (node (node (lf 132504104607917) (lf 8265006128515753967656) (lf 132504104607917) (lf 132504104607917)) (node (lf 1892515) (lf 114358739402766) (lf 1892515) (lf 1892515)) (lf 3326247) (lf 105562780467224))) (node (node (node (lf 92918464454791) (lf 1008919575893114958) (lf 92918464454791) (lf 92918464454791)) (node (lf 35738356211759) (lf 1080963973643714614) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980484325) (lf 17181474884) (lf 16980484325) (lf 16980484325)) (lf 3424633)) (node (node (lf 10773348923200854310916) (lf 138546787074072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262142083443769540) (lf 1008916274136907848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980582645) (lf 1153049059096592422) (lf 16980582645) (lf 16980582645)) (lf 13086605342)) (node (node (lf 26941055082509) (lf 136347495383070) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 15570108428) (lf 1777753) (lf 1777753)) (lf 17248952513) (lf 109964249595962)) (node (node (lf 1466533) (lf 1008900880973807660) (lf 1466533) (lf 1466533)) (node (lf 15638241477) (lf 91270471270436) (lf 15638241477) (lf 15638241477)) (lf 3277113) (lf 9664364574))) (node (node (node (lf 1206988890263601156) (lf 105557411479576) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11806208975238779568176) (lf 1135007169977679926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911055) (lf 6789149506826970382372) (lf 16040911055) (lf 16040911055)) (lf 10939924510)) (node (node (lf 1035927981061849222) (lf 1135020364117164056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130855844044998) (lf 140749837066296) (lf 130855844044998) (lf 130855844044998)) (node (lf 66528440295481) (lf 7231979454286396899370) (lf 66528440295481) (lf 66528440295481)) (lf 92369915854888)) (node (node (lf 1062946280693907620) (lf 1135039055815114782) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 761939) (lf 801734195516096524) (lf 761939) (lf 761939)) (lf 3514795) (lf 1008913531800387648)) (node (node (lf 105015777091735) (lf 1135001672419328044) (lf 105015777091735) (lf 105015777091735)) (node (lf 16040911015) (lf 129753513033766) (lf 16040911015) (lf 16040911015)) (lf 3293509) (lf 819749699845537836))) (node (node (node (lf 114358941237384) (lf 94561087356952) (lf 114358941237384) (lf 114358941237384)) (node (lf 1630403) (lf 1080973869248479290) (lf 1630403) (lf 1630403)) (node (lf 13577312604388730732592) (lf 801730897652367396) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 123158389719136)) (node (node (lf 128104984289447) (lf 1116985074618007582) (lf 128104984289447) (lf 128104984289447)) (node (lf 132506252353743) (lf 6567788562548890320904) (lf 132506252353743) (lf 132506252353743)) (node (lf 9187586568371679461560) (lf 1153025970157371442) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 878301994438541356)) (node (node (lf 61026049777679) (lf 1008898681950552104) (lf 61026049777679) (lf 61026049777679)) (node (lf 141302345441489) (lf 140749836845068) (lf 141302345441489) (lf 141302345441489)) (lf 3522841) (lf 123158389325908)) (node (node (lf 35737953443865) (lf 9150593961442522431532) (lf 35737953443865) (lf 35737953443865)) (node (lf 128108474212521) (lf 104465416306736) (lf 128108474212521) (lf 128108474212521)) (lf 3490135) (lf 131951059927086))))) (node (node (node (node (node (lf 90119) (lf 900819990696493110) (lf 90119) (lf 90119)) (node (lf 11511308765289750265880) (lf 864791188308672558) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150666052579048063176) (lf 134152230699056) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408225)) (node (node (lf 2080579607) (lf 94563637493784) (lf 2080579607) (lf 2080579607)) (node (lf 5302198343) (lf 1117005965339246650) (lf 5302198343) (lf 5302198343)) (node (lf 132507192074449) (lf 1153022670682914852) (lf 132507192074449) (lf 132507192074449)) (lf 13086474264)) (node (node (lf 128104447385737) (lf 900814488306286622) (lf 128104447385737) (lf 128104447385737)) (node (lf 16175079633) (lf 6789167505832317108232) (lf 16175079633) (lf 16175079633)) (node (lf 2072701) (lf 7674728341350577111096) (lf 2072701) (lf 2072701)) (lf 900827139401121836)) (node (node (lf 62125695688749) (lf 8264961092519480180776) (lf 62125695688749) (lf 62125695688749)) (node (lf 140752589619408) (lf 129749620326412) (lf 140752589619408) (lf 140752589619408)) (lf 3490079) (lf 1117015865977405536))) (node (node (node (lf 11208302727) (lf 1008911879311720512) (lf 11208302727) (lf 11208302727)) (node (lf 11585104751533025091626) (lf 109956800512046) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 13429734148749317144620) (lf 13959299132) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3285391)) (node (node (lf 303139) (lf 1008906378532012056) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 9298086860234290741312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2007157) (lf 8560090982201348735014) (lf 2007157) (lf 2007157)) (lf 123151745310744)) (node (node (lf 26941055131685) (lf 900819985864507422) (lf 26941055131685) (lf 26941055131685)) (node (lf 679959) (lf 738668406630367244) (lf 679959) (lf 679959)) (node (lf 17181819070) (lf 1071984262045827132) (lf 17181819070) (lf 17181819070)) (lf 900827140072210486)) (node (node (lf 132504104607889) (lf 8855364989270316662824) (lf 132504104607889) (lf 132504104607889)) (node (lf 8929278100447367282850) (lf 6789149494732342476814) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251) (lf 131951059927064))) (node (node (node (lf 109960827576454) (lf 138548129792084) (lf 109960827576454) (lf 109960827576454)) (node (lf 34638576082975) (lf 864791189650931766) (lf 34638576082975) (lf 34638576082975)) (node (lf 1957999) (lf 17181573200) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 30239724216359) (lf 1080969471201902616) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906513093) (lf 9298276015816687157320) (lf 15906513093) (lf 15906513093)) (node (lf 8121147447) (lf 801734196187250730) (lf 8121147447) (lf 8121147447)) (lf 105564055535646)) (node (node (lf 33538124849165) (lf 1135012667535654942) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510288969) (lf 792723697592205324) (lf 6510288969) (lf 6510288969)) (lf 141304224686305) (lf 131952334995514)) (node (node (lf 2007225) (lf 7084369473998944649260) (lf 2007225) (lf 2007225)) (node (lf 16443547845) (lf 114360215797796) (lf 16443547845) (lf 16443547845)) (lf 3277119) (lf 774711504548495400))) (node (node (node (lf 43433863667727) (lf 92362064068632) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115691389105) (lf 9298239977124063477814) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856946225) (lf 6567806592340562624548) (lf 62129856946225) (lf 62129856946225)) (lf 13087408174)) (node (node (lf 57727649128487) (lf 1080987063388209176) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 93467615510536) (lf 53331750412361) (lf 53331750412361)) (node (lf 113643491687329514818043960) (lf 1153022671488221232) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 864783498371137576)) (node (node (lf 61026184060971) (lf 7379472340983537303592) (lf 61026184060971) (lf 61026184060971)) (node (lf 8389402717) (lf 1062942977795899404) (lf 8389402717) (lf 8389402717)) (lf 3326217) (lf 109964249694280)) (node (node (lf 9076653869361651925158) (lf 8855301941074556616748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62129454243913) (lf 101166478721066) (lf 62129454243913) (lf 62129454243913)) (lf 3457359) (lf 94567664353324)))) (node (node (node (node (lf 13020446854) (lf 1116992772810670134) (lf 13020446854) (lf 13020446854)) (node (lf 136901614297257) (lf 105557411708974) (lf 136901614297257) (lf 136901614297257)) (node (lf 9150666052578913616040) (lf 114361155321906) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3514795)) (node (node (lf 12282159239) (lf 1135001672419213336) (lf 12282159239) (lf 12282159239)) (node (lf 13893165191) (lf 138546787287098) (lf 13893165191) (lf 13893165191)) (node (lf 141303419347177) (lf 1062939679261163556) (lf 141303419347177) (lf 141303419347177)) (lf 107214597963800)) (node (node (lf 6789194545579406164104) (lf 1116987273641295902) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 132505178546321) (lf 7674674271766769500168) (lf 132505178546321) (lf 132505178546321)) (node (lf 14020088513050138345532) (lf 882809985133166652) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 1116999921515298860)) (node (node (lf 35737416605737) (lf 900812289283145768) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925349) (lf 140750239547404) (lf 1925349) (lf 1925349)) (lf 3309861) (lf 1135043458626453624))) (node (node (node (lf 13355835527) (lf 927851484065415240) (lf 13355835527) (lf 13355835527)) (node (lf 68723839311917) (lf 1135030259721961518) (lf 68723839311917) (lf 68723839311917)) (node (lf 139104127639725) (lf 2097212) (lf 139104127639725) (lf 139104127639725)) (lf 3457393)) (node (node (lf 1351843) (lf 105557411708952) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 8855446067257749012544) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528306045013) (lf 882796790993616934) (lf 66528306045013) (lf 66528306045013)) (lf 136352529055768)) (node (node (lf 33538124898341) (lf 1116992771199516702) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038938879508502) (lf 11140382732) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249050865) (lf 1153052359242137662) (lf 17249050865) (lf 17249050865)) (lf 1080963977066709046)) (node (node (lf 1080969475564863632) (lf 9150666016837537234984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7047258149) (lf 1153018271159943182) (lf 7047258149) (lf 7047258149)) (lf 3162419) (lf 94567664025630))) (node (node (node (lf 2885787659) (lf 1117024658647875696) (lf 2885787659) (lf 2885787659)) (node (lf 12886466742) (lf 9298023804341949300790) (lf 12886466742) (lf 12886466742)) (node (lf 110620845065368920025317422) (lf 17181769832) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3441021)) (node (node (lf 100616656707719) (lf 109956800512024) (lf 100616656707719) (lf 100616656707719)) (node (lf 1933508) (lf 1117015860944044116) (lf 1933508) (lf 1933508)) (node (lf 16712130743) (lf 1153022671085568042) (lf 16712130743) (lf 16712130743)) (lf 13086916638)) (node (node (lf 90673421238059478307651620) (lf 1080973869248479262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286937) (lf 855774093314916364) (lf 5973286937) (lf 5973286937)) (lf 141303956119745) (lf 138549404860474)) (node (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274535) (lf 93469628776486) (lf 7047274535) (lf 7047274535)) (lf 3440961) (lf 900812294115098664))) (node (node (node (lf 113259362508934) (lf 900812289282998296) (lf 113259362508934) (lf 113259362508934)) (node (lf 1153027620231119024) (lf 1008911876090232890) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129722695729) (lf 7674611236765148987428) (lf 62129722695729) (lf 62129722695729)) (lf 105564056191040)) (node (node (lf 31338833158153) (lf 1135039055815114776) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513271052884099144) (lf 129751499767816) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 141303956283609) (lf 8560145030894435418160) (lf 141303956283609) (lf 141303956283609)) (lf 1008898686447255592)) (node (node (lf 34637770743847) (lf 8855211866882985787432) (lf 34637770743847) (lf 34637770743847)) (node (lf 778271) (lf 855780690384781324) (lf 778271) (lf 778271)) (lf 3293453) (lf 1135017070347386952)) (node (node (lf 1515577) (lf 8855337969871575646252) (lf 1515577) (lf 1515577)) (node (lf 66527500509225) (lf 114360618450986) (lf 66527500509225) (lf 66527500509225)) (lf 3391829) (lf 1135001673762045996)))) (node (node (node (node (lf 2483134469) (lf 9664364602) (lf 2483134469) (lf 2483134469)) (node (lf 136902151184553) (lf 136347495383086) (lf 136902151184553) (lf 136902151184553)) (node (lf 7449960491) (lf 104465953177656) (lf 7449960491) (lf 7449960491)) (lf 3309929)) (node (node (lf 1261056277933662230) (lf 109955994992664) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 57729259987013) (lf 1117024657037197370) (lf 57729259987013) (lf 57729259987013)) (node (lf 141303419314353) (lf 8707718976887310499876) (lf 141303419314353) (lf 141303419314353)) (lf 107215269134360)) (node (node (lf 8560118009301034107016) (lf 105557411610654) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 102762974726248130400632900) (lf 882780298319200264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17181941996) (lf 140750239547452) (lf 17181941996) (lf 17181941996)) (lf 113262784528430)) (node (node (lf 97318390276241) (lf 1134999473396072488) (lf 97318390276241) (lf 97318390276241)) (node (lf 1925351) (lf 91268994875406) (lf 1925351) (lf 1925351)) (lf 3227943) (lf 9664053272))) (node (node (node (lf 1122313) (lf 1117002668415320136) (lf 1122313) (lf 1122313)) (node (lf 35738356244535) (lf 900819985864540214) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980517101) (lf 130854635290686) (lf 16980517101) (lf 16980517101)) (lf 3252619)) (node (node (lf 1351717) (lf 123151745237016) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 8265069196502723313736) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712114419) (lf 140748628918310) (lf 16712114419) (lf 16712114419)) (lf 107213658325022)) (node (node (lf 59927477723179) (lf 5637619742) (lf 59927477723179) (lf 59927477723179)) (node (lf 2023623) (lf 491532) (lf 2023623) (lf 2023623)) (lf 17249018081) (lf 105564055535674)) (node (node (lf 16308953267) (lf 864785690750468140) (lf 16308953267) (lf 16308953267)) (node (lf 6778560549) (lf 1071934784022216718) (lf 6778560549) (lf 6778560549)) (lf 3424567) (lf 105562780467230))) (node (node (node (lf 1206988890263601156) (lf 3087253528) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35738356228145) (lf 9298059833138968330294) (lf 35738356228145) (lf 35738356228145)) (node (lf 16175194343) (lf 17181868148) (lf 16175194343) (lf 16175194343)) (lf 136352529055779)) (node (node (lf 1035927981128999074) (lf 1135017065582231576) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100949364644900102929465358) (lf 9298240000213807661152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023607) (lf 1062942977796046890) (lf 2023607) (lf 2023607)) (lf 138551552344094)) (node (node (lf 130303739125925) (lf 138546787287070) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711885001) (lf 140748494503948) (lf 16711885001) (lf 16711885001)) (lf 3252619) (lf 105564055699520)) (node (node (lf 93696104730989123407757334) (lf 94563637608492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577798375) (lf 104464745218086) (lf 16577798375) (lf 16577798375)) (lf 3547567) (lf 1116985076229275688))) (node (node (node (lf 114910844559503) (lf 1080956277062172696) (lf 114910844559503) (lf 114910844559503)) (node (lf 1597507) (lf 927851479636181050) (lf 1597507) (lf 1597507)) (node (lf 13577312605488510992432) (lf 792723698397610020) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 10939924564)) (node (node (lf 97318121824421) (lf 92362869375006) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448465) (lf 738665109706276872) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812360920) (lf 140749434224690) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1134999476013858856)) (node (node (lf 61027123585067) (lf 92362869424168) (lf 61027123585067) (lf 61027123585067)) (node (lf 1585320401457348696) (lf 101159096745996) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408153) (lf 1117005970372755534)) (node (node (lf 31339772715033) (lf 1116987273641623596) (lf 31339772715033) (lf 31339772715033)) (node (lf 128108608430249) (lf 17181261866) (lf 128108608430249) (lf 128108608430249)) (lf 3539285) (lf 109960827043886)))) (node (node (node (node (lf 2617319431) (lf 138548129792058) (lf 2617319431) (lf 2617319431)) (node (lf 33539064487979) (lf 1008911876090232878) (lf 33539064487979) (lf 33539064487979)) (node (lf 130857723322538) (lf 130854232637496) (lf 130857723322538) (lf 130857723322538)) (lf 3309933)) (node (node (lf 1288081172555022350) (lf 138546786975768) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 57729796874309) (lf 900825484228100160) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445818463007429755056) (lf 6494019617145101828134) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 10939432984)) (node (node (lf 11544125602) (lf 131948911902750) (lf 11544125602) (lf 11544125602)) (node (lf 778329) (lf 140746615652360) (lf 778329) (lf 778329)) (node (lf 17248936127) (lf 140750642249788) (lf 17248936127) (lf 17248936127)) (lf 136352529055790)) (node (node (lf 132503030833297) (lf 8855301938875533361192) (lf 132503030833297) (lf 132503030833297)) (node (lf 1990891) (lf 129751902421006) (lf 1990891) (lf 1990891)) (lf 3162411) (lf 109960827043864))) (node (node (node (lf 110510650499207) (lf 1117005966950203470) (lf 110510650499207) (lf 110510650499207)) (node (lf 35738356211743) (lf 1116992771199549494) (lf 35738356211743) (lf 35738356211743)) (node (lf 139104127590573) (lf 127557308317776) (lf 139104127590573) (lf 139104127590573)) (lf 3449251)) (node (node (lf 11611218085) (lf 900825483422728216) (lf 11611218085) (lf 11611218085)) (node (lf 8560226109437932765320) (lf 1080973869248577608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712114405) (lf 792726996932493354) (lf 16712114405) (lf 16712114405)) (lf 100066497314846)) (node (node (lf 59926672416805) (lf 138546787074078) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510288981) (lf 15838576652) (lf 6510288981) (lf 6510288981)) (lf 17248821441) (lf 113262784528442)) (node (node (lf 16443138213) (lf 1080958476085477420) (lf 16443138213) (lf 16443138213)) (node (lf 15638241445) (lf 93469494558756) (lf 15638241445) (lf 15638241445)) (lf 3359035) (lf 123154966773790))) (node (node (node (lf 147337511018500) (lf 109955994861592) (lf 147337511018500) (lf 147337511018500)) (node (lf 1441187619047702584) (lf 8855446061760190873654) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1080995317913796814) (lf 747687702123823140) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 13087408158)) (node (node (lf 1384489) (lf 123151745450008) (lf 1384489) (lf 1384489)) (node (lf 114363102445710) (lf 9126903816) (lf 114363102445710) (lf 114363102445710)) (node (lf 66528306077753) (lf 8560145027595900534826) (lf 66528306077753) (lf 66528306077753)) (lf 819747502097350696)) (node (node (lf 129754184655018) (lf 774711497971826728) (lf 129754184655018) (lf 129754184655018)) (node (lf 761931) (lf 828755793682972684) (lf 761931) (lf 761931)) (lf 3547567) (lf 1116999922857476160)) (node (node (lf 135802505339063) (lf 7379562415175108132908) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577781927) (lf 130853024677926) (lf 16577781927) (lf 16577781927)) (lf 3342661) (lf 94567664140332))) (node (node (node (lf 936845489248256136) (lf 819749693805658136) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1613893) (lf 1117002666804314170) (lf 1613893) (lf 1613893)) (node (lf 132507192107241) (lf 7010564478907416199204) (lf 132507192107241) (lf 132507192107241)) (lf 131954482741360)) (node (node (lf 128105521160359) (lf 94561087356958) (lf 128105521160359) (lf 128105521160359)) (node (lf 123709085573265) (lf 6789149491433807593480) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445854497302006923448) (lf 1044936275599523896) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 94568939208748)) (node (node (lf 91277957943850287122169870) (lf 1134999473395974184) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 140752589619408) (lf 104457765879820) (lf 140752589619408) (lf 140752589619408)) (lf 3359007) (lf 131954482479188)) (node (node (lf 66524816023593) (lf 9298167914032467279916) (lf 66524816023593) (lf 66524816023593)) (node (lf 136905372803273) (lf 114361021104176) (lf 136905372803273) (lf 136905372803273)) (lf 3539287) (lf 136349106503726))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100065222492214) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953526455) (lf 1008906378532012078) (lf 12953526455) (lf 12953526455)) (node (lf 9150666052579048063144) (lf 17181311024) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440993)) (node (node (lf 3691192343) (lf 1008900880973791256) (lf 3691192343) (lf 3691192343)) (node (lf 13893181639) (lf 1135020364117164090) (lf 13893181639) (lf 13893181639)) (node (lf 132507192074417) (lf 855774093315112996) (lf 132507192074417) (lf 132507192074417)) (lf 92369915805720)) (node (node (lf 101716705222793) (lf 94563637493790) (lf 101716705222793) (lf 101716705222793)) (node (lf 15101206673) (lf 7010528434717234380808) (lf 15101206673) (lf 15101206673)) (node (lf 68727329366077) (lf 1153049060304551992) (lf 68727329366077) (lf 68727329366077)) (lf 1008900885470511148)) (node (node (lf 35737416622121) (lf 9150404808059149271080) (lf 35737416622121) (lf 35737416622121)) (node (lf 876647) (lf 130849266171916) (lf 876647) (lf 876647)) (lf 3522847) (lf 1135030264486920288))) (node (node (node (lf 13355786375) (lf 1080969473349779520) (lf 13355786375) (lf 13355786375)) (node (lf 35738222026797) (lf 1117002666804314158) (lf 35738222026797) (lf 35738222026797)) (node (lf 139104396091627) (lf 15570108476) (lf 139104396091627) (lf 139104396091627)) (lf 3342703)) (node (node (lf 319523) (lf 1080963973643681816) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 1008911876090396736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727597867123) (lf 8560118003799113007142) (lf 68727597867123) (lf 68727597867123)) (lf 123158389325848)) (node (node (lf 33538393350187) (lf 100061195714590) (lf 33538393350187) (lf 33538393350187)) (node (lf 974919) (lf 765690004797243404) (lf 974919) (lf 974919)) (node (lf 140753999085758) (lf 140753058463804) (lf 140753999085758) (lf 140753999085758)) (lf 927848737836482614)) (node (node (lf 864788446778294416) (lf 1008898681950863400) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 7315726437) (lf 747675607495917582) (lf 7315726437) (lf 7315726437)) (lf 3391789) (lf 136349106503704))) (node (node (node (lf 109962438189190) (lf 1080987065535823968) (lf 109962438189190) (lf 109962438189190)) (node (lf 34638307647519) (lf 8265006136212335362102) (lf 34638307647519) (lf 34638307647519)) (node (lf 62129856700463) (lf 129757942218856) (lf 62129856700463) (lf 62129856700463)) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 1116998268757737496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15839396036) (lf 1008919572671791182) (lf 15839396036) (lf 15839396036)) (node (lf 16712130803) (lf 1153019372550635562) (lf 16712130803) (lf 16712130803)) (lf 107215269134366)) (node (node (lf 59927477723173) (lf 927851479636181022) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120967257) (lf 801730896981164044) (lf 8120967257) (lf 8120967257)) (lf 141304224686273) (lf 131954482479162)) (node (node (lf 2007205) (lf 819749695819005996) (lf 2007205) (lf 2007205)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (lf 3350935) (lf 92368640786472))) (node (node (node (lf 9961593105863866925062) (lf 819747494782369816) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 141300197744817) (lf 900825483422728250) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856913489) (lf 6789167521225479897124) (lf 62129856913489) (lf 62129856913489)) (lf 107214598701110)) (node (node (lf 31338833174537) (lf 1117015860944044056) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 9127297032) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872496543862660726840) (lf 855780690384879664) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 900827139132686376)) (node (node (lf 26941189316623) (lf 7600833269868454576168) (lf 26941189316623) (lf 26941189316623)) (node (lf 8389369941) (lf 1071950177184858124) (lf 8389369941) (lf 8389369941)) (lf 3178765) (lf 1008916280780783688)) (node (node (lf 9076653869361651925142) (lf 9150449846254446313516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66528037642313) (lf 11408998442) (lf 66528037642313) (lf 66528037642313)) (lf 3490127) (lf 1008900884195442732)))) (node (node (node (node (lf 872488965) (lf 1135007171320184886) (lf 872488965) (lf 872488965)) (node (lf 12953526441) (lf 109955995090990) (lf 12953526441) (lf 12953526441)) (node (lf 7449976939) (lf 127555295051826) (lf 7449976939) (lf 7449976939)) (lf 3539297)) (node (node (lf 12215050374) (lf 100059182383128) (lf 12215050374) (lf 12215050374)) (node (lf 15503777927) (lf 1080987063388209210) (lf 15503777927) (lf 15503777927)) (node (lf 132507057856689) (lf 1071946878650122276) (lf 132507057856689) (lf 132507057856689)) (lf 10939219992)) (node (node (lf 8560118009301034123428) (lf 1135001672419213342) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132506252353681) (lf 8560117987306438590472) (lf 132506252353681) (lf 132506252353681)) (node (lf 141304224719085) (lf 1044939574134423612) (lf 141304224719085) (lf 141304224719085)) (lf 10939220014)) (node (node (lf 62126769446957) (lf 92364614352936) (lf 62126769446957) (lf 62126769446957)) (node (lf 1990885) (lf 140751447654412) (lf 1990885) (lf 1990885)) (lf 3326245) (lf 9663922200))) (node (node (node (lf 11208417415) (lf 109960827142216) (lf 11208417415) (lf 11208417415)) (node (lf 1423205656064114732) (lf 1135039055815114798) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15906726061) (lf 114361960628286) (lf 15906726061) (lf 15906726061)) (lf 3482023)) (node (node (lf 1368227) (lf 109955995090968) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 9298167925027583557696) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727329300565) (lf 936839987327369254) (lf 68727329300565) (lf 68727329300565)) (lf 138549404860440)) (node (node (lf 24741897609229) (lf 1135007169977434142) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777863) (lf 11408850956) (lf 1777863) (lf 1777863)) (node (lf 17249050849) (lf 1153049061109858372) (lf 17249050849) (lf 17249050849)) (lf 1080971125167358006)) (node (node (lf 1080969475564830864) (lf 9298239969427482083368) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 7315693637) (lf 882783596854083598) (lf 7315693637) (lf 7315693637)) (lf 3227955) (lf 9664053278))) (node (node (node (lf 2885804043) (lf 1135039057157390448) (lf 2885804043) (lf 2885804043)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 13503521126143666798638) (lf 134156257230956) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3506557)) (node (node (lf 127005875314855) (lf 1008916274136809496) (lf 127005875314855) (lf 127005875314855)) (node (lf 15839396036) (lf 1135039055815114836) (lf 15839396036) (lf 15839396036)) (node (lf 2023667) (lf 855777391849996330) (lf 2023667) (lf 2023667)) (lf 123158389325854)) (node (node (lf 90673421238059478307651596) (lf 1117002666804314142) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8120901657) (lf 936838887815544844) (lf 8120901657) (lf 8120901657)) (lf 141303419248833) (lf 138551552344122)) (node (node (lf 34638441930791) (lf 9297978762848117375020) (lf 34638441930791) (lf 34638441930791)) (node (lf 7449927719) (lf 96768163708966) (lf 7449927719) (lf 7449927719)) (lf 3473729) (lf 92368641097768))) (node (node (node (lf 13825605775) (lf 927833887449874456) (lf 13825605775) (lf 13825605775)) (node (lf 140750441922744) (lf 1080969471201902650) (lf 140750441922744) (lf 140750441922744)) (node (lf 62129722499121) (lf 8707628904894762926116) (lf 62129722499121) (lf 62129722499121)) (lf 107215269789760)) (node (node (lf 57728185999397) (lf 774711497837576222) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027448521) (lf 17180983304) (lf 14027448521) (lf 14027448521)) (node (lf 136905641238713) (lf 1153035865627951152) (lf 136905641238713) (lf 136905641238713)) (lf 1008913530189774888)) (node (node (lf 25841409253391) (lf 9150359772062875484200) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843297) (lf 1062946276330831884) (lf 1843297) (lf 1843297)) (lf 3293455) (lf 113262784577614)) (node (node (lf 35737953558569) (lf 9150485875051465343020) (lf 35737953558569) (lf 35737953558569)) (node (lf 108807456308923179341512744) (lf 127554758180906) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597) (lf 100065222246446)))) (node (node (node (node (lf 4630618117) (lf 123154966773818) (lf 4630618117) (lf 4630618117)) (node (lf 1116998273120780456) (lf 138546787074094) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040960235) (lf 114361557975096) (lf 16040960235) (lf 16040960235)) (lf 3342697)) (node (node (lf 10330573028832560988168) (lf 5637521432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 40136939708425) (lf 1135039055815114810) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789224625) (lf 1153025969217847332) (lf 132506789224625) (lf 132506789224625)) (lf 109962102112280)) (node (node (lf 1400875) (lf 109955994992670) (lf 1400875) (lf 1400875)) (node (lf 12544200349672429731908) (lf 936823494652952584) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980541676) (lf 936856480001851452) (lf 16980541676) (lf 16980541676)) (lf 13086916654)) (node (node (lf 132503030833321) (lf 7379562412976084877352) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990887) (lf 96766553096206) (lf 1990887) (lf 1990887)) (lf 3260711) (lf 100065222246424))) (node (node (node (lf 40134926082057) (lf 1135017066924834888) (lf 40134926082057) (lf 40134926082057)) (node (lf 35738356244527) (lf 100061195747382) (lf 35738356244527) (lf 35738356244527)) (node (lf 139104396091565) (lf 17181425726) (lf 139104396091565) (lf 139104396091565)) (lf 3375481)) (node (node (lf 10773348923201055662114) (lf 131948912001048) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128107668971721) (lf 9150512912042392404040) (lf 128107668971721) (lf 128107668971721)) (node (lf 16980549875) (lf 1153025969352065062) (lf 16980549875) (lf 16980549875)) (lf 94568939094046)) (node (node (lf 59926403964941) (lf 123151745237022) (lf 59926403964941) (lf 59926403964941)) (node (lf 2023575) (lf 12751192076) (lf 2023575) (lf 2023575)) (lf 17249018049) (lf 107215269134394)) (node (node (lf 133053122240674) (lf 900814488306303020) (lf 133053122240674) (lf 133053122240674)) (node (lf 15906709733) (lf 140747018305550) (lf 15906709733) (lf 15906709733)) (lf 3506487) (lf 109960827043870))) (node (node (node (lf 1206988890263601156) (lf 100059182252056) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35738222010417) (lf 1008906378532257846) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175194319) (lf 6494001601647080685604) (lf 16175194319) (lf 16175194319)) (lf 10939924504)) (node (node (lf 1035920284480454790) (lf 113255335444504) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929432590) (lf 9298276037806919712880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781943) (lf 1071950177185005610) (lf 16577781943) (lf 16577781943)) (lf 774711505823563816)) (node (node (lf 130304007577765) (lf 1080987063388209182) (lf 130304007577765) (lf 130304007577765)) (node (lf 136354476007624) (lf 91263491948556) (lf 136354476007624) (lf 136354476007624)) (lf 3293443) (lf 107215269298240)) (node (node (lf 105015777091763) (lf 1008900880973905964) (lf 105015777091763) (lf 105015777091763)) (node (lf 15638257863) (lf 114360350015526) (lf 15638257863) (lf 15638257863)) (lf 3178821) (lf 1134999474738790440))) (node (node (node (lf 114910844559497) (lf 1116985074618007576) (lf 114910844559497) (lf 114910844559497)) (node (lf 565315) (lf 109956800512058) (lf 565315) (lf 565315)) (node (lf 13577312605488510795824) (lf 8707655926492527198244) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 13087408212)) (node (node (lf 128104447402149) (lf 900812289282998302) (lf 128104447402149) (lf 128104447402149)) (node (lf 123709085573321) (lf 8560027915313891016712) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854497302812360888) (lf 7231979458684443410482) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 94568939110444)) (node (node (lf 61026049810447) (lf 864783491727212584) (lf 61026049810447) (lf 61026049810447)) (node (lf 1585320401457348688) (lf 1044936275599491084) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424537) (lf 1135020368882270286)) (node (node (lf 66524279136297) (lf 1135001672419541036) (lf 66524279136297) (lf 66524279136297)) (node (lf 136905372803301) (lf 101166881374256) (lf 136905372803301) (lf 136905372803301)) (lf 3359063) (lf 9664364590)))) (node (node (node (node (lf 2617368583) (lf 900825488254632000) (lf 2617368583) (lf 2617368583)) (node (lf 34638576115755) (lf 1080969471201902638) (lf 34638576115755) (lf 34638576115755)) (node (lf 1941613) (lf 17181376568) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 1288081174635470870) (lf 100059450884120) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679219) (lf 765703200144965670) (lf 7852679219) (lf 7852679219)) (lf 13086916632)) (node (node (lf 128654404575394) (lf 138546786975774) (lf 128654404575394) (lf 128654404575394)) (node (lf 729159) (lf 8560145008904202862600) (lf 729159) (lf 729159)) (node (lf 16577847487) (lf 1044949469739221052) (lf 16577847487) (lf 16577847487)) (lf 138549404860462)) (node (node (lf 106114751733905) (lf 9150449844055423057960) (lf 106114751733905) (lf 106114751733905)) (node (lf 1925315) (lf 130851414065166) (lf 1925315) (lf 1925315)) (lf 3195179) (lf 113259361976344))) (node (node (node (lf 110512261111943) (lf 123154966773844) (lf 110512261111943) (lf 110512261111943)) (node (lf 35738356146207) (lf 1135007169977466934) (lf 35738356146207) (lf 35738356146207)) (node (lf 15906676909) (lf 129756331606096) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 15369314469) (lf 927847081589604376) (lf 15369314469) (lf 15369314469)) (node (lf 8560262138234951729288) (lf 1135017065582329928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980549861) (lf 7010555475006696325162) (lf 16980549861) (lf 16980549861)) (lf 107214597963806)) (node (node (lf 33538393350157) (lf 900825483422728222) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973385289) (lf 15972810764) (lf 5973385289) (lf 5973385289)) (lf 141304224751857) (lf 13086916666)) (node (node (lf 2007219) (lf 1116987273641312300) (lf 2007219) (lf 2007219)) (node (lf 16443613413) (lf 101166076067876) (lf 16443613413) (lf 16443613413)) (lf 3391803) (lf 131951059927070))) (node (node (node (lf 1171471) (lf 131948911771672) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702576) (lf 9150593966940080570422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385)) (lf 107213659177000)) (node (node (lf 31338833174565) (lf 131948912214040) (lf 31338833174565) (lf 31338833174565)) (node (lf 130855844044942) (lf 828737101985054728) (lf 130855844044942) (lf 130855844044942)) (node (lf 13872496543863466164312) (lf 1153025969620500522) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 878301994170105896)) (node (node (lf 129753983303844) (lf 6715389554328785485864) (lf 129753983303844) (lf 129753983303844)) (node (lf 1007709) (lf 93462515236876) (lf 1007709) (lf 1007709)) (lf 3178761) (lf 1135012670153392192)) (node (node (lf 105015642841255) (lf 7600923344060025405484) (lf 105015642841255) (lf 105015642841255)) (node (lf 15503777959) (lf 17181229094) (lf 15503777959) (lf 15503777959)) (lf 3424585) (lf 864785696119324716))) (node (node (node (lf 114361021636750) (lf 94561892663320) (lf 114361021636750) (lf 114361021636750)) (node (lf 11953940559313576148996) (lf 1135017065582231610) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141303419363565) (lf 828752495416639524) (lf 141303419363565) (lf 141303419363565)) (lf 136350381768824)) (node (node (lf 101716705222821) (lf 819749693805658142) (lf 101716705222821) (lf 101716705222821)) (node (lf 132505178595473) (lf 747672308961034248) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445854496202495295672) (lf 1071957873766400056) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 107213926907948)) (node (node (lf 1450033) (lf 819747495050919976) (lf 1450033) (lf 1450033)) (node (lf 15101264080) (lf 107756703416332) (lf 15101264080) (lf 15101264080)) (lf 3408159) (lf 136352529055828)) (node (node (lf 66524816023577) (lf 9150666019036560490540) (lf 66524816023577) (lf 66524816023577)) (node (lf 136905372803241) (lf 127555160834096) (lf 136905372803241) (lf 136905372803241)) (lf 3359067) (lf 138548129792046))))))
set_option maxRecDepth 524288 in
private def p20713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a46dd8ddf89aa369a6ddc963049611a2431c863010a36ea6d3c5310a45361e18984ab0631352e114825c92c7218c0eb896f069e23bc042896303fe25846e58d9e983b14bc1c1496d813e25a66c4826085b30b6403749659a9a18e22a3c547034a09ca4afc369068e0d946a5446992be23bc045886312be075c4b781f9069e131423480951b0634ea36bc53d070116fe32585be8b67194c2d944a18c72138a234c46912e2075c4b784ab12d111a62348531185a144c36b8961023a2fd410e8c11094206da2fbc6530bee0cb22eac4cf09a60e922c8c23d0baa16424aec63d1b4d1f161a8837c88d3257c0eb896f12c607cc10b8c1f08d214e40eb896f12da1f14185896508160f9c60c446992be075c4b7896303e6085c60f88ef1b0e218c1a7823d01160db44b5896704c211a44b883650a3a0dd460e86030ca625742be816b014511a64af896311de08f40eb896f03e60db4431834f0116259c1308217183e361c26283590afa14b428e865312da307431b846909cd369e30383748bab15f41148da68ba717542e94cb98c1608a465c45e58c5e17926eec4351bb70c241654dd9861e0e0a6ebc5490701375629783809ba70d2c6e8c3e709cd0dc61a282eb06e1373e1ec84089b930c141be43298652024a6e0c5c90ba2194c306857d0c16370404f4db99b520214307809f0b0f17542c34db3860e0dfa2dac63d0b6936c604a8daf8c0e366631e8576898f132c26383a4997336bc12e49678b92194c6d845e386a60e020ebcd990992075c4b1853712c2178c27c832f06a60d54431896912d625941b1896706d232e44778085013e161469a496785c60bac172896d12ce33be22b82da997336e44774c49810e090c2324c0586d20dcc3018653010a09146d845e383ae08444b145859b6615f2232c34906d2372c04f43f18b0a36bc12f41d783ae14ac29a896b0a661f142648d9907e225c41b2896d0a5208cc2f1838d072a25842808229180a1814305864b0c1a19242e8850d04be11bc2368465189231041818408980b34e44b445e392da25c412785e312ba06a40c58c03180a111c28389671802110c1e086d985ea0b222f1c96d049e25740d4818b17f116460458d9e89eb0d941b485c90c06191c12f837708de14321f8c1d70a6614741f84485982a095c5fd43f192da093c4ae81a903162fec11f88ee83af075c1f843f78c1a182a1f8c96d049e16444ae41d7899236646e484f50a420f4c222852309f21b5c36c83fd07ee115c23e8485090e25941f8895d12ce128c0eb80d50a2225c42f1838512d5178e142834505ca0dac1b28375197233bc30181670ca6178c16b4dcd841613e26e4c86312d20d4c6e4896a9b97350c04a4dc99a72180c329857d11de02146cf89609b8f02146cf4dc585160ce26e1c3f707e1370619183749b7f12d425e83a49b7b062c1304dbb813e36e6122895c9b3336644b58db786a614d41c04db58a0208a42854d999b3225a26d2c45308aa0e926ccc33d1b4a0c4c2528d989b67194c3014db18afa027a6cac343062636526d7c60d0ba136b61aa83fd09f915361a9854c9b5710d428a4da986920dd26d3c6530b9209726d2c36706c625c46c6896a9b470a1c1604da18c9619226cfc36d0472027a2a6c54d070136762f9860d0c9e142a2f7c63d0bdd366e189833d1b330c646cbcd4f1a71365618c80951b2717b432585749b1b0d4c6c64d9187a614826a5c50b06ea12e66a5864887e313241f883a508a61482259c4b309720e926c7c60d0b0936362a083809b17182c306863e9b1315f432985c89b0f08f40f98c148b2306a40c58c068173006405c455f83fe0d3c04c43df80721644321855e87bb0f7c1ee83389b0b0e841ca802501ad360e31f85798c1a15e26c0c3b7080d35fe1dc84069adb0f646b64d7d86aa0ce26bdc41502ee013c08d4d7987b203ec30f4d7780520ce26bac04f02de046a6b9c4cd06aa100c27d45db8c02176a05dc0a501750a2614482c0835f09940d74d718516003202dc04d00b513fe154840889ef13dc19884fe9adf105c2214d6d8056036a2b4c6450ad118ce1e184428b5f18cc32286128af702642aec55d0af516862d786350b4135ae1e984068c3f00ac06b45598ab2187a6b4c6430b2116561e984eb080d15562aa859489af0e9400680d1074a003426b8d67811a07aa2cfc5930c8a167a6b2c0f5015a03041c6811e8b73106408f45ad8b5a190c2dc4d6384f20f1c141459d8c8616726afc61d0adb18042b645538b3a154c6af4d61815a0f1c060461b8c36162e31a858a9abf159c02d441b8836047a6aec0a9003e05bc0634d5b8ca615f26acc1fd03e607fc4334d5783ee08044504d55803a0f340634d5392de0fac4f74d51816600324acc419024123ee130863b0c7a1732206c40d11ee253c1f4894c8bc318bc2f0430b86a20c2c1bf440d881a23ec1f388f8881b0fac1f68958881710341c5840a85630bc416e42a985620aa419c42c38836117215ec2c3065e0af26a7c6051a9b192c2f64d4b8c9618122f3c0ad015e04422adc55b0bcd352614382ef05b9351e180837c9a8b106c0904d438afa194c2b94d418772101269fc42b1a7b10ec1d2443d885a10f41d24d3b869e07e42714359847a34da18ec313063a0d6418c4d3986d20cf41b183749a6f022c04f4d3586920dc2699c0a50171) (ReplayFast.packedGroup 6 0xe0c4ee84a113d215144f283e7187a042404044a1868612ac1b38dbb1b2a353419584a09acb0d4c1bf4d57898a0d0c18984ab06ce34ec31b86390bee353414b83149a6f278c69b89e09aab017c3064d47875a34ca69bc36311020d2406c8c1706e6181c6cc8095010e08244e24d3586c612ac602c3731a9e36ea4b3cd930125194e0668d66854b0a9426f464b895634ea193cd8b02350a9619382a48c8b356c301811a81ef06ec07b81e88c870cd427d463d883e0b2a31dc58d0ada017204ec881010a0c5c13e86d913be34dc04e463584fa0c5a313c1f51a69009e0138338813b0dac04e436986d2259a312c3691b8118861a48c048c3314cc6e1461786c6366a05cc3b501710de60538d7484ff07f46ab41b381d63552050c36d0141046e1b48378815702ac0d940c7814e031a065c0a7019502a6054811a84ef09dc13f431b86260c6a05bc0a5016d0b4e1b582d2862b0c4c18a437786d20dda306c36d0139028e1b680a285af0dac16b42d586d60b522fdc60d0bf5158631a85608bb319142ec46118c8a18622fcc63d0bf1180631e863a8b4f192c2d343618ca60d822dec6530b7916a632985a88b8f171c31345ff8b8e185a2eec5c70bb917a630085e88adf18042b745638c02158a2e2c6250b8916ee31285ba8713190c1c445fd8c8618821c4c61107110d862ff8360865b17f419645f98bf20cb22fdc5fb065903261e680a701910dc61b483709a8b022c04fc36d013d0dce1b483729a77131469d435986da0d62683c5451bb12bae0578d6c93a302a46bd49b5841a35ca30fc0af0c3d256605889588c1702c46a2428384f20a0a060c0ad0181036e05780da823b02c408e40d7815e035a06ac0af01a9034e05780d2852309ec14841218162048208fc0b1023d06de05981b68bdb0d4470645778496377a27cc4cf0945132e0578d7886f705446b2431986a2351a06cc0d906321f7c187c30f0a720e0a18cc3190fbe0dd6183838286331f7c44081d70616277401b8db70816279c4f283e915d6382c197837b187a0b9c4ef82b100d2011a06cc3750c1622043ef89e301b227744f083491a72181c31e85771206075c01b8085012503660eb870106aa0c641fe830d0a6613f419a84cd09960b0415d89c5007a35840fa80d9190a341c0718ca88633278c4da89e11a72181432585ed06c60c4c1aa834903ae27440fa89c5099a13e4252831899cb08cc70049d193ca33940eb49b593c2240c4da852b13d126d64f289e30a0a26d417182e913be0a1c16582db05920f0422c8442936b0d8c1a489d1180a26d26fec0851a72181c31e8577069202521bac9e30c162574440834913d20d941b483750c0e18f42bb81ed041627146f0c087012936a614382f9058134d6043834906d202646d78d3495b70d2469c857b8af6183a232c08508c9257625d852b0a25182e4f1888103ae279c56d860b13d20d946d4836504020d241b489e10956381c4f283e912b9182e4f0888113c6085c0eb89e704020d2469c860b0c1a18fc6f08dfd09aa38526fec9e507d238626f0c9e31bfa2782672c1a91bc233926fec1d71102279c10083491a72182c303860d0c7a18fc2bb852d13ca0fa46854adb83ae22044f389e31bfa2b6c70b89e90aa2381e4f0831306ca0d2469c86050c16181c325860d0c7a17b431f85771c0d385e4f0888113c637f456d852d13ce075c4f283e906c608041a4836906ea182c303860d0c7a18fc2bb8d0b89ce0cac04a4adb83ae279c1008e1713d22b6c4f381d713ca0fa468389e913c212ac68583b909820e5c2034adb83ae080456d836506920da41ba86050c16181c325860d0c7a17b431f857713c2381e10084ab062a138c274827d06560f8c04c80351c0e0af270bc9e71c2e27826c8c4d31b21385e0eb82010692385c4f283e91a72182c306863f1c3313a425285129c2f385438087031c22384c28a4e158e021c0c6d2c5211c22144c25b8da49bfb278c6fe89e092bb25742744dfd93ba279c44081d71bfa34e2709c4270ba9384621884bf0a31383e2df857e9c1b0c041bf4e0b9b661f7a704c5b90c9d36a64ee83691b5237f630586070c1a18f431f85771bf9381e18687de9bfb0d3c100803707da37f2702c36906e9380e1a78201006e0fb46c1c0991b06139a700c36d010a027a6ffc3230af9177e31e85de812336bc0484dfd9bde02626e6c4cd097637326fdc41f059937e622b8df78a4214946fac4d5049937ce0fb8df1898a139a18bc313062d25764ae863a92db0db44b6457d86da09842e485cd0ca618f42be863b013e37be19584e69bdb105c2ea49ed87d20fb44f64deb8afa194c31b84e69bd302b40e44de7899213e22d8c2eb05d227746a489de8aaf16042da81d4800f16c400386010aad36e61b68db8883702c420d4de5810a02526f0c189136936ee18983189a6f01944da45f386da091c69b45b98c1a17ca04dc0b10b71024604d8323012125c61aa89ea92df36642e6462f8c1e174c131462d8c5e18b24b5c333066e13e24b2c52b12c7132429146498ba609822d5c62f0b5507960f2864892c308e4042825d1b12367a477cda10b9511a64b284e283af075c4b184691b76218e29e820704dd0796325863883c7078c19b81e483af075c4b7896b12c237844b88365068e0da41ba88ef0c06194c2be88629bc714ec1374de192c6)) (q (ReplayFast.packedGroup 6 0x19a46cd47238a621494746841703a23a246d38577193e3a5420d8dd10e45327e1c883931bcd324e29885251d1a105c0e88e890362369c26985770836324c39180d51ba2083c74b8e94992714c42928e891d1a369c26984cf1d312f0e1f48cba8e4732ac6508219193d1c8626980d483a314c40e8851484db1c8439185d483a314c4292826d03a23a246d384d3099e15dc20d8e710e421c8c69e426d9d12369c26985310a4a25945e18e8d1d023874136820f1d163a3c6878ced0272324a747c47d1b0138765e18e8d1d0214c42928e891b4e134c4b28481083638747488e929c3b38741e18e8e9d0314c42928e8904e2106c6d385310a4a3a2426984cf12ca120474c8e811d22360274cc6fd0dfe34f2749ce7b01823a3e66e8c93025a343a746c5310a292f0e29885151d1a3a247478e93033e3a2c0eb80e317853a3e29885251d123a3420d8e8f1d26067c7458c969d2714c42928e8d09023a247494e97817e12fc0e447678f0a0f9c3b34e958012002c2ea4e9383563a46107826e9d1f30840968be89d1b14c41384e8b87860302744c5311ca932ae10e821f19553a1e107819304d93a1610e8cde980b0cf46024e838a620684107826c9d033a0410f821919a53a06687821d19b9389e19e8e269cff06641384e7d971204bc66c4e7b9c3a101a73ccb2f025a2caa73bc119199d39d60a48c689ce7091c3f84e71843e2fd2737c3471c090b5616a835d86ba0dca736c399073e11726e8c0db09a60f6c2944327868e0bac1938dd09cd718b423b4e6986ca0dca733c34f012939963008dd29cc7059c5ee4e61938a01e272fc5010a15397618180809cb70d247024e078bfe163a6a2ce071a893966146806905b9395e0cf82708ab70d8c2ad4d3d882e34f272ac4410a29394e01c85630c2910de21b85149c67021c7194e5186820d2c46645fb8bf6139a727c3e71899393629e8c549c97019470bce170145372e0458dcb1a8939261b384ab1b3a36ea723c4c51c5d391608e8e3c9c87162c2b54e3f82b225640b04e3d9c7a390471f8cbd028a2d62720c125027604e45af4e3f825a04bc5b54e3d863a31d45a2813318c50c7618e8b43027e31a271dc125027a04e466a44e5825a04c4674431d8252049c5a542b79c46025214dc347056d0a5618982950bd617d46a685f70aba18e404b829b09c90c6e6ad807900be028a14bc0851b96380214ac313063a0c6c14b80970ae615742fb864105290a5e14b82a10bee18dc27248618116021c43042b786820d3c46e42ad856e0ab419c4e3987ae0f5419c4acd86c636ea470c8e106922b3270ec3b91c3938de17782c888d30d8c2344e3587ee0dca6c5c4e31b160dca685c34f0c0236646854e33810a24b217dc2fb070538c60c981609c5f0d04255836708d138b618283829c570a8461d4e29847a022c1b4825c93d310d44f44e278b0a3822712c435058d388e6cc86071a71388625584e285770d541fe82ba9c3f36842bf4e1d876e146270dc1f503ad38661f1817f08f518ce20c86329c2f277416b4e15894a180469d4e1385e60b7a14ac29509c9192e3258d8b1a71383618a8e0b84fa0b22704c36306e5381e2c28d3887f30fe427b4df19a72090c3018d5b1a8937b61228e0087f7091405043f587ea0fec1d24de79bbe14c428a83bf1b4e37b42924ddf8a62144a6ecc5371bcd371610083e909d1370e20184fc9b830ffc27b4d9b88b611641d245fb8bf618fa6cac5351bcd364e2c386409af70fdc7024d79850e0b6a218c4311c25156e2ad8dba9aeb1b646b6c28307820b2a6aac4dd1835353e1f68df293d30bcc16349e78a562796264852093c70fe41d249e1987a2f5c0718bc493bf090c6a2446988d236ea4b3ce090a110ca64b38dba854f0ca415349dd8bca160a481c0291b89184e2528dba89a30cac27144a389a206d42514611881e0e9c1f784250c22184a440c3b91a821f7e1cb84c0813b02743ef470183f237c2321c28705b916c61df84428a83356c6aa40d9811a003204ec0d9013a0b8c44083830a7236cc1a982e313c20e0c19d832f0bda27744f282e713be0ac402f89030a5e02144f389e90a8234dc2f5454189560d9c6dd449d86a615041be44019ab6180c70240d9813a278c06c89dd05ca277c2d8864313ce220417183490db20b2c13e843513d21c044f040d981b216c40d1864313ce278c04e82e31102010420082bd04fa27841a4870113d210d4296849c8e07129428b470186c612ac69c8d4f062916c64f1809d0e021c0c4f285b105d2277c6b3c069001934de6ad860c8c8703644f187010e06190c4e2c03b0019190e06c809d0c8627940d182e30101190e17582e913ba277c0208355080636a2318c3170ab735343028e0481ef0c5c6a6860506e5027607b8307013912b62ad863084630d2408d410b86aa100c32182be81ef027408580d9110215144f381f9138a15144f389e103da0374380870306fe0cc41998d37188612ac25684dd187a08c42e1858b01ee02dc5e24d37837e07a4066800c8a8b0d4c6d9409d813a278227dc3e309f508c61188c24813b278c1b1888106920dcc3028d4d0c06356c04e89028217036469b8d651ace279c60b8ae90216010461e89dd1ada0f9c4f28545070535ce22382d69adb279c4f089e9095607146214d67982e00d406c8d37110227846b289e70616) (q (ReplayFast.packedGroup 6 0x172c6ad85bd0b4e367c1128221029a053c0448503002a001c0554f1b9b3237421efc0a7003a0f7a780c2391e013c6678c818b031e26ea78cca2b030627e2218c52d0a2a10c46d24f17831a098a78ac4ab0a153c4e0428e671e2315cc6ad8e009e0b3c140064f0f883e1afa786c069051a0ce432183569b4b14b46d24eff89423bfa0b3c23d0ae636646ad85b30b9a028c0ea816704c13c2e14783e09e1306740ae4f078a5a10da782c0d9019a00ec034828d00653c0e0ca81589e0308f451c42ff88ae0bfa77fcaa704722a2277ec8c3047222d277dcefb047e08e45094efb94da091450e4ef98076020277bc1ff1d453bd61c9839b08093bce1c8839908093bc61c9839b015e02b4202810e9dd7083c0cf8eea9ddf083c0c982729ddb00dc5914eeb8a9209ca774c1b70391133e1f484ce81a7034c06a802f07b93b9e10e8ccc9dcb0d3c04280969dc700ec066810c9dc302b405881589dbf34ec76ccd9313bd260e76c820103f2260a76ec3411b0d38c605e8e309db7237410089a69db321c40fb88a2808700840214ed7871a0e742604ed5849614f41374ed38a7a09ca768cecf114a07dc4394ecf83f208044c24ecd910e08ac45a4ecb849609aa764c34106962aea763c28b05813b1625284e49d870a6c6c388dc85ff0bfc16f4ec1834a09aa75fc22b0232332275ec9df0f313aee2de82249d73077c0874eb78a7609ca6f1c24b1bc53ad60938bf49d67083c1354eb1848a287a757c11904493ab601e82c09c2b38546ef4eab9b5e396a381c41f0e053aa60c587fe83cb07941904ea78316063c43d4ea5915e21b4113819511051f361f383e90f993a8e11489609b470d4417b8da29bff08e46ff8d429d43089c4b04d43847225b22afc239010a38046a1855e994f0d3c6534e9f8472089c73d4e9d982a304c10d8be49d2314bc2914e19821a38640884e5198ee04946604e41841202f40864de784f60ce2274c0b3015e07a2270c28b00650c86270832109d11afe1a08e908d7b1af435f800c8c870be43214dc5865e0dfa5a3c149168d09b626a826c980b0d3c6e24595841e379a1dcc3b90b2913961b18c04824b049427248e18536238218ece4106391c061a78700878b0f141414d95869e394205cc3531b29029605280b881ef0cf41b180f69cf70fc4050436186e20bac304862d08f50c966ad836d0a02367c1928360890b1214128825317ed151e298854704f20e7c1cc8e7d04e6144c08f819f097639ec1648303189a2d046168bf5026627b274dc19902c13a661cf83911d1e110c74bc27906120b2271ace350c9d392619e8e489d2b12ac6984e93860e0b22748c4ab12cd3a3e13c82cc9d070c0c1644e818202030273fc6ad07ce1a623b3c7670f05133e2678c808e8b0ba4391c7450e4539f60cc82729ceb083c734c1a104e502d605a8131028e1c82713c2e31c4b09e47124e1d861a010a15dc27904f60aea704ce27013d379e05e8193022937460ff8e669b4f02f40e44d838a6627924b3c36712ce36ea4f1c3f313c534d63f180650fb10ef61a38d34836703d41de80c0814f029c0d94d5386d2098269ec0b1023e0e7c006462f8c5e34e2676c3d901a933461ec81d901a933161de8105018132ee01c85630b1932ae20980a8994f02146c14ca587b60352651c02b01a532862078424993f009406b4c9d804a034a649c02518fb0f6406b4c7b8b1a15b402a4c57803a315a63cc0f9004a31b61ed80d682e705cc02780a898cb0f241f74c5f803e05ec62b4c598aaa031a62bc3cf018d2f0e21783a4970300ac0f54b73867a382230fc3db0c3d2d8e0088d3296b710640a9811e968f0ec45808b0f8c361092580c0151a652bee1a282e506e52bde1a28e688df30d1408d46e396d631d40a48ce883a314c40e885148dbb133c6408c5f01ce2bda267c4cf01be03b458044cf961e038465341d18dba379c1cf8441023e14c428981d1038609ba0e8c4411b4e074426785770dc606dc5a346f78c5a1822371cda7099e15dc0db86dd1bce074429886ff198e33d410d8cfa8dbb14c436e8e7f0dee02c405980ad03a22d1a36ecda709a614c429289650dba1b8c73d848704e11bde05981d10a6233ec37e85770df2090437b46dd8dba1b8e2988e908dbb074405880b3015a02bc36e8afb18ca31ec63e8c5902da1b8c38746dd8aee1b743708b5b016607442988cfa96b7090436d4afb815e02cc004804315f52d3e5a78ceb18f205145b84b4f969e324409d8b88969f04e409f8b54961710ec28a49ed83ae27b46a989fe95f72c2c07880e315f52c2e65280e116152d1e5a38b4f198a05145ad4b4f825a04bc5b94b4798ca31ec0998b468e931d246398b69028a33623a4c749026604b45aa47499cfa32423a2c745191204bc5c04745826604b45a7472399a22d8c0a28c6c82631c8c3a28b5f02622d2a3a2c1371ce91c8e5c28c8d025e3352390c72102660514637472196ca04b45a846e398fa086c63241d19b4e15dc64f872103a214c42928e89083507464b285310a4a369c2698e8d193e3a3c7448e8b0e46324c0e887450dc61d2c38881810e92120464e8ca3025a315a3a4cbc30e8d1d166ef89650a6214946d384d31d1a327c74784170e46074425f85d50dc21d246d58bc30e89327e39185310a4a3a3420b81b11b4e134c267820f1d06395c74b845d0cd6) (ReplayFast.packedGroup 6 0x3afa553c34f14da2a9c6b6850109562a7c79a89671a9a107c31c83211bb60f9c5564745869e30c22d3c5a714d5133e0b384cf19a613641ab833b06660cc46d1874511ba391c452474589b20d943a28e21895611a41de8f35098a0b8c2f7889f0c9a140431e85088e8b1a7c34e8303001a0b2c164803d0e89334e26784d906ae0cec199833102ce357c6188e0f0a020c0c16582c9083e0aa415986bf1cba06940cc819f16b62b2c51489f3134e046411583e919a5383e51c8e471511357e6188a471c8e2a9a267c4cf09b20d5c19d81671c1e23746af88b49c1f0ccc198833b09b20d5c6d1820709d237fc280830305960b2420f827905661afc00687459cba3c340d28199033e2d6c46b88df110a35843a24e0d849606641354dff89d213644598691077a00347868de311620ba445b4da3915a357c46044cf89b20d5c19d83330662059c6b6820709d230c46d1850106060b2c164841f04f20aa415986bf001a397403d81a50332067c0158acb134e35842674da389d21d0c181800d007a092c5c0807a9adb30c45368aa71abf0c0c28084ab0c7a259a6a7ca6d143a3bec28089af82323804707822486830d04710497d8696353a46dcec914ae353c55d406380c60d9c46e488185960b2421f82828823053400643d1810a022c45542b184ae30b20b3c2b107a2059c2088f1f1c1a16046cc85ed10f220dc1a58de50f5121e62f683070d5f35b416442b1910207fc0b3841112fa227479388ed110207fc20886af0d6207f443c83d102ce0ac4446800d029a1ea2158c2271d3e39ec02f87a911b636cc19782b092fb22740c58f2711d922061e88167082222046ff8d430bc20f8c042805f113a01943d488db05fe23b41f483e710f223540208da291030f440b384111102082460f853912fa23b40c5889c92fb08e4474c0851c023c6c2c048819e4e161a1e8c3d103fe104445d45af847a022c4b645878b0e062c0c8897c8b0f28bc0c389ae8afb2a5c0c58a1687a3059c2088d5f11760d3c2f68a7f142e20741878a9703160f9c2be432d88222a4a0b3c41102ce0cb40ff88e8865b10440b388e908222a4c11c8f1282cf22041a3841106da3c7c0b382391c1a16046ad85870c0216d42e4860304c234e408d8e0506b6296c262808b03a63cc427381d5065a127c1d4847101ca0f4414c84b1896216bc1f74e0d84720d6470088aa82cf38342088f1f068e28fc45d84c50116059c6f24e0d8822285a6afc4111e452206208888103fa07fc43c86b10d5e22ec47182391a72180c6ad80a1113a01943d48f0511b522061a38411110208e414b88e306c634e431286030c0a181c12e82611ab63534300822702fe367c6dd888d0656129427383e31abe21e410480bd182a3ae40e44d5f830e2272440c8bb151a16e67118de48b6f0d9c2558db4859f0c2416745039abe1092208c5b90b6e10444408502882338347618411113d3b0e1a38f2d1cef3cbc3014a03847e280a2dcc5b9110238361a781ff18633cb4540c6071b323792440c1ff0b6e093c77f8f128b73072c2db85b9068e0d9479686051a9a104476e88b288230d1c796860f0ba618146d086030b7a356c1b28239045210422dcc8b511ba0d9c2558db50c9e16e4761464785ea0b2a253c229185910462808db5064a367c11280a104be088c28684a7082202240278163015604ac79245b79e4e16dc32381ff1d4620540ff84a08c8f16dc3d085ed1b2a0d9c25587a50bda1e646da86470c9a1e746ad860107ce3bf22dbc5ed060e22040ff8ea30b6e12840ff8a8b146e29dc262823d07ce374c6538641006a174c040817f04c116de0ff8ea309420dd418385ed09b22a2c53b83e71cee0b9c54085b708b60b2c28e8c31142122062f68d95060e3d0c1ba84d91e3a12ac70688af07ce220417388b10b6e116c165851d112230c6110823f18613c762f68d95060e3d0c6d9832f116608e41148f1d0142017c1588f3e9e3b356c2e48f1d04bd3d0e45b88df095638327a0c3b501753cfe46b8e7b112d25be4b782629103310c4408c3c9e7b00ac03543f187e2027a79dc23f111d39ee11f8065031639ea79cc79503161e9279bc3471e593cd61b38edc9c1b0d9c6da864f0b723832799c3671b6937160ff82968b6f0bc46e282da83a7131404581d30b6e363c1ac4f318b2218dc797cd5b06b13cb61b28e049b170d941a38d8a9e5708fc11e8a0a895b11e425682d69e5308fc0c5896c9e4f14e471644d186461342792c5a101513c8e11f8a169e4306441314f1f83e607fc4554e2983e638a2152c3e706960a924b4c065145123be126852284b723bc12d4703897e12dc1d244df8e06137a47dc0650f29178611c896901410a9618a85f11a9a178431c82a489c723ec2714f1d8316225a77ec4df0656367a6b8c27b1ae11f5e3e784ab0fad3b8e10486529d53129476f48999132307a672cd5b19c9213e754884e9cef30f460b8209081536762e682609133082412646a5847e1fc22d3c5a71c010bee29c82fa8d43366c29045cb89aa14822d3c2451435164626281f309c5140e45281f30b2222d2110c3b70809053e0c883e91bfd053610480bd032a3b8a031c8dd1d8612ac6ce4061918622d444382271132093408e8e76800f072c46188870d4e1a8c21888e5031e22d41138efd0d4a1a8444c81191cf6097c03080630b92)))) (q (q (ReplayFast.packedGroup 6 0x18ec0fe81ff1ab221d4343868910d221cc26a82eb001a08e437c808d0c060ce46ad828d0572028231dc00705220a4c26c840b06961a7431d88730bee264231dc3ed0c751a76149869d0dfb0bd46ba469d85261364205863b07ce0fb44d4887513262694042823905ca382231dcc19184e2cec0e081c5178e312c00a8145076618ec05d42918be6018c003829309b21a742968df905211a760fe81ff1ab21a1c34484d51b490a462968c1f042e1354291852103b6115419c8de70522002421846438a5a307a2f9c4d9000e0a4c1ab45e1806e157a2dccaef179603845ef4557847a280a270c441059513460c38260800f001c216c063037314bc1ba40619baa0cc474840078372155c216806306063bec165841f0882001c030442d83723bec474425184a209545fc41c3847a3cea0dcc557038606e215cc86500ca21ba157cc450a3a30ba0dcc34700c606e40f681f303fa0abc69c811b0d3a1a7c4518871084e237c1748f0511ad0abe3018d5b057208e46cf80a10106017c21684d1055e09346108485044e065443e42af8082135415784e90019134602f868b0c86019434d442d80be2194032864310dd109e2968daa8573356c448823f05720284321806511610ae66ad805f01410abe06684e083730d1c0dc82af1a72046c45988df112e0ba40c588d70bc2017c6a442af8c06181c3078d5b0c02174c21382391b3e028412e82610106134402f822702fe12942898517055e3a9c44442af885a01e403f8121055e0ae40ac83390382146c60a442791221a5c45b426d890a30820e1c55704da07fc04281c284db09b40ff8085084e34e45458f291421109e0ff8347150109b603181ff0371070e2af8d43006a05fc72e41b9868e14b47838513183e30b47088515094a070c0dc84271e622f2c608811f17ea0874096826d0dfa1bfc6d245578be6155c46781ff0bee29e22abc64d0be616e42ab88d08d2f08fc6de45578d2e1a644578239119a0d8c69c86250c06356c050805f0ef207f42ab88950316097c7528e608ef309840c588948b7307fc2dc81ff14ee08e4232464d9bba018a2fbc239052d17ce1a3834f119d155e0fe81ff10d90ca611f8a0e80c7059c19488c90652059c32688c50aae018c18385ed110222b404e850108461afa2abc32902ce2302256c08b048e17cc062855686e30a14032844709590ca60b3832914e6059c19485f7155e0dd429c8ab3060e17b44408a21013a091408c81851c0235d42c18aa50b560dc2267c2e7050a019426745418782110a194c06302ce1de4031830709560d9c1a780850652361c01a85eb0a8201ea3bcca6b060e17b42808881013a286c1158245135d1d1605e819502c117ee1a781f9098a17ea394ce1f0a19193618780628c7f262c12289768bef059c2fb8a730c7e356c3018d39155518fe7008245144117de1b7806289b7136c2fb463d8442313231bc243082117be1ca84428b4f169c17582e51505169e53a82e914f5142e1d08442899f09142238e1686e30194223817c86370a146b941a584561432031c31b034a059c3a28371116a140403188dd1d9a1afc46d841f1c623b421b8c167034a0c6c3a28371099e1404285869f03da136434e8983001a067c01d826b04e6397403c851b06ae16560168d76899f1a3c4598691113e0ef40fb82e310d200340cf8ef886e3059c0d2831b0e8a07b41b8850111b60474267850b877a1afc171863c899f225c4428245045604641258cce86e31a3c4598691077a0b8c00682c9059603641e08283007a01ec12584d517010c6e0d2808503f207b41b884cf0a163b3c52b87290e56067c79a800d04d617ac01d82330635142e10088db0a1611a42808edb03ae25ec79a822b0232091475d85ea8a1711a44c844cf840207b41b28e5b0c0e36643028d4d0c06356c1a780850822183479a80930466017c01a826b00f6067c171898f0c4225e2234c19f0af110461b28db886e308040fc816706e229b452387590eb6266c208809d0456353a1b8c3651cb618146a686031ab6059c79a85a685ff12542a841a58a16059c3a281a511ba22d428080631c5e3b3426288db114906960b384cf0a161d1414d836508d238841b288b30d3e1a74451800d034a083c0cf803b06e201e42ca80bd15d604320d2c69d09b221c417f88cd060635c401e82cb0582397403d81a512060f546c04371841e1de217fc243011625f431b863f1ab60fdc0518afb06e2017c46b82ff11bd11a61b281670a161d1414d820711b63a643bc84ab077a11a479a82e3098617bc165864d083e1424280868f01b237fa46dc1990af11de644b88b319a622123a2c8ad118614041a388c11b463924115809d11020b8c1de4579840e3b2a285c34f099e059c285874513da383c280857909563cd471789671a9a131420f86391bb60b2c1908a5d06060f9c52745799c1e021452b82430ef218dc31f8d5b0af2028c772805f006a01ec17a8969158d1de63bd8779001a295c38083e31452269c46d83031ae23ab2514c20f0076165451449ed869e357a285c34f02ce1d1455382071ada12ac79a85f51a9a157431c8ee5064200d41f1850b1b520c0c160807b051601c2285cf350bde1934255836709b2383428089670a16107c1158ddb1d9606640cf89ec9c1b29e41f38de3151d35b67068a2994522a244f98cd3823a) (ReplayFast.packedGroup 6 0x75c0cf87d8844308cc28082431362257c26a821b0442149a0f3c08d03cd0c7e11c80a085af09344b242d58b060b542f2831f05ad1d66004806a8eaf0d940d246458c8a38023aac33d15990c5619e831489070d1c76443b989060ee214ac34d05290a9e1a682a68e1f021c6ab46fd8a66258a2a0c54105911a8e21c82cc86570194195469d9b62046a349c143169519364f181148c8736bc049463f83e20a5a2d9c0650b6518ee1fb8f2c8c4f0ba4032844705aa028a306c36506c62b421fec3fd057917e61a48c308be700dc313422f9e5a08ba2f8c00b04f601ac16e45c3810a028a2dac3491e5916ce11f80a289a3082408a44b1848a28ca239c1fd09a111c6220815e887710ec6cd43cb8be612dc1e5435b844e0d6a1e5c3a5097e17ca1d4c13319850da604281ff1a850d6e0c1825e86b30d94286429988ae384a117cd39108907561f3847280d301a470041d38882145a072c0e503e60d1c045823d06d209847148ec3098a1a5c0c8818f03a6046c2388deb06b1074e262808b0c06181c6ad85b30c02277c05181d509ce08bc00f83cd18b2170a072c3471e6207cc11e81d3093e022c1b482611d8613141b68e771c0a34e408d835b06b2160430085b50bf2139c0ea829907520f2c07284b08b5702146e845738a02155e1b28f2d0972143218ac3630629144611c8556834b140421181a489bf23ec3cf4485848a090c3f74335866a00ca21bce0b062d10b669c8ace878b10fc0b083c705990d761778d7885a7160c6ad85e50c060d74169437181420d2e0be85ab0b050cae2908523088a08cc16a80a085e71354125852685ab160c6ad85e50c060b52158c2f319dd0a461f48df28443106c5fa414d88821d1204fc18506e101a653382451431018e031809f000e08840a68879013a0a6c14886950d26230c46089c5001a0d8c449818505620c0c164807b059609f4034841f062e22fc2f882e9088e39aa158c6fd0d5e22f445f82e306550a460318007029a027443c808505221d6c3ac8a6d138a003477d8a1d030a0464158830300f6017c03480a31546160c22385ab02f90ac654f86fd0d5e0f9c55182e306e10a4604288790536001c148830300820b2403d827900be18342c08d5b1b32180c6f2811b1a7207e41748755148a3c145504291810a018c43c829b08be001c26c86fd06ae1abc171811b0c06181c6ad8d990c1a024c6f2805f006a07b40fc807902fe0ac4148800b0c7629045218a0506570f9c1b842b19dea179a148c291001a0d8c3ab4291801a1cdc31087128443018c003842d1bba29bc4628aa9155a34e43018a1f1ab637b204fc22110f2018c00384d9013e085c1488c13029a2ccc04e813302962f9460d842b023d027e003809f0562230c100899a8563027c031829b000e136415886950d2623041b18d390c0a3534242831706ae09f474142b1800e08044cc8d390c06356c31f8e00813f0a6c003809f11863bec14b409f8536001c158886b118222b41f48d39013e091444942b18536001c0428de50ae636646ad86070c1a046c1288d3900be0ba454e8d491541088600382210522136410b842d00c6190c00388c5155a29246248a6e852309fc43581f9130105360a6830309c10886031800709aa0ac4216834f05220884195899d04020a5a195c4d50a5a14841a5832b180d0d2e0ce841b090202745fa813518a10cae29684370c163ad404e429180c6001c26a82910eb61d646d28aac85631a543498da511890a460038063052230b429688c504022672148c34700c6001c1108291052e2312148c52d185909b6006803d1cb9088626a82330a4614b47588a6e838736441108d410a2105362208517078a0b32030c227031e097a003c291029a06540bf864d00c207cc0ff80630522001c14984d9038609b40dc83570d4e1a8c24241c3849a227c0e1887d044e3082136c34b09aa09b4158869d07ce0bac37c86030c0e18246ad86010c5a367c23d832b09bd1a7646f888906c6089c193c62504bd0ac634888b7112222cc34783e705d634e43048f050c5a22c4223847884db08e41364061852205340ca817f0c9a0a44003806305620c9c297889900c10c9e0038efb12da0984474832b0b9a399447242b185621a74195808501160c9c453469d9a86155c6a942b189aa082460982b10656021419388b7044e2222158cd431aa609b61048233047e194c387871100190946175811a829b19340a6806304a207b413680070522093426c8293056214bc1ab81ed1de207fc24286ab1de61a2c1f3818b17fd121631d800c84a7089c5fc414d8c9a0a440038063090a0d2c149814d04a6131411e88791b960d6434e88e48dff14bc289425390f222947808296829b13641048ef1183e2fdc609852f04a63c64474814d0d4e0032242c0070696121411e84c5064e0a5c45b8df111bd12160318291000e1bfc3bc8c13049a12123bcc063000e0a4437f834b038a070428b84410856047c71e887d0bee270a37fc34b052613641048ef117ee304c12982970dfe00ec00686ab03161a2a37fc4d905260dbc1ab86fd00f201c4005863a85630ac4603459b8b8e166a34ecd931ba5027e30186071ab618046f7809e8d1335ec2e846878882191a148c06303720a4231dc4d501b20ce4018828f0be606fc0e281e88be7128c15ccd3f0a2d0a4600382910be6)) (q (ReplayFast.packedGroup 6 0x145425f83190316107c6cd89ef08ee0b9c4f8488d8a5e223246ec4b7094522361a98dcc8fdb270444689fd11ba273c48787ed013a092c29e89db048a30da3f6c88d13fa36dc500824f00c61fb2446c9db121e22344e08ded1ab6180c69c89f691d3092c26a85370a45237648788dd13fa23a46a289f691d3243c12189da91bb243c44680871b6e1fb436b8a0100c613140fc8e0303ae083c29e8c1e8fc30cc41c046d78bda1f842f686d71b660d4c4f780631209208e0c583708daf208c1a886d69047208c3f048db899a0ce219fc367067d235e5ec80ef17750eae00983aa9187067c0eb48c18016023c6f3433f867e36ea45fc3030595229e69a87ac8ae3035465284d30a41118e6d7887480cf118c1e782d100ce11342e38570913312642a845938542004c2c94897883e210244ac0fb1b9d21064208b35165e04d459e489395ca04cc573487b90f62ef40a28be690f704cc0978bc090e72fd40998c2c908b2fbc0998c269087313c6aa8c46908321045f88133185121060a5813717cd20fe62a84dd989a137460f483982522f9a417cb35024e2cba0b3c50502cd202e1138eae8ab712ac2ad480785e20b22397c403100d15162a4838284b309646c48dc689c324ac270880b14c6151453284bb8976144a270c4e10a8a2994295872f14c5202e270872f9492001c40545458a8a28ea396cd991b391516495872d14c6202c2708a490472229c208854514b91cb645384e1149207fc52c84ab1e6619442e984e11492222450444e189c22994453882f14ba0d244958f2d0c06356c5048ded1475138641c8a5110161cb43978303147621cc27082c9033e272c6b08a09023a04645de8be7028a2cba41cca59105e297414986af1bbe0b8c762482f9016208e29e83748d4308441aa84c91bb212f425a86a089fb0d5427e4815997a099c66c480786aa0b023cfc0b3015e078a1d5c3ab0f3d00161e7841502e200121bccd690b3a35741c383788fef08a433a435b846e0d6a048c0911c091f961098dc08fb308f411c8a3c8faf111c48b47cf83161ff23ddc9ff02ce242a31dc63b0fae1f341f688328c77213431d87d48a2314443d08921046e24423d0c2350476244a362c239047a25fa327c6c70d8a003231dc3eb106917be1c585ee8b633b5c2d845ad941a24541218a048b0b12640d6437186e226ea2a7c34d10e90dc61b883750fb10dc61b8852f138214f404e89b910f607fc2f689b71e4e26f41f384ab06420f5631c8d4d1e690dc66db89be8667106c29042a987aa0aa414142ad8812101c2668d7c824b0ab471d812519790ab663a8c8d025631a2102c4871b05041e10285ad0155010e0838073008509c61d88149160106f631d864e813f1fdc1b88823037a20fc29e809f0a9e3a1c3e787bb102a09141c08db706320e0c13883310666210c417841300920ab41f68b1e8a9f06f441f837110461eec29e809f0496201c6db8eef10861f3c4c184c5095908be1428e4a813f06f441f83711046027c2a68842813f1f943dd81bd107e17b44178371104608bc42083e70a7a0e0c17182f11072027c3fb422f8a9e38b20dec7bb0f4220541b88823037a07444498844837b1eec11987a11c0216141a481bd045d224e20882450fed2206280822b1d5d0dc60de83708d131a2412f43718fee21141b8822910290dc61b88841108a2054440883f0cea17441fb8f2d06921e821b8c3710f752226114823704b90dc61b88d830a66115c3fb806f107201945d045af83fe16ba440c1bd0f76059c6db88428cef00c406b45e586ca0d2434485e48ceb062c11b825e8bb3277c28082291ab613d21b8c16710850d2e04381f9012906f61a588230fee22040de85d90f761fdc41187e50306111440a841b023219d433b845706e220e233bc7f710461f940c181ad198519d6296851d035a32fa0dec34b10461fdc440844103a6145428e81bd0bb308dc40a41bd902a182c0af861b037a302a1a5c7f71102111433b86750a62377c2bb81d1084e3a3458587bb102a201c119884108821f9408c8185096e366c41c806506961762440c6770cea2224298888108561452444c7f7104620546fb852b0a5a210c420818b0f760da43d048818a622c2c390c5d50a410dc6032837088271e843e78037105d05ce2098172855b125c156840a8c3715bc6108219043e2f9a2b7c219043a2fa224fc48f1b0105ae30d80ba82d305a46018e63173d05a60b4816b02f62f3a0b4cb9702d22e52098c1310e42052c09a8b428157127c055404f809e2744033856f0b4500160638005015117960f885e490eb07c46f04873810200f40064871986e39c460846e3963a0a8468e469387d2263a2ecc08b0486028a235c01b0073003c01c43ef874e0f34151846b07dd164e1d580a704ee17642c9413982721a4a146c347023504f622b8d8282770b6c16f828d00d504e609e86e3027204ec5c246e3827a2dbc0a286e2827b051c0a4813d16d51a4e4388693168a052c371469382821a4a438cc7716a204fc646486f849e018a434c23b1b79219626a85288f3f0a8413b4779842a39a22f2c2351a95088643d85e5136608844d882431dbe10442528ddf1381179604e80070fb1088611085771381088643d841106de088425589b8844326ec1b2850511fa059c1218e5b013a26c430382210c0214ec4de8579180a) (q (ReplayFast.packedGroup 6 0x9d613a83e707da1bc213ac76907d21b9a0d2c00701720e8c1c882750982069429e82c6860b1df4255878a858f0e8c1c884c104f2002c61d83191de620fc626820f008e2bbc1ba841305420a46255876c84eb001c1cf83990a92375c1988274834b3934003414f829e02e400381a507460e4436886cd05221b5426084ab0bda1b2477983e70a7a34c2148c6d10172001c0d2854906323bcc1488eeb0cb90a462a483190d920f9c342800b0d6a011c77641a5800e04c436786d105d2069435a8685051a0d1c00586070c02301414886bd0aee0b1c36a41a58d0a04c436786d105d20d1c00383050aee1b54280836506e618146d081a50d72064c05e832b058e1422195c41f02c10c1609886cf0da20ba400383a3001606dc35e84c503f2083c18286d5058e362a182c39f0a62340c67981211dcd09d622e852080c3171c33d400780c2001c2e385ed0cf50186195865900c20d1c330813104ea0e2408d86031ab607fc6e3830487130ba433e430584ea1b4403083470cc20c14098432b80c2018c34281310cc201840ff8063068e09d4368830585d2046c30785d30d7608dc6de42c789561b3213ace970cb219840308e97029e07fc0b38ea10d063c1c331414f9d2e19720a6cd39013d018605c866100c21e14356877f1a72180c6ad8dc70da502de11a8d4480c302e4003830b0d01001e330814d060a053c03086cd000e027a030c661060a05340a7864f029a1984182814f04ea0d8c3308305029a02dc0a7813104ea0b9424183730c1e174c13c832b06220b1c220865d047219f403086628657001c36883e71d1e107c2208361031e1ae213ac14d0cc21b3c003867a829f02e409887850f121dfc1748b730c06356c369831f00ca1c7205bc14d01720c147798661026209d42a8832b089e1e1432a876b0c1a1e343bf82e915ee140411486051b4236d428681a5095e12a4210870d029e0fac1f284610de60e2405e8589016e39b464d444f87460e440a680b9060a15442608ef3089e1d9c3c38e950ef5113e0a6813101721984182832b05d2113c3b6878107ce2dcc30386b103fe342a227c13101721984182814d06560ba4241822906ca0dcc302860f1b42174c6da84ab0a8d0cae3b487890f061e2c3be82e516e612ac2278604829f08a4693414d860a198405c832b0ed61da434c81ff0d2a1b240a78ea10dce1c140a686708d2b1a643b5876d1dee1b22195c661065609e4749432b817219641a6865d0472371434043058cc202e4195830f060a196434086831dee1972195c66101720cac3b5864f8d92001c338432b86563a5c09882e5068a198432786630236183c2e9835b0cc91a2e11b880a8ceb3b64380466181721d7433780630d8d193e13c86a2842b0d5410a8dc28adf30842b78c0a817302e410880b90c9e36dc32c81310cba19ec1a486610cfa0ba408d86738c06356c6f686648cc3132429b83491b5a19943388ded00ca194614282e505a5193e05c83779d2e39b429b89e4817336dc05c813100161d6c34a866f0b8e1d441728e9706ee1d841b287130c42193a2e3c2791d050dde73689e686a730b45fa821d18210aee6a2809e81730aec05c83531b661962195ce970cf50aee15d80b90d4d0aee05c81310d0a0cac1b285c715f60aec1bb45c78472180c6ad80a100ca1a2a195c0b90d0a04c435885c70d3e0cf4264852b06561a2a15dc69905c60ba415d86aa8b8f04c417486ab02620b941718e2705761db2228ce2b189902e613c85c70a0208a405c82391b8e15fc2088da11b6e1dec1b38dfb0a1902e626485c708a21984367853506a6082c36680b9094a3ccc32885d30ce6372436846738fee1aea330c50106ca0d2479686051b4208a4286841f0c1e174c1cf81210d760d6c3fb86b90da23c2432e44518016023c22886610d7a17943674661845208e44b0841103e21caa2e3c95d0daa02146cf8d5b0c061e0469c8db70f0d156e13c82c68a8f19d438b44ad83f63c82098c4ad026236dc3ba44ad895a1dd4098c6cb0262018c33944ad8ee61cf4365869b02621d4c11c841112ba1dda182c3051c49113e6d08f32852b0d1c2ad41318d96113c256869b0eee1c9c39e8243026210443b94131895a1ddc09887750ede12ac227872701160db4262853d0d360c640fc82950ec512b60988775089e1c9c26285470ee61a6c0fc86cb0e2a12b43758eeb0ce5151e227872703a21b2c1198d450edd113e34d85470ee61cf436585770eee113c20845478496218a228c3531bcd04c609887770422151c339413188a21cf205ac0b502611146365854d0ee623a4393824308221a6a227c2450e290e1e227838708a116962e385a480cf103c03345fb882e110c1c583c10db211722c1c84516750c4e04381f91cce36bc73742f7842209ca16cc19f1d6506e63f681b90fda14bc3f682d91b1a1e4c3f580870dae0e0c04f83131c5a1fa41f382f10fc60dac14285fa85b30b643f68d8d139a1b5c14987db1a0e272c1f382f686fb1cb404c42f79b1a14bc0e18c4c85b31fb429783750fda14bc2e585770b060b64331866108610b6604e81ad0fd214bc1b7837103161c2c441835106fa0b6417b88a71759220e482888306d2274a385c4d905260f9c0e18cf08b070dbc1b885770a5e02742e58445111a222c386870b121a27646f685830c5a10c446e851313fe) (ReplayFast.packedGroup 6 0x12b447b4651868a1942355c23907e11a9e04680cd03d11a8e0fd8f1684c707ec0c382628c27184c0e4469f847e060c344469b830e223a33bc14916690f7619c83dd0ced13ee27d847a8d33057c16682cb0602358a34ac0af015a0432087c0cf021d1a4e0c586888533017c14c8a848d2310fc5e1468d8ae232d2342c7cf109919d63fe81830fd50c6e40d82370ff90b9e173831a8ca3019432880a08c33082c29984f7094618622f3c009015e02b42f3810f03460112339c18b032223c2332cd9b00dd07ce0f98868855f0abc620446d88da30f21d0c39b074211722d4c69315150c6e032831a82fb16a40be404980922c42331c4c90a5119862528db48cab018c04f448381c62bf2048c34901210ea66518c9d00f10cbe197833107c104d609a8ceb07522dc209ac48319b204fc5b44125824a195409a8127028231ba09acc77026a318a32ac1251c76051c728464f81361452241c129024e2e2209bc1370c9e195409484828cab193c66a813f16c9193e0a0814302562d7a31ec897183518ce44b8bf083d713340f5462187161f7a30dc1cd1815184606b826a89fb132427e456f8ade235c5e8456f8ade306406f8bc68adf038c0748bbe80c301841c0440185e20e0a06ac1e307b603520f3c295013d035e0cc81930f22064c0cc80d70fa2066c3e986110a9a1f5429e8ed506321f2420587cd03f2306206bc199013e064c0cc87ab06921f1c1b187cb080237b206ac0d501ae13540f345538ade186c2a9821b17c518461348265186e064c0cc82070c2225cc478824312e918463e482470f551446107804889631104166434b9b320d2a1f2c7d9125a08d449d42e582920b92120c51107ca12c41208247126112c625889228be7169c6ac81ef83f607bc454425d8472189412e45f192de02622ddc46119410ebe1d7801704ed16b623086108b4f169c4358d5910ed169e2d3898103f2267a2d3c1f11ab2261a2cfc5290912148a2c0c3c302ae3a0416281571ac6358408182c08af30eb40788d32815310540b880a888430134070812f08410f7e00783de83b7076c19c429b91c20a6c19e834311cd154e30d8c08843f345467a821f19b110962128afe8a9309ec0038e9708d2115c17045479ce62002284c2eb0be5137601b8ada897312e42844425884a32c226dc859046e2152212c0f118b905ae1d8816b0849135e2dd859687670ecc05d44af82ca10542a980a88953120420b845c81f303e4649444d879e317c2cd844c8907049c5c24137890604dc5ac813516d504de0a581371979120e5b78cc1026633a223cc617013d11a6005806a889f172c1264421882a05c462b859f0151019e00f817b0096019a209c66507db001c13c86d8809f05dc02743e58a2216b2110c22106e10d2e1a7834a8667135419943bd847a1e821c4c54b0ef10dde0aa863281fb03f4668436b8f3e135a1a9c5f1000d09461a2825086570d246f2432788f21bdc5b9431186ca08a419342e5858e390c13842c7802a015a148cc8101d6316a146cb1101c23212142c3b116c5069629685248143019411f80a0826312ac19040b98956027a030c3310a41001e003813100c20a1405c853d0a6214ec3a1874705d21d3c1de873e817302e4030806303490a160d28e9700c2001c14285c703490a163a384d90e763bcc727427585221d9205cc0070d85018605c8db700c102e605c80070e8502e603080b9034b001c33540b986ee001c39b80070d223a5c2e3873b0b4e1be430180b9010a1b0a05ccd5b000e04c405c86c2829f366443a40b98b661c42030c74b000f02e403086d30172018413a8789034a001c098839f0732002c298845d029e1c720d2c1a504eb018405c8e970d0106960988061017209d43c287890f1a1b4c1748365034a1ab213ac00700c202e429e83750d010696310871c82d30804685414f80e2111c0328bb880c301840a780070a760e8c0db839f02420d4a0a7c061000e14ec1cf824b024230dc5fa821b185901860a78007034a05a403087830d5614c43c58411048a1c6a030c13100c20ba40a78007017209d432c82e90ce60a3213ac28d0c06356c4ef86090c5a0e8c2e38e8f1de6107c13a847b02fe15e40db868d181e380410c8c2684eb0f9c13a84690e4901860d280b9050a01843b34285834a053c35386750e560a146f68718850b06940b480070a621e1c35385810c020a1460286ef08d219ea142c4ab0ef505a60b480b9050a0b1c188428582d2053c098828505d20cac14686031ab6277c17286668657171c05c83119de63132142c1a502d202e41cc867b1d1e171c31e4169834a0a140308131000e053c1428169058e0ba41f4828d0c0618146ad8da113be0b9436f87330eae199c1078e7d0df50b9600382d38496135429142c78b8e19f20b4c285034a053c0038131073e0e6400582c70d5615dc0e884e108ba01c438d80db03f201940b4826517310b1e03082e9051a180c6ad89df03a208cc70085770d190a160d2814f000e02e4098876704ea0b1c14282e91cfe311414683110c06339472b4285868e1da414282e50aee138438d89df00ca0b4a163c14f017206943b38347000e04c41b582c706561e2c3558769010a0a141728af715b2307c26d8602865702e400381a50ece0b1c1f1813105d20f9c3b68c4509ba14044af822b062239f438242c7841e))))) (q (q (q (ReplayFast.packedGroup 6 0xd9410a426d90f227ca10ace5b0c06356c6f689b8833308844df41938326051c0a28b3c83272cac0a58bc8831304cc65f41698ad20b1a06ac87b1cf20ab204bc0350ae1012604b804903323adc0248199012e035429b827281ab01240cc809704e614f40248199012e09ac139824b0a3a146c06a835711823b8400683c505060b344ac8159017a06ec0e383a9081613e4785869081ab3b842e3826c80933a24024406f8eb211a43324049809201bc04b8ed480df05a406a806f0f81035606a806f02d2212206ac06f01aa21440b4c8e90091035602480970496035429b826e81ab0d9406a8e5b0c06356c037881b1bda1ff206ac7a700df0354024809709aa092c6f1806f0a52182c3d282011d3a206206ac1890092025c26a824b04d601bc294817f03260fa422280d50c1606ec0af841f08ea18ac0b487a88313012404b84d5049609ac037852902fe064c1f4844501aa182c0dd815f083e11d43148d4d1e6a027a024c049012e153429e8ed307060e0417883310a42182c34c8157095e12a206bcca9193a2c42037c0970c21012606b88090536035c3de87a3012e14dc0378049106101be3fc86790cf614dc2648355042a1a8406987d100de20ec0fa80c500ca2e9206bc0d7101e035c3d887971002121420840d781ae0d043e140d785360aec1a48365012e027c21c87af03121edc69c86051a9a035c26e87ab017a12f40df861289bb021c26e40d78536027c15d809708721ebc0c487b706ca1efc28487ab032602f471f4049812e035c77781f5006e01220c4c65d0cb614dc264821509fa36b435087ab07c61efc0c487b888730aec31b854708210aee3c782bb0f31035e04b80d704e50f566548b0301da318214dc29b10920a6c404829b10960f540fc84e687ab1e8c14dc29b10a20a6c3e0829b101a0a6c3d3863710350a6e14d87c3101e0d0615d881c85370a6c79686031ab60d041ea86950f610f5634a87ef1bda20021a0cf2d0c06356c3c78ebd0f2d066e01f8ec68263037c57c40979d12025c0cd84390382058204bc211040e16a4098880d10a2083c09887d5026207b4107834110921e9c43085ed0a221bc404f840b06860d9c04b85751a9a36ec31d853d164504c62d4860d0262203c0f684a1013d04c6270820f03da22ac45183d50261183630687c3098a07b4717809e8c1b18340f682431e2607b404f8e470f51183626281ed013e38bc40e4341868216a4306836f053638143018d5b103620344ef87c08683083c0f683410b5306640e08e9b12b205621a0c36f05360d04270880f1e5a181c300809f094204c21a0c4c50682139c3e182bb84860aea273ce47013d0d0640e8f2d0c0e18041a085a909cd1c767428cfa8e370d0c6dd432b9d560caa34ac64b013d190e1a480850af6396a2b8c349010a190c72d41f781ba07dc0628571195104c643388ab07d204c2349c0b31bd1073660f8c11039a2f7a257c3970c423ba2230c129095d09fe0fd827e874f0e9c23043df81d60f7a1fdc06507f51a2e44b8c32834b14b40d24619810a38222a5c183142512f62a587e486bf0d7c34543f9842612f41fc44b58a66132425a88ee8bcf08fc4d9410784460c8c0448107037912d61ff84b4864f08fc349418983120c9a0dec365037913a6299820b09aa18644b584e8854f00dc17583eb054d13760fa84dc864f0ba42238326896b082426a85330fca36b42f384b5097a1a544f241bd837a397a38cc35f0b7a1a2a38bc1230ce91c560fc8ccc8e270d943ab82e91c691c4612288808df3225c62841a5889e069212cc23904b10fee17389dd07f507760ee88ec84ff09fc0fa8a4a83cb079437c470d9b421be21f8c18f07e11c2e45c816710b11c16480816713b11ac635887a68e03222c0b3885283bb217c0b388ea83b707740ed46ab810a1aaa37dc27f0b4d1be61b38f148be30d3c0ff80850be11bce44b8aec8de320d401b87a68dcf0a8c65d8578884b109437346ef82aa3a2a375cba9025e2e8a373cd1f162e0a8468b46e3876e1c8219bcc87199e04bc5be42ad90f62cd20a4c149171105ee67683d918fa00c4156405982f6103c02c4335866e0cd21f7c521083a1752142c2851c0e0fba013c023004d031e00080c68dbf007401c46d786aa358a36ac0e116390ab601782ac884b109468c82a31629109614e829f16310f3e1e784248b3705245be43cf879e038c0758af4879f322c58c80e11961047e091811e80bb03640f44059879e166a001c05900060172226c40f089900162ce80048da70ec4587828480b7016c7218b0080b7005402d44af809a12ba368c01118f615e2230c46118c91b3e1e181571d011b360718d268193073c06446cb8dc6349a1cec12f1711079625581e4871f0e3c1ce84428d9329ac53884ab14e51b1e44b8c288d872dd463f812f199119de614867717811aee09181ac8d6b323c5c3812f19ad1a1647e818b121510ee3d7818b0f7d0b6e17a82cb08760b6a2cdc0c70b36112a22ec6211dae1172188c239062116ee342882883fb0e9c2dd41ef83fa07ba2f9c24f0be50b9602582e4858f052416343ef81d60fba030c52f00c115e600885788d2b11542298457000e0e92259c9e708a6115409e800709650aa61c582a88c9b1a5432646a18a6e1a82163c04b058d16b61e485ac8d631ea40b3878e889b0b440bd844c8d5b) (ReplayFast.packedGroup 6 0x52c5a4417585261022098cb3f165e05d459b40e787aa0a34073813082c7099c024816300a1064e638814516cd058e0c98163025a0e720b1cc9102662d520a4c14919222d540a58c988293058c0a48d2882c7051c0b1419384ce05fc024805116d231cc0a2881482c705145c9415d832619da0adcc2502962ce207dc0fb02f5049637c80508217225c61f40db9e0e0142062c36507e2063c1918688808b04641138cd8802f02c40568ee11c7a0142005c15b024a0142003c10b000e0574747841f000e09e436c80450d5e0b8c00b81630746002c1c880c509820e6420280db0aa234c40fa81f7068e0dcc3028d4d035a1e2c3be833f0ed106b61f38670802f0b8c1c883990016101406d80c50aa207d40fb8279073e06b40b1834703c209d46978b91002e0dcc1b086090c5a0754230812119c507de062836306ca1e020fac3ed0cf5036e1f6867b0092031474c80da83c303141f38274835b031400583050f11036e024839f072203142a4844301b60144005855b05c606b421187890efa1d1c5b9850104561c3430241ad86ca031400581ad0f121df43a3830516e6140425c41ad80161a041b2834706e618146d087570cd5057613d82b081b703141f68682818b0fb406d815d03c214b40d681e10a5a057402880c50cde094c33541e1800e057413c89e90db2395402880c5035a301a0b1c00b0d01057e119852309aa09020aec53102ba07442bb800b000e09e413d86d906a611a417782e10a3e0d5c460415d8802001a005c3ed001604f4003400b8016196206dc4411d1d002e6db800b008b001c13c8e368017036c337867b0cfa057c0ae827b00160114338825105d6181c30485df1b3218b4747841f013e13942a784a5054e199c32f84cd041a02f419c81c903c238620afc3550ce219f406d866f0cf6094430785d302ba09e425886830cd61fdc209415d873e0e440ae895d0885057606d805102ba19bc113866a82bb002c69e86c700a1036e00580491a7a0574028839f07320e4444b853705a6104c2a4846901b6110c5ce8bdb02de18ca0aec543097504de09b815d00a1042e0038279100d031633e818f0cdd02760af80b500a30144085879280a3085402887ed021621fc04e80c51a72180c6ad89df10fa15dc031895d11150276085885280a3085408580c500a20a5444540518216031469c86051b42180c2de8d5b06ca07d40e588e910a6027443f83111b3e08e428082291b6a0c9418f82250446022428680510157058c65585a1015507d608580c51a72180c6ad887d10a6277c43f41d7860610da0ccc5371859042e0628349021607d404e85770fda3cb43028d4d03ae066447489d91e6a08520ebc0c50692042c0fa809d0aee1fb479686070c02092c3d688e9042a2434255820705b23b040eb8c051215066606283490aee1fb479686031ab637b4474819883eb07dc3f680c5048e0d2411481f5055a10440ff83650d120a94127890d096a1a120fbc24703ee07fc062829f010a08846cf429f92ba24320fbc1f5018a0a7c35b82bb03ee098215dc6b908621a12152c0c5069207d412381d703f60ab43f6895d05490ab665c8f2c854b07d415281d703ea031448688fd08e607de2e883f703ed0a960eb81fb053f11940624247818a24040fa8e010443356c30181f79a7208520fac1f50472179a0fac901046e23f2085c10b03ea07dc062809d077a09341108c370fda14ac29681ad17f619d407286848443027406285e50fb907de3ed81f5821607d44e181f711fd08062998c2c83ef027406280630472273420882ac83eb042c04e80c5069208542318d3883730c341fe410b821603140fa81b91386085469c86031ab637b411041b9821608540dc80c483eb042c06288ff042a06e669c864b0c0e38543f6410b837223fc10a80c51a72182431686071b3218146a68363010e06e41a483170c2e025404981ed03ea075c48684a51bbe1fb401a827d0a6e042c1c48c2d04e60fe427b89051216141c0818895053e38620dcc1b9042a031469c86031ab6277c4ec85371366091c3ee8c3705ee09940cf8e1b183d06e606289c3042a34e43018d5b1bda26c2062c0c503ee027410085390a6a06e428287010f760a9448687051046035a152c1b902ce21e43d6420183ee027406282010372178c382420183ee027406284a7037107de062853d03ee0dd43c941f7818a14f4169854d03ee07b413982a503f208040eb819f0fb50a964e681f503ae067c3f541f7818a14f42a681f706ea1faa0fbc0c50a7a0b4c0fb83750fb507de06281b91c8e0852062c0c5013a0aec48440c5818a1f9c4fd8909057602744eb8215054a1fb42bb8ddf0a620dc44e481c504e607dc46142a58a020d9c25586bf083e376c16582cd117e27e4171827d054a27aa15dc8870e0e1c244eb82bb0fda257421889fb1e320da215dc88713ae093c7518ef701ae07ec4fd81d7096a3c62108c34b0b99035e11486aa818b14dc10888870fce0b4c139819f13920dc40eb81f5018a035c654803712e2034a14dc1fb04c109761b2822904b909b6252850709f5085610a826d013d0856483821513ea0a6c04e82bb11d2271a15dc21513ea25743f689d50c6e2212156c95d0fd90a6e4ea821513ea25743f682390535085610a865485371044442421593aa221410a87ed0aee377c75489c6842b)) (q (ReplayFast.packedGroup 6 0x49408f804882c7012404d8269078609cc0b1821484d33c9c024826905733a3404d8b4110e60122137c13317e909a618c826900920624135cd63059909a60c18049013a06260918520830701241a58520830308a412c406f80de0604024879b0d6236dc0c080490f361e3c03787a90f46060c79c83110f31060e037818100921e6c35887a90a6630b4114879883031e540c48183030a06043cd80610f2214ec73a418984d201bc3d4818904561e620c4c26b03121e6a135c06f0f52093c11686bb185a14cc35842698f2a01bc3d48799023208ac08e8cbc80df09a4037879b04d614bc3d187950f1e02ac3cc426b80de1e6c13487950306195c13c826b044e1e62135c6bb19d501be134878f0f321e5408c85310cae377c28a839d077e12dc21582470a4201bc12884df175509a60e984a502fa11e43d1423b84521eca117c603029908460ff823b042105b608181a8828b05b409983e8825b09a4635814502590426084822e84d30cdc099812c8313029c6164127824e0622133c129024e2db2096c33716c204b45a6419383261ad2124c159049209ca0c9c193026604b45a94249841e0ae2117c4ef093d085613580a704dd080e0e786bb17c1073e0c18185104d049e09f812716c105c646e8214814f012405383f501a905b61e58b74826332545c581451a21029e053849101970fd420240a784d2099c1fa83fd014e03d4080810301ba032a064c2a3045e3412053c3fd01ea040408180dd07ea099c1348049049e14c40ee82030b06029c5968add166a2cbc59b8131003a032410d81cf0b2e171412440a79126104c0b681710266029c6154171803a2fa45f580c9058a16641d58bec814f007409981711846029c1628599184a0eae2b182a3007105b61d5816c88272f340998bd287570eac2eb8d690b260074064817117d105b65ee8bf3186a05b42c9440982662cda101cc1317ca04cc59940cb838e0124127889718361a2c3798bdb0c66311c42181cf003a0f340b6820309ae032a202c84100910ff602483f986820fc416643f5823a01221f9c1cf0c350f5637583d487e30f0c06043ef999633f40998b7687db1f8429343e998ce2d740a28cc887ab2c9c592812d165106b60d68b79028a320a1e5cb5d025a2d22108c21104c10f161a484630b690ef629984b30a250d6e1a4863e825f14ac1b9405b825e016a192c1210015043e1f9810e819303a4064431f80323d020acce3d02b1058629f84ba827304e40b0427f8df617cc13f85a6863b1064165427f84fe231a18ac98d134608a44cb42db81360552169c22d0d450a766128b39028a2f12087c20d021d08be150829d1619081e23e848d05b5011e70e8046815708e41ad85c90e321892044c3490c89014e280831104720d9419e8d39016e15cc0de86031ab616f41928d9f063e088c1128053011202aa0eec3c30245046e23d86f7023504a66738b7d0252333a0e8c0ad001906666cb831482fb14bc1b9406190be05f4462806111da066411488b6833305f4462819905be018447688df116e34e43028da10c0616f41b282390a020c44112850d02fe045e08b841f026d06660be88c500c236dc0ee417d8f4a21e403088ed05be22dc28080490456237c724819911d50186030895d077a23aa030c57709c2022c0e88233113614c43548ddf0a2a0efc25b817d05be0c64468854500c20b8c2228251045e23620bec7a50d5200346ef84b70a6214541df84a500920e7445b889b0232237c0e882330856081c123828f0a420b4c0e3844511b21d5418e806502fa17aa1dec0630f49014678180508247048c6b741e1824607821d4c1231c890e9671f80508093012402843a3824617ba1c7c123071d0e7e34c805085770aec028439d8246193a1ccc68700a10e4e091854087231d140284389824616c2199c12306650e0e091858486e73954028409b8246026a1b8ce4100a10dae6d380508367048c0d94353824633121a5c12308350d060918d6083ef07dc028433f885e01420abc15700a105560aa805082a30544028415382a6014205ec0bd00a1030609180c0834f048c0d341a9824606a20d5c123035506760ce8050832f065c028416182c20142191c43f00a105660ac8050860b048c221411d824604720cac19500a1074e0e9805085ef110402842df908e239417b8957010a0c1456a804900a22a3c5158711048a17046c780a300be0194564864705ea17ec16f4305860a14c417b4305860a0714289430585ee01240288a8f14560464327830511ca12ec38a8ad2860b0bdc2bb84e085ef255c17b8305155a21bc423430592ba2b4a17bc8e515aa0bdc5568a8f1d46255a17bc847155a2a3c114850115960d9c0fd89ab05ee01443a28957083e1ca46e342f792ae2ab4547822702463c6435588e485df11c402841419662050459e42b9838e01247458516824b012409240059ad20012003c00705710b8600384e885b7001c37142d9800e0fba02ec00700b90b4e00382da8577001c34842b1800e131a156c0071acd0a960038702853f001c326428d800e0f2a13dc007138909e6003843081b3001c06c4275800e278a129c00707e909460038d9a8497001c6df4247800e1752110c0071aa10856003836a840f001c69f41f7800e10f20fac00707490036003800c83c30e4c28541d5809204e402841ad828e) (q (ReplayFast.packedGroup 6 0x2420a0c049035104b60248a611252291c0b38a5e818f01240a0812d024a051410b8d8d10ae24a449386bd06920d8c69c80910c0a00d401b8d4d124a18d41aa828b057e13cc0634145828a05060a0812d024a07ec42b4145809209341208c1481e7012407941418092248c096c12d0267012416b412d824a01240318a4b0e62060c13c84e10322012452588a903de38cc4b64125809204944c487c911e6018c16b8986824b04944c288790f910496024898111e61b1420888668223394c1d3410b8216126409b40f9809202b40588058819f0124251824c8197116422d82a4818f13bc28940c3809223245578619128902d6024824c814f04743a44049824a0122035c1ab1a05012606580b50786031c0358049033e0302035c06b019602d406381c1014e012406780c3034203d40ee838f05e606dc0e6880e819f02d406580c700de01240538c2d00d6033c1e1822b0182029c02481a10f6610441198162819f205c115884a80d7031c053806a818f031c1078272818f032c05a80c387e2012205ac14100922d3c065804901360124053874880db33840998b8e80d70ae4024406781aa0bba02cc2ef0e92056403682ef03520bbc05a806b0a1e016443c842b001a019c13d808d019a2374104828d022238e4129835680b31a4c1048058816b01b417786bb1c7901b61778435016901ae05a82ee80cf0bbc02cc24d048204b2023c0af019e0a9200fc3cd0b1615540638d4680233c9c614819700b2007c1008c2d0a5a14ec09c845f05fe122444c81a70022051c5d18c8f02ee0b441768c688023069c023801116362b8c58b840f07920b44224862302d22b82008c1a701e215e42c785ff00222ed45d882a3074d004607881a70036019c0088d2080cf069c2bc858f0ab207f2023c3b1176634942078b830a060b1a00fc197003e01b40358533196a011c033406d8a5a1a3465a84d5004a052a035c19700da01ac033406d803e01647938c29196a31745d3853b027232d422f82ff091222646588cb3195e0f2420782d10892188c0b48b5680d7327464f84d507160e5c2cf81d903be13040e44047996a31e401280f9008e126a033cd850649007e033813900b230a400f8c91176e0b945c4401f81860164793845f18521224296853b0a662264035801f176a34841728144803f103c00f8b47165101ae5d1801f191d019e09c806b02d61224793806b02d614cc2968059032e30a41428049113201b407181471746323c0338b4a80db2ecc6928d1f00ce2e0a035c0591852125424b84871a562edc69180671711016609c805900da01ac06183cf092a1b54648416b8d9a3242036c19700da187c65a8489027101b609c819708be30a41428f3d18ba32cc5ab840f002a05aa02cc19708be04e402c828500da30a479e8c5d19660cdc5ab4285834e14ec0a4406d80b204e422f8c2900d601b41718499028e34ac1c08b1c80db01ac02c813908be30a40368495050a0dd40a38af519160a8c2d6437586ea0e0620786d280db01b46484285991e3484692828516350dd658d833715c10bb60a38af5191e0bb46454337881e2d1a035c02100d501b6695840f168e2e2202cc139032e30a422b8489090e122c30f8c910292349c6918cb5050a2c74010806c803f007c02c4197827205740cb404f93ba16ca000c9d10b4615b402582d100aa00040274273828209ca182c4810922148217ec71d18590bb6151846702a632340fe82ed0bd21872148c34102b9031611680c481d303a414842db832e0452148c6dd0522120c579429181e20a4215bc195022905de0bb89d105a216941c342758416092c0da81c880230044373416d82da055a134c09b0259099e20c8304829731b429041438e6a08ac3af4141814e01240a0813f8286052c09f813317c1052e41c8bf8828720bc59841418092029c09482db075104a60948c29180204fc59e41298252052c0a0412997f2050c59a41278252049c13342658c1614a212bc4db10b5093e1a4869c81d31b7407780e8824b14f4092420d877613fa0f4c4d503d1034e069889d01a6213c43c891f145a083423282390af908362c380d3109e093c517818f10f228b40bf891f00c628c4132820d010a0d2438f825704aa3c4404980bd072200d40288115185a106413a84eb09450996795835b1415034e0c5895b0316213c43c82df00c22b3c69c86031ab637b42be403184662194120402f806200bc46d80d2825b04b419b420399b62c1c1508cdc8233105c1234007800e200c412809f00de07e4043834f056d001e0f388250cda2374408809f0c2e129400381d3072a047c3f981190405079e41581e71049092605e811083ef23740fb42438a5e145210ac38d023d07ae10581ea81e7085c13f80f283ab089c116874c835f2b7c0998b04835734240a58b7a828f322424c8c90828b2d5c5c3844d170904c609881450296051c5a641458b36321a079c1450d8503a607480f315e1062615086150ac61b7a0c1c18307ca250c1218a4a83070f945384125824a07040c481d503120494024826507da083c04e81830662134c1c2848b05860bf40d541899e4e01240d786ff024a0e04198818907860854293834b01a908560248265075106be79380491b6e0e241c08331024a083c1ba8f2700923a441ce81af0491058e0918524824b1f841348163071a) (ReplayFast.packedGroup 6 0x194174844705aa028205bc5ed008901a66bc8044809f013c17340538a3a04ea028c0bd02290116024805100a601a449980b7008a254205bc05310ba24cc02880690452051c17d816b069217940de8925094a0b844a7805310ba01a4028814705f605ac2da860f0ba624cc0ff8889122d011629680db034a0d2c022891680a30144029894c80c71044030405380a2014c0318879106502ae104824880c70144029806100d205ac028805314f6371c6ad86031a722af2029c0ab00d2014c29680b680a702ac034806302ce014a031c063106d02de06d8227185902ae4098063809201a4793816b016e018c0558a7d14fe04f4457819f025e02143018d5b0b66283a05bc0491e4e02ac031805303562352029c04900d208e4793816b04520c4420888d3096a21b402988cc81570124296806900c605dc6164051815624cc02881cd02d501460558051028a2544099894f00d202dc48b818b042221720a2c0ab016e058c03440b780a22494055c05100d202ac40280b702d636dc4378a52816f01240348051015620140318a5312ba29540838a34815701a405580e5016e234c4ae80b7015601a446a88af018b08f42ec40b7815601a411e808b031601a451280b7141d02ae0b58db700d20314055818b10f216bc41a40c5834205aa055c16b1b6e012451380630fe9014603480ab00a2059c055806900a2136422f885d03fe0314499850112920794206820918250316034822912650146028893300a2031403480ab02d621742da860f0ba61fdc48b40c59b6e253a028c069015601446db88d314fa051406b40518156072c034816b0352041c0348329009201a40b580ab06ca1414062819714ee34e4302860f1a9a174c457881300a20c540c8829a80a30cf410580bd0c2606d41c8819500a2106404b829e832f02ac1b28069032e1a241a488ae832f065c0344107862208e4114850104ba064420884f51ab616f40838d9e835305ac055806914fa0c440a2c18b144d02ae0dc80ab028a257441a4089847202220a2c0ab0f6e06a40e480ab809206e40e680690156018c0a281d8815706e40eb8965039a01a40b5894f144e29f411f80aa83af06e40e6823303ae0766024806902d60d1c03189171266062c42e81ff04c217242e885bd07ee08c470282e906be07620ebc1b90466075c29581cd00d205ac4a78a2714fa02ae05588d3010a0d2431381d9873204ba0ebc1b9039a05ac0eb806912ba253c5138a7d01560dca0ebc049037201a4031891712660dcc08e8044839b21e43db8db7106a01bc0e4c7f500d2062c1b48812837301a40dc8db7158a25444378836837323544a881ab80d205ac53f8dc71ab6180c69c8abe8353012442e879d00c623544ae88d2834321e4037419f9a7216d446641978316283a0c3c27503e901a6024818702d624fc54e8d390c06356c03488bc831b0bc460e4187809221e440f418387fe084c05e82da82ef036c1138739077a29f20b5ca7902ee2b0c0b5895d158105ae024894b02d62a7a0bbc83100922a7c1148501129608e455d88cf06ce371c75180d70afe07ec2df8da113420894286841f02560e420b5c86f106105a602486ba828f051c4a7816b025e05a44a682e9129224cc19e8b730452140438986050c1e36842e98359083e1edc1c886ad10b905a61b28169124a051c4a7885d0b6a18146d089330cc20b820b4c147129e05a40b5cdb7129505a649981638bca21720a3c1471292252c79b86051b4216dc4994145828a24ca0a5c0490aa230b20a3c147061e1eda0a3c85d025e07fc4a484ab1b2a1364282894d028e052c4928933045214040f2840d0412340422e8cfe829712ac2c886410ba607cc48b41478fae25320a2c237122d04be416812f10f22ad2097c94700922a6c0a28ab902ce04bc55b41458092257455b8063105904be0a2812f157105160248a75153608e420888ca825f012453a8a9b0a5604bc0998333008a288a096c04900c5022e04581f11aa5031e12584f68133238c4aa8dc7151900de0248125018e00dc0f68217025a02640428145149a051c270819110f201245268a611e56354a0a3c049024a031c01b8217025a02640a28a4d14b60c3c5308d390c06356c6e38a3e828b012409280c7006e085c09680991b6e05140f685f8828b07b40248a471d4628e204cc0991b6e229204cc049114622ac45081ed067a3cb430785d301321a6c130412d90ae04b443c8928825b00dc06381ed125e16d430785d3124201244918889122102660248f3b1141014e0c68052806f012443c80c7013229344918a47114229141b383491cb618146a6803703ae290201bc0491142031c5268367024a00dc2b8409990f2031c0928099025a24bc494892710ae0d9c1a485b5006e18144928d4d03ad04b60a2812d115629840fd8dfc825b05141b3812d114a0cf4447823f030e051c344412d86ce00d40fd8037068637942ba8d991a9a17341958317025a293c13e81b909c21a5c503414594ae296c451836503f60caa04cc879018e04940a2809914ae296c451836503f6190a04cc125018e21e40a2809907a222ac53081fb15b5026609280c710f205141b38099114a0cf40a588a5045a1a7c447414b828e014c44f41478452227a04cc879024a07ec0428343182602641148d990c0e16d451c4145925e24a442b836503f6)))) (q (q (ReplayFast.packedGroup 6 0x70c0e2c1d100cd070e058800c836310ac09e811f00cd04f6145800908560f0406080f50b02040c09e8331051a02d429441938782078413381d9027613240068d710b2a16041ea872305a2064a0c5c011030203e643c8168809321e40d38351093a03e4006819b0136040c0244181825204fe04d813e824f090405a8126829b2b9c61382a1184504ae18480068233349c58e80eb1969036e00886ca8197125461640218042003203fc07f000d027e156800680bb02d4126805c806f02040034025802e0032011c017013e06ec00681c1004601e4015802903d202d41208007019600da011c007013e06ec00b800d004a070401181e9006e02d412080cb982a0fcc5ea409f813e0e9203cc079000d031643c8006813f0ea41f880c1042a04da037c1bb0382078c1204059857a10940224053861a0112023c2a10089001e03780c500b2011c02980db0a5a001c0ff834f019604642fb87bd0256089c0c7862f013d04ae02982f703a60b2c25282e3038504662fb87be808f031402980f9008d036e062805901b607fc0298513038a307a06dc053018a016410b8279000d032e02980cb12ba0162065c66900a613640238817029a014c33482791032081c03781ff0c1e174c3f886970f65011e0238118818b2574029408985ee04e2029c089018a1ec403780530196200477b8dc700b2356c30185b51b6e2022062c0530196031406d80c500de014c0f880cb1b6e3a8c40b80b9013d0316037805301961ecc2f280c50f79035e1148572807f00fc02240b9847a3512044c08900a6032c05c820b013e01bc1b380c50f7a06040c58c1303f61f4440b85010472371c06b857f0b7e368411182250a1a06c4095836a8317031405c8053019608a440b4181894a01bc05c80c50f7a021404f80cb06ce014c38d85eb1ab6367c40b40c59b6e022205cc053013e34e43018d5b00de02e46e386a5013e34e43018d5b1c0201ba05cc0530196022404f8d390c1e174c3d98229185a14cc3df87f70f5d02260298059018a032c029805902ce1ecc28081810172257a029c20703ca01640fe80cb00a60224104405389aa032c28081e503ce014c0c58059013e0994787839e831707f4065818b0402073c103418b840e032c0fe822b03163c9c06581f3084630a40f2805300b2027c1c484ab1a25079e0f281e700b1079610381fd1b6e032c10081cf80de10440c5c2450315070e272809e831b02140fd8d5281971f0c0fa87ff047e01bc06587c3109638046ad822e819736dc0654185850e0112062c4d9030a031406541859096059c3de40c582ce03120c0c1670475031602c809f00de07f40ff8f270f661ebc11b80c481b7059c02c40cb80de3c9c02c81f50f8620740698368818b1ecc21d822904b616da055c3510089014e2f6806f03fa02140c58f2703e6011410384cf03ca0bc40298400811301bc05c8ede808f022479381f3008e062c0c2817c8113011c79380890ff6073c0be4089831e05f2023c52f00de094c02381fd031602141038089031a0792044cf27019607ca023c52f0632090c20b8f27046602243df806f00b207fc29786ff008a070c40c80b50abe09642f08035044e1f4c02380aa811301bc02c81ff069e090c20f86ff094a14bc2718261098617342e785210c0218b4222832108ee0f9c17187c500890166107867f01123c9c02c806f018a206c3e087fd010a367c6ad85c90fee214437f852f11ba12fc2e58251107a032e267831900890316406881b0f820224037820f03e23c9c33f8249016a060408c8850811301bc40d87c1018a02244268849041e371c6ad86030b6a036c42840c5841e1c5c107831b1092083c0378349018a1a241b1809e818b083c113881a8113083c044818f00de206c11386ab0f8102263e0806f1092083c04480c510a1022640d820f0cfe022417482eb107a032c0224107847a1192062c81b018a041a08cc2430dfe0efc2978e910232149208bc23906221404114817f0aae045c11240599b6e2132024c04900b1095e024825682db01240b64031809200c20e7c049039d001e024800683cf01240f34273809209fa0afc04902bd09be02484b4834b01240d2425d80921b22120c0490481094e024844e849b01246fa4249809216ea10bc0490cd9084602486e4834f01240d3420f809220a2104c0491005081e02488108403012441241fd80921ed20fac049105507ce024882683df012453441e5809220820efc04914d50766024855083af012455241d580922aca0e6c049155d07260248aaa837b012453841b98092262a0dac049146506ae02488ac8353012453641a180921cd20cfc0491441065e0248a0c8323012450f418b80921fca0bbc049128105ae024893082c701244a241478092085a0a2c049156104d60248a728227012453740cd84de2d02008c113019a02b421381431bb60042066c113016202b406684910e91044e0668113078210a412383048227012406682cb06120e0c245811d013a0f1c16c40cd802e03341a0815d002e03341a08429023e0562066c0cd0852114c08e841c819b033421983c7023e002a066c11f026a047c123813702b2081c23f8529038205140898049001a0334126414582b2003401f8d62828701240ea8142827b0cbc144413b86aa0a0a097c9b50089045615e804481970d7406581d28143) (q (ReplayFast.packedGroup 6 0x284a030c02b126e03fc015893703960184031c17106fe0b2c16480ab064604f2030c93d0d82006c1168119084630a4006809b02e200ec6b283f101e500ae00d802b03e2041c0f889351a72183c2e98869122500ae030801b046a00ac0f88465069207c40318261029e1732031c17f011219ca030c5e501a6179411a81f104c217242e88d5b07ee34e404c402b869207c40438011031e022c015893d046a089c1be8035002500ae08c80350055006e03682df01f2018c0ea83650036018472d86031ab6044c6f6819080f7061416e406d80c636dc0a2806d0035001e03d80068197032c00341298252001a029c053000d01060208006807b00f40034171860e001a0b6c2f5000d01d603a800680ef01dc0034169832a001a01dc03b000d01ce039800680d701ac003409981320722066c0cd1859022e11e808a826309a409840e3802207da037c33d00dd007e071801e818f0044063414d8022099a0a5c01103b9052609f82ca828f00440f0414380220e8a09fc01105ed04f61498282825b0a4c205404585820112094c2f90089049e15580448083010402241238502011208fc2b50089046e1598044807b00f4022411785160112086c3550089024e38581aa810300441c94063800e21e408d801b00da03e403181d9094e2a52031c11b05be006c03180070036046c04084e1067a34e430186070b7a366408b8061010a17e404981fb006a264c08c810c80c72a2c11c80628237006c03680f915ae36dc16f8a9700c2371c6ad8603085902060038879003608f407c82df01020184069808a8103020416f401b823e05dc07c895b00361384040c3c500c100ae2da8349010e07c42bd401b81f2256c0bb800700360c2c16f80610b6a183c2e9802b02320b4c02088f88057001c00d830b05be03e44ad8177023601842da860f0ba60d24015401b818a0b7c00d8044805700ac20f839111f2098c48e401b81f2256c1a2817702463cb430785d306de0764003811b003624e4015841f027205fc040825e824730b408dc0f912b605dc1148938823308b400940f981f20464036895d0289022605e808881f3046c297806105be14ac08c8011000e01b400d8a95011203e411c817f031a26b208fc0c505bd046e00883728233254c06282df022300440e984a50c2d043610580bd056e0654041810c8217100c022410188aa114c12582e081ff00440be40f980220bdc0ca813881eb00440e9407d86020112036c12d000d016603e800680230044094813f0023047406a811d002201640d381690202071c00980f50922124c03640f5823a0044085851881d7089c009401180220b8c165843502d10046171801100ce0c7408f40db8542046a023c2bd008d032667b8b09054233e2063c0c9018d035e10886e104521bd2064c227045a2a4a063c1cd045606a2060c45115dd020e1ec80af02b204e420c83b7030d01ae0358491059e01ac0ce849103460a42035c06b0a2a12040d2406b833a01ac0588143010501ae0d1819d00d60ccc37c83f10e9101ae0358205099203242298455018e070426480c9090205240ce406b834601ac13980c0819302d429340c1833a068c0a380f31a06026c0d6406b8346067406b827301821bbc03540c1833a068c1a080830182123c24986cf07de0af40d780c90089035e0d18146818318f40ce408380261be4367874880f308cc37e8257099a020449c8935126e0cf469c86070bbe366403c88f503f60a9c04a804501060d541ee81ea80f3082c3cf84cd00f1020610582330f3e1bf44b284cd046e08e448c891b123e247469c82290c1e174c12b84ad11e201e6771800c80df0d8c318402b92b6035c49c401b80b2006c03c8023017a02b4006802b005204740dd81c103d2049a02cc0110606011400d80ad00ea01640ca80ff020603d40068013023a0cd40dd8d630d4e0174120840904050166008830307f2055c1354049817a008a008c2c90596012405e80110136006c06680128023012400d80ad10f20164009801101360034040810301ea358c0cd86d703b206c428e806f08122fa2040c01b0101016605e80498682055c011401b815a09ec00d86cf0045006e056827b059601dc01140138026026c00d4013966a004c43d401b82ba004e02481810026006c249848f00b1006e02480070036016406080cb86060112060c0490299006e009816d0301004e57380f9009203040c08c2900b2032c616814d00262dfc6568d1902d203ac00e800f00ea0f7c0888baf02f2346c28e8d0c802705a403a8013075e17742b2801b17662e9c07586de80370ebc2ee856508d603740a0401380262ca45c18b57003603ac2c9811102f22e1c28e8b7c8197012406080590302122c24c8c2901f22b9c08c80db1a3a349c5c48cb51a5606241d340c18302032c060818081f306041bd86c7030203d402481410366124c02c40c182060502024c007009203046b1815c818322fc024c3c105060b1400883c10302026c024835d02d2048c72c81c48093026c0088c2d07820604024851d082e048c03380c101fe05c41208c20809300441e0818100920dbc07c80ad018200346b8872f027a052a07cc09b002230b40c0806703c207646b881928093062c0088c2d030201240f08d7101f207640c9c72f0281012602481b10ee200320c5c011185a06040c581930362) (ReplayFast.packedGroup 6 0x309402d802717fa0abc0278bc5000630e401b8723014a16242ce8bed000a27445eb8b9b099601cc0234027809e00dc0bf81588017013c5e28003187200dc3918bed08be01ac01a8bfd001602942c485fd004e30f4622847f1882059420a83c90895009e027803700d6002c2468c448007013c01b802702b2014c01b804f0e4605a402085a30ada013c0014041809e2f1459c8015006e2fb4026802707761c8c0bd8bd700ae02a42b58c410b160ecc62183b91889009e01b804f02b2013c01b8c3d00d6006c02c8067016e31140ec810d0992009c01b8c25004a08840204027822e009c022405b8436009202cc04f178a0eb41f58037009e2f145f6805b1671014e24a8c44809f00dc61281bb00820092023cc3d15d2011c61c403780a600dc14e804f02a60e92027c053006e2f1459c8c3f0272013c57480591736017c138858d0ada014c01b800396720a74001405f81c203c45eb84cb1879016602f8006809f014c01b8139187e2ce45e28015053a01cc5cd804b18f6014c01b8bc507622ce400a829d017500de22f805902a205545fe8037187e008c082804e80b300440ad8377187d014e00d805300d62ff2029c17f016200860108036809f11bc236404197da08746064021804201fa01ac0dd004500ae2a98025804a0374030806f004600ac01a80771aca01b402080910ae207ec0b5404180c2009406e8023005601dc6b2806d06ca0d8c0a48a8c8057009406e802302fe00ac030806f1b6e019403681fb0082248449a8d390c1e01e4324404180de00940fd80dd004605fc0c6832b047e0d8c5084025812a00940088169017a0e92012c095009e00ec020816900490106020805100ee0602028c2cb01120b22027c09500c2021c036804100de019402881190e9a24f454680851a72180c6ad8053017e04f40278059150e16cc50b404f80de24f4042804100d6006c1648a1702da013c5434053810e01b40308065023201bc49e808500820ea4035801b142e0bac0278a8702da0b2c5ad872280a3018403280950426021c0368041005601bc0b48051010602f40c183e3146e248409c801b06c6107c195857100fa0d82020c041016e01b2020c36f00c2042c020821300ca0144008808b023204bc49e8a8d094a066413e811500a604a400d8a870142285a04ac98f010e01b41b1806f11ea025c0378061131e00ac09284cd010e06e40368d390c06356c1b18343041623d4011817f00d615c400d8975047e0c9c2e1805f12ba001c4ca82e30131024e081815c805700ac04d8095005705ac043806d005601bc0e58061026604d41b2809700c9021e6db806180de021c0498061010e026c049c0930146021c04f80ab01fe059c51f40ab810e01bc0518085013e07fc049806d02ce28fc12782e30291028e04380a30136024c49040a38126248404a8086813f021c0498a3d012a021c0498a3d01373c9c015409580c201ba049c09300da3c9c07f801b012a2a64043806f012601b407f8f270036025449e81ff0b5636642e68697142d024e043806f012607fc04d8149013e24f450b823f08c9027e049808702ce027a04dc06f010e07fc171812b019608c400d83e71a16181a049c08700de24ec04280931532109c00d8149019605b4542804f1429024e037893b010a021c1a480951e5a006c3018d5b142a08fc2d982990145021e0438135012603fc03640938222077a043c1bd010e025400d8f2700da3cdc3028d4d0125021e04d806d037a06d40b58087002204d405b8f2700360db403781f9098a0f9c653870f03bd026e0438011026a01bc0de80ab0369021e0de81b50172077c037809b026a34e43038601010e34ea05cc06300d902ae1b28312813701bc32581de812b026c49d809f0129026e22f80c500de141403681d90135027e03781ff094224d204ac16b09aa06f4282806f03be097479a85eb0bea35346ad855d0c7230140dc806f010a0d3c0d080951c0207b411986530019026e0af841081273cd40ef4089878204f2037c089117201bc00d8427012622ea044c1ab011200ac44f806f00361a3c0808d82812702240368295116502260378f27003501be04488bb012601b4459809b04fa01ba04dc891035601b442c80a1116205b416440939b6e024a044c0ff00da0444459407d9a72180c6ad803504aa05fc1b78e01011201f447a40999a721824316833d01ee185c136850701b60432032c0651b6e01b2032c065035605ac04281df06860d8c7028d370c0501960cb816b00be01940f7816d000d01460b4805080b305b404f805880a7014c08a408b802200ac08c8a3e811305ac490802b811201b4015823d01160d6c45d408b8056022c0e58132805701b40448859005624f2045c06d01ca022445c8a990057109c015408980da0f1442c80b91165021e25280f480db22d4043806d152224dc0d48089018e004c01a854b0be1022604381690112021c0368a9103520cb449b4087932206a445a81fb126e2a241a1802300d6021c00d406d80da28e40d488b504de0182036c74100da00ec00640879bca36642e68697142501b6043806d1525021e0d48119010705a403ec0bd09a2020c1b8406d82c200443a081a9017a22d40308a3902d204e408780e280c307c4030823d00da0a5c19d834d00fa0dfa036c01b005601840f88a89068637946cc85cd10d2))) (q (ReplayFast.packedGroup 5 0xf8406880b4801700040b880cb025605b4001800900560b3419f807702d20c8c006800b09520aec0678038801725640df800b0952092c0ec801e8017188406084ed005e0082004c001002204fc01582cc800b007468740038002000c0158005027e0b32002c003000a0124003c0010056055c16640058002000c015812b02e2032c002807702d20b3409683b702a603ec005817500620e6c1eb8007002a13c405a80350019001e1298036800b0e94001c00307520d4c0098003002200040b8816d02560b8c0028025006208ac11380c3039100160a583d3058604da001c003000204ac04981408007000409580cb076e050c0a6817502060352000c2cb0006000409e82c880070f0416440018002048c1644001859602dc164813f0012001403580030062051c0a0800d000200fc08b80070b0216541268130801300140358051016e0b2c1648149082e0f0404080010012001c03d803d07420032004c02702d201ac039861f00120034038839b030a01146b584c9041a023c105869309d6003c616400182760002007c00f01ae02d40ed80e6800700ac16583c10292018c0208027074a05a409e80690006001c0388009021a00060ec8000801300b40148009008a165415482b1080d000e03482cb12b2052400d811f0236049c01e800d0442007c00a80b503b602bc2b786ed00060ba4374401f803e0092020c33f059500e61238528806f2e346968b21196e325c2108cde806b023426a83388057032c01382c5013a04841c6813c804f02f41e3802302ae04f406582ca804300ac05a820b00b9007e1298870803b2c4c1508d0c803302b40a3809c802f1a4c27580e8802b198c0ec400f816602c4012821f001e086c10c8cc6801f02cc05882fd004900060008005802e0082000c06b00022bbc1658b41000e003c5ad8bf5019a01340b4815700aa2f2c2b585670da2158462683b709962f7c2dc8005003a00e4629800b87a605d2000c00305962d040398ba100961b3c5e580a7002a054c02a8bf50ad6159c000858b18a60ecc63c8c5517be05bc00f8379189a037c1e98109183d000e6228037009e1c8c5f68027006a010402385890b3a014c60b800313c231e462089d100862e6a001c053182e011c2c685db004e0374005804f178a000c61c83b5003213cc096827680a7011c2c4859d0082009c01a8037009e1c8c5e28bed01de037c61e8bd718f2132c62089d11735011e0278bc5000630e401b8723063d0106013803501ba002c0278bc5000630e400c80370e462fb4574804701c2017c0768bd71736305c1ec84f3093e35fc61f8c43076616242ce817301fa30ba013c03717da) (q (ReplayFast.packedGroup 2 0xe00180490749000e000802b059a2564004817102da04ac065807702d2001c00180b3015e0e8400f81d9002a02d410580170db61acc37482110ca21bb2001c00100560b34191833f048e01dc03a8959004a000c065800d00160e5c147800f07b600cc06c81b7048202d40028203043a0322007c28f0a52) (ReplayFast.packedGroup 1 0x80cb025605b400d80090006047400c800500ee003401d8022800b009400980eb0456067c0b183fb03ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20713 : (runProg 6 (evenMask 217) (s20713,get4 s20713 0) p20713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h64 h70 h78 h80 h87 h90 h94 h102 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s20713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4838 u8 8) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1433,Z5506,Z1433,Z1433⟩,⟨Z2673,(R (R Z7339 u16 16) u80 80),Z2673,Z2673⟩,Z3756⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4956 u76 76),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u102 Z1769 102),(R (R Z5732 u93 93) u106 106),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2870,Z7448,Z2870,Z2870⟩,(R Z4040 u8 8)⟩,⟨⟨Z1027,(R (R Z5211 u79 79) u93 93),Z1027,Z1027⟩,⟨(R u102 Z2086 102),Z6801,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u45 Z3115 45),(R Z7739 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩,Z4330⟩,⟨⟨Z1202,Z5353,Z1202,Z1202⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R Z7003 u70 70) u94 94),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,Z3463,(R Z4688 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4861 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1487 u13 13),(R Z5549 u87 87),(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2736,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2736,Z2736⟩,Z3818⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4992 u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1853,(R Z5768 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2928 113),Z7493,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4101 u76 76)⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R Z5247 u79 79) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨(R u43 Z2213 43),(R Z6862 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7784 u94 94),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,(R Z4470 u93 93)⟩,⟨⟨Z1245,Z5385,Z1245,Z1245⟩,⟨(R u113 Z2517 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521,(R (R (R Z4745 u8 8) u76 76) u106 106)⟩⟩,⟨⟨⟨Z186,(R (R Z4890 u8 8) u106 106),Z186,Z186⟩,⟨Z1583,Z5663,Z1583,Z1583⟩,⟨(R u102 Z2780 102),(R (R Z7385 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3864⟩,⟨⟨(R Z932 u66 66),(R (R Z5015 u76 76) u106 106),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1888,Z5808,Z1888,Z1888⟩,⟨(R Z2993 u106 106),Z7574,(R Z2993 u106 106),(R Z2993 u106 106)⟩,(R (R Z4210 u79 79) u93 93)⟩,⟨⟨Z1110,(R Z5273 u79 79),Z1110,Z1110⟩,⟨(R u43 Z2245 43),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3302,(R Z4534 u93 93)⟩,⟨⟨(R u90 (R u74 Z1347 74) 90),(R Z5429 u87 87),(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,⟨(R u113 Z2554 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3595,(R (R Z4781 u8 8) u79 79)⟩⟩,⟨⟨⟨Z314,(R (R Z4934 u76 76) u79 79),Z314,Z314⟩,⟨(R (R Z1650 u16 16) u64 64),Z5700,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2841,(R Z7410 u64 64),Z2841,Z2841⟩,(R Z3990 u8 8)⟩,⟨⟨Z992,(R (R Z5044 u76 76) u106 106),Z992,Z992⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R Z6722 u70 70) u94 94),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R Z3074 u64 64),(R Z7622 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4270 u93 93)⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R Z5316 u93 93),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6963 u70 70),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3353,Z4584⟩,⟨⟨Z1400,(R Z5467 u106 106),Z1400,Z1400⟩,⟨Z2626,(R (R Z7320 u16 16) u80 80),Z2626,Z2626⟩,Z3656,(R Z4804 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4844 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1441 90),(R Z5528 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2677,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2677,Z2677⟩,Z3761⟩,⟨⟨(R u43 Z525 43),(R Z4962 u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u107 Z1818 107),(R (R Z5738 u93 93) u106 106),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2875,(R Z7455 u94 94),Z2875,Z2875⟩,(R Z4060 u76 76)⟩,⟨⟨Z1033,(R Z5217 u79 79),Z1033,Z1033⟩,⟨(R u102 Z2091 102),Z6831,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R Z3179 u64 64),(R Z7765 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4352⟩,⟨⟨Z1208,Z5361,Z1208,Z1208⟩,⟨(R u49 Z2505 49),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488,Z4712⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4865 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1523,(R (R Z5572 u87 87) u106 106),Z1523,Z1523⟩,⟨(R u102 Z2763 102),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R Z5775 u106 106),Z1866,Z1866⟩,⟨Z2952,(R Z7530 u64 64),Z2952,Z2952⟩,(R Z4106 u76 76)⟩,⟨⟨Z1098,(R Z5253 u79 79),Z1098,Z1098⟩,⟨(R u43 Z2223 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7793 u64 64) u94 94),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,Z4494⟩,⟨⟨(R Z1249 u87 87),(R Z5404 u106 106),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u49 Z2524 49),(R Z7098 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536,(R (R Z4749 u8 8) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z4895 u8 8),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,⟨(R Z1594 u63 63),Z5668,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R Z2808 u63 63),(R (R Z7389 u16 16) u80 80),(R Z2808 u63 63),(R Z2808 u63 63)⟩,Z3874⟩,⟨⟨Z960,(R Z5019 u76 76),Z960,Z960⟩,⟨(R (R u102 (R (R Z1991 u70 70) u101 101) 102) u110 110),Z5843,(R (R u102 (R (R Z1991 u70 70) u101 101) 102) u110 110),(R (R u102 (R (R Z1991 u70 70) u101 101) 102) u110 110)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7588 u94 94),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩,(R Z4220 u79 79)⟩,⟨⟨Z1114,(R (R Z5279 u79 79) u106 106),Z1114,Z1114⟩,⟨(R u43 Z2249 43),(R Z6936 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3306,(R Z4542 u93 93)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),Z5449,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u49 Z2576 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614,(R Z4787 u8 8)⟩⟩,⟨⟨⟨Z333,(R (R Z4941 u76 76) u93 93),Z333,Z333⟩,⟨Z1669,(R Z5710 u93 93),Z1669,Z1669⟩,⟨Z2847,(R Z7414 u94 94),Z2847,Z2847⟩,(R (R Z4006 u8 8) u93 93)⟩,⟨⟨Z998,(R Z5049 u76 76),Z998,Z998⟩,⟨Z2057,(R (R Z6773 u16 16) u80 80),Z2057,Z2057⟩,⟨(R Z3078 u64 64),(R Z7656 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩,Z4286⟩,⟨⟨Z1155,(R Z5321 u106 106),Z1155,Z1155⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6970 u64 64) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3373,Z4608⟩,⟨⟨Z1410,Z5471,Z1410,Z1410⟩,⟨Z2646,(R (R Z7324 u16 16) u80 80),Z2646,Z2646⟩,Z3694,(R Z4809 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4849 u8 8) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1452 90),(R (R (R Z5536 u87 87) u93 93) u106 106),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u49 Z2687 49),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3765⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R (R Z4968 u76 76) u87 87) u93 93),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1833,(R Z5744 u93 93),Z1833,Z1833⟩,⟨Z2881,(R (R Z7460 u64 64) u94 94),Z2881,Z2881⟩,(R (R Z4080 u76 76) u93 93)⟩,⟨⟨Z1039,(R (R Z5223 u79 79) u87 87),Z1039,Z1039⟩,⟨Z2100,(R Z6847 u64 64),Z2100,Z2100⟩,⟨(R (R Z3205 u110 110) u125 125),(R Z7772 u94 94),(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩,(R (R Z4380 u87 87) u93 93)⟩,⟨⟨Z1219,(R Z5368 u93 93),Z1219,Z1219⟩,⟨(R u113 Z2509 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498,(R (R Z4735 u8 8) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4871 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5584 u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨Z2771,(R (R Z7372 u16 16) u80 80),Z2771,Z2771⟩,Z3831⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5005 u76 76) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1877,Z5783,Z1877,Z1877⟩,⟨(R Z2971 u26 26),(R Z7534 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R Z4116 u76 76)⟩,⟨⟨Z1102,(R (R Z5258 u79 79) u93 93),Z1102,Z1102⟩,⟨(R u107 Z2229 107),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 Z3294 127),(R Z7848 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4502⟩,⟨⟨Z1254,(R Z5419 u87 87),Z1254,Z1254⟩,⟨(R u49 Z2529 49),(R Z7139 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3560,(R (R Z4772 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4901 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1626,Z5676,Z1626,Z1626⟩,⟨(R Z2812 u63 63),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2812 u63 63),(R Z2812 u63 63)⟩,Z3879⟩,⟨⟨Z982,(R Z5025 u76 76),Z982,Z982⟩,⟨Z2006,(R Z5860 u106 106),Z2006,Z2006⟩,⟨(R u107 Z3041 107),(R Z7599 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4240 u79 79)⟩,⟨⟨Z1122,(R Z5283 u79 79),Z1122,Z1122⟩,⟨(R u107 Z2273 107),(R Z6942 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3316,Z4556⟩,⟨⟨Z1371,(R Z5454 u93 93),Z1371,Z1371⟩,⟨(R u49 Z2591 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3618,(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R (R Z4946 u76 76) u106 106),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5714 u93 93),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2859,Z7420,Z2859,Z2859⟩,(R Z4016 u8 8)⟩,⟨⟨Z1005,(R (R Z5194 u79 79) u87 87),Z1005,Z1005⟩,⟨(R u102 Z2077 102),Z6779,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z3095,(R Z7681 u64 64),Z3095,Z3095⟩,Z4300⟩,⟨⟨Z1161,Z5325,Z1161,Z1161⟩,⟨(R Z2456 u64 64),(R (R Z6981 u64 64) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3390,Z4654⟩,⟨⟨Z1419,Z5491,Z1419,Z1419⟩,⟨Z2659,(R (R Z7328 u16 16) u80 80),Z2659,Z2659⟩,Z3712,(R (R (R Z4815 u8 8) u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4855 u8 8) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1467,(R Z5542 u87 87),Z1467,Z1467⟩,⟨(R u113 Z2714 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3811⟩,⟨⟨(R Z590 u16 16),(R (R Z4974 u76 76) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1843,(R Z5750 u93 93),Z1843,Z1843⟩,⟨Z2886,(R Z7485 u64 64),Z2886,Z2886⟩,(R Z4088 u76 76)⟩,⟨⟨Z1044,(R (R (R Z5229 u79 79) u87 87) u106 106),Z1044,Z1044⟩,⟨(R Z2178 u10 10),(R Z6851 u94 94),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7777 u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩,(R Z4404 u87 87)⟩,⟨⟨Z1241,(R Z5376 u106 106),Z1241,Z1241⟩,⟨(R u113 Z2513 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505,(R (R (R Z4740 u8 8) u76 76) u93 93)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4883 u8 8) u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1575,(R Z5658 u93 93),Z1575,Z1575⟩,⟨(R u102 Z2776 102),(R (R Z7377 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3859⟩,⟨⟨Z906,(R (R Z5009 u76 76) u93 93),Z906,Z906⟩,⟨Z1881,Z5800,Z1881,Z1881⟩,⟨Z2983,(R Z7556 u64 64),Z2983,Z2983⟩,(R Z4196 u79 79)⟩,⟨⟨Z1106,(R (R Z5264 u79 79) u93 93),Z1106,Z1106⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R (R Z6926 u16 16) u70 70) u80 80),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u127 Z3298 127),(R Z4518 u93 93)⟩,⟨⟨(R u90 Z1337 90),(R (R Z5425 u87 87) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u113 Z2550 113),(R Z7171 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3581,(R (R Z4777 u8 8) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z4926 u76 76) u79 79) u93 93),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R Z1646 u16 16),(R Z5694 u106 106),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u127 Z2827 127),Z7400,(R u127 Z2827 127),(R u127 Z2827 127)⟩,(R (R Z3976 u8 8) u76 76)⟩,⟨⟨Z986,(R Z5038 u76 76),Z986,Z986⟩,⟨Z2032,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2032,Z2032⟩,⟨Z3052,(R (R Z7604 u64 64) u94 94),Z3052,Z3052⟩,Z4256⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z5307 u79 79),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u45 Z2297 45),(R Z6959 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3328,Z4570⟩,⟨⟨Z1391,(R Z5461 u93 93),Z1391,Z1391⟩,⟨(R u113 Z2605 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633,(R (R Z4799 u8 8) u87 87)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u80 80),(R Z4950 u76 76),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5720 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2865 u64 64),(R Z7433 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4030 u8 8)⟩,⟨⟨Z1021,(R Z5204 u79 79),Z1021,Z1021⟩,⟨Z2082,(R Z6792 u64 64),Z2082,Z2082⟩,⟨Z3101,Z7707,Z3101,Z3101⟩,Z4322⟩,⟨⟨Z1165,(R (R Z5334 u87 87) u106 106),Z1165,Z1165⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6997 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3437,(R Z4674 u106 106)⟩,⟨⟨Z1423,Z5499,Z1423,Z1423⟩,⟨Z2669,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2669,Z2669⟩,Z3719,(R (R Z4821 u8 8) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4839 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1435 u26 26),(R (R Z5521 u87 87) u93 93),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2674,(R (R Z7340 u16 16) u80 80),Z2674,Z2674⟩,Z3758⟩,⟨⟨Z512,(R Z4957 u76 76),Z512,Z512⟩,⟨(R (R Z1781 u66 66) u106 106),(R Z5734 u93 93),(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,⟨Z2871,Z7449,Z2871,Z2871⟩,(R Z4044 u8 8)⟩,⟨⟨Z1028,(R Z5212 u79 79),Z1028,Z1028⟩,⟨(R u102 Z2088 102),(R Z6805 u64 64),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u45 Z3124 45),(R (R Z7740 u64 64) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩,Z4332⟩,⟨⟨Z1203,(R Z5357 u106 106),Z1203,Z1203⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R Z7004 u70 70) u94 94),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,Z3464,Z4696⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4862 u8 8) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1489 u13 13),(R Z5552 u87 87),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2749,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2749,Z2749⟩,Z3820⟩,⟨⟨(R Z749 u16 16),(R (R Z4996 u76 76) u106 106),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1856,Z5769,Z1856,Z1856⟩,⟨(R (R Z2942 u105 105) u125 125),(R Z7503 u94 94),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩,(R Z4102 u76 76)⟩,⟨⟨Z1095,(R Z5248 u79 79),Z1095,Z1095⟩,⟨(R u43 Z2214 43),(R Z6877 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7786 u64 64) u94 94),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,(R Z4472 u93 93)⟩,⟨⟨Z1246,Z5388,Z1246,Z1246⟩,⟨(R u113 Z2518 113),(R Z7073 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524,(R (R Z4746 u8 8) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z4891 u8 8) u106 106),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨Z1584,Z5665,Z1584,Z1584⟩,⟨Z2782,(R (R Z7386 u16 16) u80 80),Z2782,Z2782⟩,Z3866⟩,⟨⟨Z936,(R Z5016 u76 76),Z936,Z936⟩,⟨Z1889,Z5809,Z1889,Z1889⟩,⟨Z2999,(R Z7577 u64 64),Z2999,Z2999⟩,(R (R Z4212 u79 79) u93 93)⟩,⟨⟨Z1111,(R Z5274 u79 79),Z1111,Z1111⟩,⟨(R u43 Z2246 43),(R Z6933 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3303,(R Z4536 u93 93)⟩,⟨⟨(R u90 Z1348 90),(R Z5443 u93 93),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u113 Z2555 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3601,(R (R Z4782 u8 8) u79 79)⟩⟩,⟨⟨⟨Z317,(R Z4937 u76 76),Z317,Z317⟩,⟨(R (R Z1651 u16 16) u64 64),Z5702,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2843,Z7411,Z2843,Z2843⟩,(R Z3992 u8 8)⟩,⟨⟨Z993,(R (R Z5045 u76 76) u106 106),Z993,Z993⟩,⟨Z2049,(R Z6739 u94 94),Z2049,Z2049⟩,⟨(R Z3075 u64 64),(R Z7626 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4272 u93 93)⟩,⟨⟨Z1151,Z5317,Z1151,Z1151⟩,⟨(R u45 Z2330 45),(R Z6965 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357,Z4596⟩,⟨⟨Z1407,Z5468,Z1407,Z1407⟩,⟨Z2628,(R (R Z7321 u16 16) u80 80),Z2628,Z2628⟩,Z3680,(R Z4806 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4845 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1443 90),(R Z5530 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2679,(R (R Z7345 u16 16) u80 80),Z2679,Z2679⟩,Z3762⟩,⟨⟨(R u43 Z531 43),(R Z4963 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u107 Z1819 107),(R (R Z5739 u93 93) u106 106),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2876,(R Z7456 u94 94),Z2876,Z2876⟩,(R (R Z4068 u76 76) u87 87)⟩,⟨⟨Z1035,(R Z5218 u79 79),Z1035,Z1035⟩,⟨Z2093,Z6834,Z2093,Z2093⟩,⟨(R Z3181 u64 64),(R Z7768 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4358⟩,⟨⟨Z1210,(R Z5363 u93 93),Z1210,Z1210⟩,⟨(R u113 Z2506 113),(R Z7012 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491,Z4716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4866 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1528,(R Z5577 u87 87),Z1528,Z1528⟩,⟨(R u102 Z2768 102),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3828⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,(R Z5777 u106 106),Z1867,Z1867⟩,⟨Z2958,(R Z7531 u94 94),Z2958,Z2958⟩,(R Z4108 u76 76)⟩,⟨⟨Z1099,(R Z5254 u79 79),Z1099,Z1099⟩,⟨(R u43 Z2224 43),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 Z3291 127),(R (R Z7795 u64 64) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4496⟩,⟨⟨(R Z1250 u87 87),Z5408,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u49 Z2525 49),(R Z7106 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3540,(R (R Z4768 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4896 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u127 Z1605 127),Z5669,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R Z2809 u63 63),(R (R Z7390 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z3875⟩,⟨⟨Z962,(R Z5022 u76 76),Z962,Z962⟩,⟨(R (R u102 (R (R Z1993 u70 70) u101 101) 102) u110 110),(R Z5853 u106 106),(R (R u102 (R (R Z1993 u70 70) u101 101) 102) u110 110),(R (R u102 (R (R Z1993 u70 70) u101 101) 102) u110 110)⟩,⟨(R u107 Z3033 107),Z7592,(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R Z4228 u79 79)⟩,⟨⟨Z1115,(R Z5280 u79 79),Z1115,Z1115⟩,⟨(R u43 Z2250 43),(R (R Z6937 u70 70) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3308,(R Z4544 u93 93)⟩,⟨⟨Z1360,Z5450,Z1360,Z1360⟩,⟨(R u49 Z2578 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615,(R (R Z4788 u8 8) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R Z4942 u76 76),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5711 u93 93) u106 106),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2852,Z7415,Z2852,Z2852⟩,(R (R Z4008 u8 8) u93 93)⟩,⟨⟨Z999,(R Z5051 u76 76),Z999,Z999⟩,⟨Z2066,(R (R Z6774 u16 16) u80 80),Z2066,Z2066⟩,⟨Z3089,(R (R Z7659 u64 64) u94 94),Z3089,Z3089⟩,Z4288⟩,⟨⟨Z1158,Z5322,Z1158,Z1158⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6973 u70 70) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3375,Z4612⟩,⟨⟨Z1411,Z5476,Z1411,Z1411⟩,⟨Z2647,(R (R Z7325 u16 16) u80 80),Z2647,Z2647⟩,Z3707,(R Z4810 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4850 u8 8) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1454 90),(R (R Z5537 u87 87) u93 93),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u49 Z2688 49),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3794⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z4969 u76 76) u87 87),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1837,(R Z5745 u93 93),Z1837,Z1837⟩,⟨Z2882,Z7463,Z2882,Z2882⟩,(R Z4082 u76 76)⟩,⟨⟨Z1040,(R (R (R Z5224 u79 79) u87 87) u93 93),Z1040,Z1040⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6848 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u125 125),(R Z7774 u94 94),(R (R (R Z3207 u94 94) u110 110) u125 125),(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,(R Z4384 u87 87)⟩,⟨⟨Z1238,(R Z5369 u93 93),Z1238,Z1238⟩,⟨(R u113 Z2510 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500,(R (R Z4736 u8 8) u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4872 u8 8),Z139,Z139⟩,⟨Z1572,(R Z5653 u93 93),Z1572,Z1572⟩,⟨(R u102 Z2772 102),(R (R Z7373 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5006 u76 76) u93 93) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1878,Z5784,Z1878,Z1878⟩,⟨Z2973,(R Z7536 u94 94),Z2973,Z2973⟩,(R Z4190 u79 79)⟩,⟨⟨Z1103,(R (R Z5259 u79 79) u93 93),Z1103,Z1103⟩,⟨(R u107 Z2230 107),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u127 Z3295 127),Z4508⟩,⟨⟨(R Z1278 u26 26),(R (R Z5420 u87 87) u93 93),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u49 Z2531 49),(R Z7140 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3572,(R (R (R Z4773 u8 8) u79 79) u93 93)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4922 u76 76) u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1627,Z5677,Z1627,Z1627⟩,⟨(R u127 Z2815 127),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3881⟩,⟨⟨(R Z983 u87 87),(R Z5026 u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2018,Z5863,Z2018,Z2018⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7600 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩,(R Z4244 u79 79)⟩,⟨⟨Z1125,(R (R Z5299 u79 79) u106 106),Z1125,Z1125⟩,⟨(R u107 Z2274 107),(R Z6943 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3318,Z4564⟩,⟨⟨Z1383,(R Z5455 u93 93),Z1383,Z1383⟩,⟨(R u113 Z2602 113),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3619,(R Z4795 u8 8)⟩⟩,⟨⟨⟨Z385,(R Z4947 u76 76),Z385,Z385⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5715 u93 93),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2861 u64 64),(R Z7422 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4024 u8 8)⟩,⟨⟨Z1009,(R Z5196 u79 79),Z1009,Z1009⟩,⟨(R u102 Z2078 102),Z6783,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z3096,(R Z7696 u64 64),Z3096,Z3096⟩,Z4304⟩,⟨⟨Z1162,(R Z5328 u87 87),Z1162,Z1162⟩,⟨(R Z2457 u16 16),(R (R Z6983 u70 70) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3432,Z4656⟩,⟨⟨Z1420,(R Z5494 u106 106),Z1420,Z1420⟩,⟨Z2663,(R (R Z7329 u16 16) u80 80),Z2663,Z2663⟩,Z3713,(R (R Z4816 u8 8) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4856 u8 8) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1468,(R (R Z5545 u87 87) u106 106),Z1468,Z1468⟩,⟨(R u113 Z2720 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3813⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z4975 u76 76) u87 87),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1847,Z5754,Z1847,Z1847⟩,⟨Z2887,(R Z7487 u64 64),Z2887,Z2887⟩,(R Z4096 u76 76)⟩,⟨⟨Z1065,(R (R Z5230 u79 79) u87 87),Z1065,Z1065⟩,⟨(R Z2179 u10 10),(R Z6853 u94 94),(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨(R u127 Z3244 127),(R Z7779 u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩,(R Z4408 u87 87)⟩,⟨⟨Z1242,Z5377,Z1242,Z1242⟩,⟨(R u113 Z2514 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506,(R (R Z4741 u8 8) u76 76)⟩⟩,⟨⟨⟨Z173,(R Z4884 u8 8),Z173,Z173⟩,⟨Z1577,(R Z5659 u93 93),Z1577,Z1577⟩,⟨(R u102 Z2777 102),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3860⟩,⟨⟨(R Z908 u26 26),(R (R Z5010 u76 76) u93 93),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1884,(R Z5802 u106 106),Z1884,Z1884⟩,⟨(R u90 Z2985 90),(R Z7560 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨Z1107,(R (R Z5265 u79 79) u93 93),Z1107,Z1107⟩,⟨Z2242,(R (R (R Z6927 u16 16) u70 70) u80 80),Z2242,Z2242⟩,(R u127 Z3299 127),(R Z4520 u93 93)⟩,⟨⟨(R u90 (R u74 Z1341 74) 90),(R Z5426 u87 87),(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,⟨(R u113 Z2551 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3585,(R (R (R Z4778 u8 8) u79 79) u106 106)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4927 u76 76) u79 79),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1647 u64 64),(R Z5696 u106 106),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u127 Z2830 127),Z7401,(R u127 Z2830 127),(R u127 Z2830 127)⟩,(R (R Z3982 u8 8) u79 79)⟩,⟨⟨(R Z988 u87 87),(R Z5040 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z6565 u64 64),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z3061,Z7605,Z3061,Z3061⟩,(R Z4258 u87 87)⟩,⟨⟨(R Z1143 u94 94),(R Z5308 u79 79),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 Z2298 45),(R Z6960 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3337,Z4572⟩,⟨⟨Z1392,(R Z5462 u93 93),Z1392,Z1392⟩,⟨(R u113 Z2614 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639,(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4952 u76 76) u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5721 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2866 u64 64),(R Z7435 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4032 u8 8)⟩,⟨⟨Z1022,(R Z5205 u79 79),Z1022,Z1022⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨Z3102,(R Z7711 u64 64),Z3102,Z3102⟩,Z4324⟩,⟨⟨Z1167,(R Z5335 u87 87),Z1167,Z1167⟩,⟨Z2478,(R (R Z7000 u64 64) u70 70),Z2478,Z2478⟩,Z3439,(R Z4676 u106 106)⟩,⟨⟨Z1430,Z5500,Z1430,Z1430⟩,⟨Z2670,(R (R Z7335 u16 16) u80 80),Z2670,Z2670⟩,Z3722,(R (R Z4822 u8 8) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4840 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1437 u26 26),(R Z5522 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2675,(R (R Z7341 u16 16) u80 80),Z2675,Z2675⟩,Z3759⟩,⟨⟨(R u43 Z519 43),(R (R Z4960 u76 76) u106 106),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u43 Z1789 43),(R Z5735 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2872,(R Z7452 u64 64),Z2872,Z2872⟩,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨Z1031,(R Z5213 u79 79),Z1031,Z1031⟩,⟨(R u102 Z2089 102),Z6808,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z3158,Z7748,Z3158,Z3158⟩,Z4336⟩,⟨⟨Z1205,Z5358,Z1205,Z1205⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7005 u70 70) u94 94),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3465,Z4700⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4863 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1490 u13 13),(R (R Z5553 u87 87) u106 106),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2757 u38 38),(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4997 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,Z5772,Z1858,Z1858⟩,⟨Z2946,Z7517,Z2946,Z2946⟩,(R Z4103 u76 76)⟩,⟨⟨Z1096,(R Z5249 u79 79),Z1096,Z1096⟩,⟨(R u43 Z2218 43),(R Z6886 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7788 u94 94),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,Z4480⟩,⟨⟨Z1247,Z5399,Z1247,Z1247⟩,⟨(R u113 Z2521 113),Z7085,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3525,(R (R Z4747 u8 8) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z4892 u8 8) u106 106),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1586,(R Z5666 u106 106),Z1586,Z1586⟩,⟨Z2787,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2787,Z2787⟩,Z3868⟩,⟨⟨Z941,(R Z5017 u76 76),Z941,Z941⟩,⟨(R u102 Z1981 102),Z5814,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u43 Z3009 43),(R Z7579 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4214 u79 79)⟩,⟨⟨Z1112,(R Z5275 u79 79),Z1112,Z1112⟩,⟨(R u43 Z2247 43),(R Z6934 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3304,(R Z4538 u93 93)⟩,⟨⟨(R u90 (R u74 Z1349 74) 90),Z5444,(R u90 (R u74 Z1349 74) 90),(R u90 (R u74 Z1349 74) 90)⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3610,(R Z4784 u8 8)⟩⟩,⟨⟨⟨Z320,(R (R Z4938 u76 76) u87 87),Z320,Z320⟩,⟨Z1656,Z5703,Z1656,Z1656⟩,⟨Z2844,Z7412,Z2844,Z2844⟩,(R (R Z3996 u8 8) u87 87)⟩,⟨⟨Z996,(R Z5047 u76 76),Z996,Z996⟩,⟨Z2054,(R (R Z6766 u16 16) u80 80),Z2054,Z2054⟩,⟨Z3076,(R Z7651 u64 64),Z3076,Z3076⟩,Z4274⟩,⟨⟨Z1152,Z5318,Z1152,Z1152⟩,⟨(R u45 Z2332 45),(R Z6967 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3359,(R Z4600 u106 106)⟩,⟨⟨Z1408,Z5469,Z1408,Z1408⟩,⟨Z2634,(R (R Z7322 u16 16) u80 80),Z2634,Z2634⟩,Z3684,(R (R Z4807 u8 8) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z4846 u8 8),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨Z1448,(R (R Z5532 u87 87) u93 93),Z1448,Z1448⟩,⟨Z2680,(R (R Z7347 u16 16) u80 80),Z2680,Z2680⟩,Z3763⟩,⟨⟨(R u107 Z558 107),(R Z4964 u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1828 107),(R (R Z5741 u93 93) u106 106),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2877,(R Z7457 u94 94),Z2877,Z2877⟩,(R Z4076 u76 76)⟩,⟨⟨Z1036,(R Z5219 u79 79),Z1036,Z1036⟩,⟨Z2094,Z6842,Z2094,Z2094⟩,⟨(R Z3182 u64 64),(R Z7769 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4360⟩,⟨⟨Z1212,(R Z5364 u93 93),Z1212,Z1212⟩,⟨(R u113 Z2507 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495,Z4724⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4869 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1534,(R Z5579 u87 87),Z1534,Z1534⟩,⟨Z2769,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2769,Z2769⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5002 u76 76) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,Z5779,Z1869,Z1869⟩,⟨Z2960,(R Z7532 u94 94),Z2960,Z2960⟩,(R Z4112 u76 76)⟩,⟨⟨Z1100,(R Z5255 u79 79),Z1100,Z1100⟩,⟨(R u43 Z2225 43),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 Z3292 127),(R Z7816 u64 64),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4498⟩,⟨⟨(R Z1251 u87 87),Z5412,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u49 Z2526 49),(R Z7117 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3553,(R (R Z4769 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4898 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z5670,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨Z2810,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2810,Z2810⟩,Z3876⟩,⟨⟨Z970,(R (R Z5023 u76 76) u106 106),Z970,Z970⟩,⟨(R (R u102 (R (R Z1994 u70 70) u101 101) 102) u110 110),(R Z5854 u106 106),(R (R u102 (R (R Z1994 u70 70) u101 101) 102) u110 110),(R (R u102 (R (R Z1994 u70 70) u101 101) 102) u110 110)⟩,⟨(R u107 Z3035 107),(R Z7596 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4232 u79 79) u106 106)⟩,⟨⟨Z1117,(R Z5281 u79 79),Z1117,Z1117⟩,⟨(R u43 Z2251 43),(R Z6938 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3309,(R Z4546 u93 93)⟩,⟨⟨Z1362,Z5451,Z1362,Z1362⟩,⟨(R u49 Z2579 49),(R (R Z7307 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3616,(R Z4790 u8 8)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u87 87),(R Z4943 u76 76),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨(R Z1673 u94 94),(R Z5712 u93 93),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2853,Z7417,Z2853,Z2853⟩,(R Z4010 u8 8)⟩,⟨⟨Z1003,(R Z5052 u76 76),Z1003,Z1003⟩,⟨(R (R Z2072 u8 8) u38 38),(R (R Z6775 u16 16) u80 80),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨Z3090,Z7662,Z3090,Z3090⟩,Z4294⟩,⟨⟨Z1159,Z5323,Z1159,Z1159⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6974 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3378,Z4616⟩,⟨⟨Z1413,Z5477,Z1413,Z1413⟩,⟨Z2648,(R (R Z7326 u16 16) u80 80),Z2648,Z2648⟩,Z3708,(R Z4811 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z4853 u8 8) u93 93) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1457,(R (R Z5539 u87 87) u93 93),Z1457,Z1457⟩,⟨(R u49 Z2694 49),(R (R Z7354 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3799⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z4970 u76 76) u87 87),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1840,(R Z5747 u93 93),Z1840,Z1840⟩,⟨Z2884,Z7464,Z2884,Z2884⟩,(R Z4084 u76 76)⟩,⟨⟨Z1041,(R (R Z5225 u79 79) u87 87),Z1041,Z1041⟩,⟨Z2176,(R Z6849 u94 94),Z2176,Z2176⟩,⟨(R (R (R Z3208 u94 94) u110 110) u125 125),(R (R Z7775 u64 64) u94 94),(R (R (R Z3208 u94 94) u110 110) u125 125),(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,(R Z4396 u87 87)⟩,⟨⟨Z1239,(R Z5371 u93 93),Z1239,Z1239⟩,⟨(R u113 Z2511 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501,(R (R (R Z4737 u8 8) u76 76) u87 87)⟩⟩,⟨⟨⟨Z141,(R Z4873 u8 8),Z141,Z141⟩,⟨Z1573,(R Z5654 u93 93),Z1573,Z1573⟩,⟨(R u102 Z2774 102),(R (R Z7374 u16 16) u80 80),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3854⟩,⟨⟨Z883,(R (R Z5007 u76 76) u93 93),Z883,Z883⟩,⟨Z1879,Z5797,Z1879,Z1879⟩,⟨(R u90 Z2976 90),(R (R Z7538 u64 64) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩,(R Z4192 u79 79)⟩,⟨⟨Z1104,(R (R (R Z5262 u79 79) u93 93) u106 106),Z1104,Z1104⟩,⟨(R u107 Z2238 107),(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u127 Z3296 127),(R Z4514 u93 93)⟩,⟨⟨(R u90 Z1284 90),(R Z5421 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u49 Z2532 49),(R Z7142 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575,(R (R Z4774 u8 8) u79 79)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4923 u76 76) u79 79) u87 87),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1630,Z5678,Z1630,Z1630⟩,⟨(R u127 Z2818 127),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3962⟩,⟨⟨(R Z984 u87 87),(R Z5027 u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2020,Z5864,Z2020,Z2020⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7601 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩,(R Z4248 u79 79)⟩,⟨⟨Z1128,(R (R Z5301 u79 79) u106 106),Z1128,Z1128⟩,⟨(R u107 Z2276 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3322,(R Z4566 u106 106)⟩,⟨⟨Z1385,(R (R Z5458 u93 93) u106 106),Z1385,Z1385⟩,⟨(R u113 Z2603 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620,(R Z4796 u8 8)⟩⟩,⟨⟨⟨Z389,(R Z4948 u76 76),Z389,Z389⟩,⟨Z1678,(R Z5718 u93 93),Z1678,Z1678⟩,⟨(R Z2862 u64 64),(R Z7425 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R (R Z4026 u8 8) u106 106)⟩,⟨⟨Z1016,(R (R Z5197 u79 79) u93 93),Z1016,Z1016⟩,⟨(R u102 Z2079 102),(R Z6784 u94 94),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z3099,(R (R Z7704 u64 64) u94 94),Z3099,Z3099⟩,Z4306⟩,⟨⟨Z1163,(R (R Z5329 u87 87) u93 93),Z1163,Z1163⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6992 u70 70) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3433,Z4664⟩,⟨⟨Z1421,(R Z5496 u106 106),Z1421,Z1421⟩,⟨Z2664,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2664,Z2664⟩,Z3715,(R (R Z4817 u8 8) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4857 u8 8) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1471,(R Z5546 u87 87),Z1471,Z1471⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7359 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,Z3816⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4977 u76 76) u87 87),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1849,(R Z5755 u106 106),Z1849,Z1849⟩,⟨Z2892,Z7489,Z2892,Z2892⟩,(R (R Z4098 u76 76) u106 106)⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R Z5231 u79 79) u87 87),(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,⟨(R u43 Z2211 43),(R (R Z6855 u64 64) u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u127 Z3246 127),(R (R Z7781 u64 64) u94 94),(R u127 Z3246 127),(R u127 Z3246 127)⟩,(R Z4412 u87 87)⟩,⟨⟨Z1243,Z5378,Z1243,Z1243⟩,⟨(R u113 Z2515 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517,(R (R Z4742 u8 8) u76 76)⟩⟩,⟨⟨⟨Z174,(R Z4886 u8 8),Z174,Z174⟩,⟨Z1578,(R Z5660 u93 93),Z1578,Z1578⟩,⟨Z2778,(R (R Z7383 u16 16) u80 80),Z2778,Z2778⟩,Z3861⟩,⟨⟨(R u90 Z920 90),(R Z5012 u76 76),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1886,(R Z5803 u106 106),Z1886,Z1886⟩,⟨(R u90 Z2987 90),(R Z7569 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩,(R Z4206 u79 79)⟩,⟨⟨Z1108,(R (R Z5266 u79 79) u93 93),Z1108,Z1108⟩,⟨(R u43 Z2243 43),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u127 Z3300 127),(R Z4528 u93 93)⟩,⟨⟨(R u90 Z1342 90),(R Z5427 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u113 Z2552 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3589,(R (R Z4779 u8 8) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(R (R Z4928 u76 76) u79 79),(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5698,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2836 u87 87),(R Z7402 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R Z3984 u8 8) u79 79)⟩,⟨⟨Z989,(R (R Z5042 u76 76) u106 106),Z989,Z989⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R (R Z6715 u16 16) u70 70) u80 80),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z3067,Z7607,Z3067,Z3067⟩,Z4266⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R Z5313 u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u45 Z2299 45),(R Z6961 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339,Z4580⟩,⟨⟨Z1393,Z5464,Z1393,Z1393⟩,⟨(R u113 Z2616 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641,(R (R Z4802 u8 8) u93 93)⟩⟩,⟨⟨⟨(R Z402 u70 70),(R Z4954 u76 76),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1731,(R Z5722 u93 93),Z1731,Z1731⟩,⟨Z2867,Z7436,Z2867,Z2867⟩,(R Z4036 u8 8)⟩,⟨⟨Z1024,(R (R Z5208 u79 79) u87 87),Z1024,Z1024⟩,⟨Z2084,Z6796,Z2084,Z2084⟩,⟨Z3103,(R Z7736 u94 94),Z3103,Z3103⟩,(R Z4326 u93 93)⟩,⟨⟨Z1172,(R Z5338 u87 87),Z1172,Z1172⟩,⟨(R (R Z2482 u110 110) u111 111),(R (R Z7001 u70 70) u94 94),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,Z3460,(R Z4680 u106 106)⟩,⟨⟨Z1431,Z5501,Z1431,Z1431⟩,⟨Z2671,(R (R Z7337 u16 16) u80 80),Z2671,Z2671⟩,Z3724,(R (R Z4823 u8 8) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4843 u8 8) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1440 90),(R Z5527 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2676,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2676,Z2676⟩,Z3760⟩,⟨⟨(R u43 Z522 43),(R Z4961 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1815 107),(R Z5736 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2873,(R Z7453 u94 94),Z2873,Z2873⟩,(R Z4058 u76 76)⟩,⟨⟨Z1032,(R (R Z5216 u79 79) u106 106),Z1032,Z1032⟩,⟨(R u102 Z2090 102),Z6810,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z3176,(R Z7762 u64 64),Z3176,Z3176⟩,Z4350⟩,⟨⟨Z1206,Z5360,Z1206,Z1206⟩,⟨(R u49 Z2495 49),(R (R Z7006 u70 70) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3467,Z4704⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4864 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1521,(R Z5556 u87 87),Z1521,Z1521⟩,⟨Z2762,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2762,Z2762⟩,Z3825⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4998 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,(R Z5774 u106 106),Z1862,Z1862⟩,⟨Z2947,Z7526,Z2947,Z2947⟩,(R Z4104 u76 76)⟩,⟨⟨Z1097,(R (R Z5252 u79 79) u106 106),Z1097,Z1097⟩,⟨(R u43 Z2222 43),(R Z6888 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7790 u64 64) u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩,Z4488⟩,⟨⟨(R Z1248 u87 87),(R Z5403 u106 106),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u49 Z2523 49),(R Z7086 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3528,(R (R Z4748 u8 8) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4894 u8 8),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,⟨Z1589,Z5667,Z1589,Z1589⟩,⟨Z2797,(R (R Z7388 u16 16) u80 80),Z2797,Z2797⟩,Z3873⟩,⟨⟨Z959,(R Z5018 u76 76),Z959,Z959⟩,⟨(R (R u102 (R Z1990 u101 101) 102) u110 110),(R Z5838 u106 106),(R (R u102 (R Z1990 u101 101) 102) u110 110),(R (R u102 (R Z1990 u101 101) 102) u110 110)⟩,⟨(R u107 Z3028 107),(R Z7587 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R Z4216 u79 79)⟩,⟨⟨Z1113,(R Z5278 u79 79),Z1113,Z1113⟩,⟨(R u43 Z2248 43),(R Z6935 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3305,(R Z4540 u93 93)⟩,⟨⟨(R u90 (R u74 Z1353 74) 90),(R Z5448 u106 106),(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,⟨(R u113 Z2558 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613,(R (R Z4785 u8 8) u87 87)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4940 u76 76),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1660,(R Z5708 u93 93),Z1660,Z1660⟩,⟨Z2846,Z7413,Z2846,Z2846⟩,(R Z4004 u8 8)⟩,⟨⟨Z997,(R Z5048 u76 76),Z997,Z997⟩,⟨Z2055,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2055,Z2055⟩,⟨(R Z3077 u64 64),(R Z7652 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩,Z4280⟩,⟨⟨Z1154,Z5320,Z1154,Z1154⟩,⟨(R u45 Z2335 45),(R Z6968 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3372,Z4604⟩,⟨⟨Z1409,Z5470,Z1409,Z1409⟩,⟨Z2645,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2645,Z2645⟩,Z3686,(R Z4808 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4847 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1450 90),(R (R Z5533 u87 87) u93 93),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u49 Z2682 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3764⟩,⟨⟨(R (R (R Z559 u73 73) u76 76) u79 79),(R (R Z4967 u76 76) u87 87),(R (R (R Z559 u73 73) u76 76) u79 79),(R (R (R Z559 u73 73) u76 76) u79 79)⟩,⟨(R u107 Z1830 107),(R Z5743 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2879,(R Z7458 u94 94),Z2879,Z2879⟩,(R (R Z4078 u76 76) u93 93)⟩,⟨⟨Z1037,(R Z5220 u79 79),Z1037,Z1037⟩,⟨Z2095,Z6843,Z2095,Z2095⟩,⟨Z3195,(R Z7771 u94 94),Z3195,Z3195⟩,(R (R Z4378 u87 87) u93 93)⟩,⟨⟨Z1216,(R (R Z5367 u93 93) u106 106),Z1216,Z1216⟩,⟨(R u113 Z2508 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496,(R (R (R Z4734 u8 8) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4870 u8 8) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5582 u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u102 Z2770 102),(R (R Z7371 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5003 u76 76) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,Z5781,Z1870,Z1870⟩,⟨Z2963,(R Z7533 u94 94),Z2963,Z2963⟩,(R Z4114 u76 76)⟩,⟨⟨Z1101,(R Z5256 u79 79),Z1101,Z1101⟩,⟨(R u107 Z2228 107),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 Z3293 127),(R Z7826 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4500⟩,⟨⟨(R Z1252 u87 87),Z5413,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u49 Z2528 49),(R Z7138 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3557,(R (R (R Z4770 u8 8) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4899 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1625,Z5675,Z1625,Z1625⟩,⟨(R Z2811 u63 63),(R (R Z7393 u16 16) u80 80),(R Z2811 u63 63),(R Z2811 u63 63)⟩,Z3878⟩,⟨⟨Z971,(R Z5024 u76 76),Z971,Z971⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),(R Z5858 u106 106),(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7597 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩,(R Z4236 u79 79)⟩,⟨⟨Z1119,(R Z5282 u79 79),Z1119,Z1119⟩,⟨(R u43 Z2252 43),(R Z6940 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3310,(R Z4548 u93 93)⟩,⟨⟨Z1365,Z5452,Z1365,Z1365⟩,⟨(R u49 Z2588 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3617,(R (R Z4793 u8 8) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z4945 u76 76),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5713 u93 93),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2856,Z7419,Z2856,Z2856⟩,(R Z4012 u8 8)⟩,⟨⟨Z1004,(R Z5193 u79 79),Z1004,Z1004⟩,⟨(R u102 Z2076 102),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z3093,(R Z7677 u64 64),Z3093,Z3093⟩,Z4296⟩,⟨⟨Z1160,Z5324,Z1160,Z1160⟩,⟨Z2435,(R Z6978 u70 70),Z2435,Z2435⟩,Z3388,(R Z4652 u106 106)⟩,⟨⟨Z1418,Z5478,Z1418,Z1418⟩,⟨Z2651,(R (R Z7327 u16 16) u80 80),Z2651,Z2651⟩,Z3710,(R (R Z4814 u8 8) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4854 u8 8) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1464 u76 76),(R (R Z5540 u87 87) u93 93),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2708 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩,⟨⟨(R Z589 u10 10),(R (R (R Z4973 u76 76) u87 87) u106 106),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1841,(R Z5748 u93 93),Z1841,Z1841⟩,⟨Z2885,(R Z7467 u64 64),Z2885,Z2885⟩,(R Z4086 u76 76)⟩,⟨⟨Z1042,(R (R Z5226 u79 79) u87 87),Z1042,Z1042⟩,⟨(R Z2177 u10 10),(R Z6850 u94 94),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R (R (R Z3209 u94 94) u110 110) u125 125),(R Z7776 u94 94),(R (R (R Z3209 u94 94) u110 110) u125 125),(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,(R (R Z4400 u87 87) u106 106)⟩,⟨⟨Z1240,Z5373,Z1240,Z1240⟩,⟨(R u113 Z2512 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3503,(R (R Z4739 u8 8) u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4874 u8 8),Z161,Z161⟩,⟨Z1574,(R (R Z5657 u93 93) u106 106),Z1574,Z1574⟩,⟨Z2775,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2775,Z2775⟩,Z3858⟩,⟨⟨(R Z905 u26 26),(R (R Z5008 u76 76) u93 93),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1880,Z5799,Z1880,Z1880⟩,⟨(R u90 Z2979 90),(R Z7545 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩,(R Z4194 u79 79)⟩,⟨⟨Z1105,(R (R Z5263 u79 79) u93 93),Z1105,Z1105⟩,⟨(R u107 Z2240 107),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u127 Z3297 127),(R Z4516 u93 93)⟩,⟨⟨(R (R Z1306 u73 73) u93 93),(R Z5422 u87 87),(R (R Z1306 u73 73) u93 93),(R (R Z1306 u73 73) u93 93)⟩,⟨(R u113 Z2549 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578,(R (R Z4775 u8 8) u79 79)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4925 u76 76) u79 79),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1636,(R Z5693 u106 106),Z1636,Z1636⟩,⟨(R u127 Z2821 127),Z7399,(R u127 Z2821 127),(R u127 Z2821 127)⟩,(R (R Z3974 u8 8) u76 76)⟩,⟨⟨(R Z985 u87 87),(R (R Z5036 u76 76) u106 106),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2021,Z5869,Z2021,Z2021⟩,⟨(R u107 Z3045 107),(R Z7602 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩,Z4254⟩,⟨⟨Z1134,(R Z5303 u79 79),Z1134,Z1134⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6950 u70 70) u94 94),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3325,(R Z4568 u106 106)⟩,⟨⟨Z1387,(R Z5459 u93 93),Z1387,Z1387⟩,⟨(R u113 Z2604 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3632,(R Z4797 u8 8)⟩⟩,⟨⟨⟨Z398,(R Z4949 u76 76),Z398,Z398⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5719 u93 93) u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2864 u64 64),Z7430,(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R Z4028 u8 8) u106 106)⟩,⟨⟨Z1019,(R Z5199 u79 79),Z1019,Z1019⟩,⟨Z2080,Z6788,Z2080,Z2080⟩,⟨Z3100,Z7705,Z3100,Z3100⟩,(R Z4314 u87 87)⟩,⟨⟨Z1164,(R Z5330 u87 87),Z1164,Z1164⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6996 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3434,Z4668⟩,⟨⟨Z1422,(R Z5497 u106 106),Z1422,Z1422⟩,⟨Z2665,(R (R Z7333 u16 16) u80 80),Z2665,Z2665⟩,Z3716,(R (R (R Z4820 u8 8) u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4859 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1477,(R Z5547 u87 87),Z1477,Z1477⟩,⟨Z2734,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2734,Z2734⟩,Z3817⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4991 u76 76) u93 93),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1850,Z5756,Z1850,Z1850⟩,⟨(R u49 Z2902 49),(R Z7492 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4100 u76 76) u106 106)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R (R Z5233 u79 79) u87 87),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨(R u43 Z2212 43),Z6858,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 Z3255 127),(R Z7782 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4414 u87 87)⟩,⟨⟨Z1244,Z5379,Z1244,Z1244⟩,⟨(R u113 Z2516 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519,(R (R Z4744 u8 8) u76 76)⟩⟩,⟨⟨⟨Z177,(R (R Z4889 u8 8) u106 106),Z177,Z177⟩,⟨Z1580,(R Z5661 u93 93),Z1580,Z1580⟩,⟨(R u102 Z2779 102),(R (R Z7384 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3863⟩,⟨⟨(R u90 Z924 90),(R Z5014 u76 76),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1887,(R Z5805 u106 106),Z1887,Z1887⟩,⟨(R u90 Z2990 90),Z7570,(R u90 Z2990 90),(R u90 Z2990 90)⟩,(R Z4208 u79 79)⟩,⟨⟨Z1109,(R Z5268 u79 79),Z1109,Z1109⟩,⟨(R u43 Z2244 43),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3301,(R (R Z4532 u93 93) u106 106)⟩,⟨⟨(R u90 (R u74 Z1343 74) 90),(R Z5428 u87 87),(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,⟨(R u113 Z2553 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591,(R (R Z4780 u8 8) u79 79)⟩⟩,⟨⟨⟨Z300,(R (R Z4933 u76 76) u79 79),Z300,Z300⟩,⟨(R (R Z1649 u16 16) u64 64),Z5699,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2840,Z7406,Z2840,Z2840⟩,(R Z3988 u8 8)⟩,⟨⟨Z991,(R (R Z5043 u76 76) u106 106),Z991,Z991⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z6721 u70 70),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R Z3073 u64 64),(R Z7611 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4268⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z5315,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u45 Z2300 45),(R (R Z6962 u70 70) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3351,Z4582⟩,⟨⟨Z1397,Z5466,Z1397,Z1397⟩,⟨(R u113 Z2617 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3654,(R Z4803 u8 8)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4955 u76 76) u93 93),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1754 u38 38),(R Z5723 u93 93),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2868,(R Z7444 u94 94),Z2868,Z2868⟩,(R Z4038 u8 8)⟩,⟨⟨Z1026,(R Z5210 u79 79),Z1026,Z1026⟩,⟨Z2085,(R Z6797 u94 94),Z2085,Z2085⟩,⟨Z3104,(R Z7738 u94 94),Z3104,Z3104⟩,(R Z4328 u93 93)⟩,⟨⟨Z1201,(R Z5352 u93 93),Z1201,Z1201⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z7002 u70 70) u94 94),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,Z3462,(R Z4684 u106 106)⟩,⟨⟨Z1432,Z5503,Z1432,Z1432⟩,⟨Z2672,(R (R Z7338 u16 16) u80 80),Z2672,Z2672⟩,Z3733,(R (R Z4824 u8 8) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20713 ok20713)
