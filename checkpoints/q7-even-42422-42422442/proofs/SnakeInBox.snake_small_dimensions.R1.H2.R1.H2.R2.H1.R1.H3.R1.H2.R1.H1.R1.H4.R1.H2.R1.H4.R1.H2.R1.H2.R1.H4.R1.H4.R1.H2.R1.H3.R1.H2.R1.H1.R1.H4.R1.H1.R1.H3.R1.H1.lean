import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s35831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16376496348) (lf 1044931881311469616) (lf 57349)) (node (lf 10551960965571011592206) (lf 12215148598) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222026781) (lf 7600923336363444011038) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711885001) (lf 116011630624828) (lf 16711885001) (lf 16711885001))) (node (node (lf 40134926016521) (lf 3359007) (lf 1062939679261163556) (lf 40134926016521)) (node (lf 26940786663461) (lf 9371630615761105649680) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 9371765739143089799212) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 7674638242969750470664) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204103) (lf 3359055) (lf 8707908131370195288106) (lf 17043571204103)) (node (lf 59927477755949) (lf 864774695634042904) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114947140) (lf 9150539923744552026166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425576) (lf 8781388846397831544844) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 8781713136357328388164) (lf 7748434236364146507923)) (node (lf 11879653521) (lf 13422362652) (lf 11879653521) (lf 11879653521)) (node (lf 123709085556937) (lf 116007872462860) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 6494001589552452780046) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335435) (lf 8523620417) (lf 1044942876427747396) (lf 1335435)) (node (lf 106113677910161) (lf 16644333688) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216705591) (lf 100066832859176) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 6124949611188743929864) (lf 2056403) (lf 2056403))) (node (node (lf 110512261243017) (lf 3309863) (lf 792724797640802342) (lf 110512261243017)) (node (lf 31339370061833) (lf 7379454313390888255504) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 102266795671606) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 1098953083654209544) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 3318163) (lf 8560172052492199690288) (lf 9346855575561)) (node (lf 130304007577741) (lf 7822176175558769311768) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 7600959383852160712768) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 6567833600744187363340) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 918841536568459288) (lf 1237015) (lf 1237015)) (node (lf 1089973376620322978) (lf 954873077803057180) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 116009483894820) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 87970862792724) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 6494019616045590200356) (lf 9463472261)) (node (lf 417827) (lf 900827140743299136) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 7527136365566029725736) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 7674512142180183867400) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403045515) (lf 3227955) (lf 1098969576328626214) (lf 10403045515)) (node (lf 8560081976655523119240) (lf 113259361976336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 136352327729216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 7674485122781442850828) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015053) (lf 3285391) (lf 8707718984583891894322) (lf 97316511015053)) (node (lf 16040468623) (lf 136349643374616) (lf 16040468623) (lf 16040468623)) (node (lf 131405532717199) (lf 9150539933640156676168) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538450182222) (lf 1044912086343680012) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 31337759285257) (lf 116561319460892) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 92369580261406) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 1004399484933111844) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 1044916484390223892) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 8560081973902582349860) (lf 2617434119)) (node (lf 1026915284316102818) (lf 1144026468625399884) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362592305) (lf 9371900844932887904296) (lf 4362592305) (lf 4362592305)) (node (lf 8302034753247350751392) (lf 8560027915313891016712) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 8707664936990316838954) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 7527172381168909221904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 136353669906516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 882793497290637324) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559497) (lf 3539327) (lf 936856480001851452) (lf 114910844559497)) (node (lf 1071961176328683662) (lf 9150593950447406153752) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395977) (lf 950373879711924232) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449747505) (lf 8707745985290935238668) (lf 7449747505) (lf 7449747505))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 3959660571) (lf 3959660571)) (node (lf 34638576115755) (lf 6863008537417445982238) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 122606955495466) (lf 6510288981) (lf 6510288981)) (node (lf 2089211) (lf 91270203015206) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548871) (lf 8523735103) (lf 10737909816) (lf 548871)) (node (lf 86441664369572064459407374) (lf 12886237248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423172670715281452) (lf 7822320294045380313118) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761883) (lf 129756532932668) (lf 761883) (lf 761883))) (node (node (lf 79791760605864921497911300) (lf 3490079) (lf 8560145024297365651492) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 864770297587531792) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 9150485875051465343020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 801715504489578504) (lf 1990887) (lf 1990887))) (node (node (lf 9961593097067773902854) (lf 3375445) (lf 96761050234928) (lf 9961593097067773902854)) (node (lf 59926403915789) (lf 1008889885857382424) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 7600923351756606799930) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 8560036924712169029644) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 1008913528579162128) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 15033171996) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322191048) (lf 1062972117002059788) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 6567833601843698991118) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 794689) (lf 1062963872007028816) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 878304194132918326) (lf 123705863905425) (lf 123705863905425)) (node (lf 11732696719620923899934) (lf 112161460944936) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 2056347) (lf 630578718649188360) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 801731997163995174) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 8264898028930557345808) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 139650191573046) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 8707745983091911983112) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898505) (lf 3514795) (lf 8707800048277673082928) (lf 44531361898505)) (node (lf 1062946280693907596) (lf 6862963498122637312024) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 8265060184905422045248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 7231916387398939181068) (lf 7315497005) (lf 7315497005))) (node (node (lf 3691241495) (lf 1116999920173121560) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 927853678659469340) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 14161281080) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 1071944682177413140) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 7010528450110397169700) (lf 10000375941)) (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 9150449844055423057960) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 87970057519112) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3277113) (lf 8707908129171172032550) (lf 13624500363)) (node (lf 1400875) (lf 139647641436176) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 123158724870216) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 6272559594774731063308) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059465) (lf 3178869) (lf 127550328635448) (lf 114908697059465)) (node (lf 12819193999) (lf 9150422813661565763608) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297806) (lf 9371954907919625748556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 855760899175579660) (lf 16040911055) (lf 16040911055))) (node (node (lf 84122774184073) (lf 10940039198) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136281) (lf 8264898036627138740254) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 122606552842276) (lf 1777815) (lf 1777815)) (node (lf 8121032761) (lf 8560226080294565445652) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208302727) (lf 3178773) (lf 7010564478907416199204) (lf 11208302727)) (node (lf 1368103) (lf 1117009268907638868) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 105564659515436) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 7010510420318724866056) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3293509) (lf 936842186350624810) (lf 95117487743109)) (node (lf 26941055131661) (lf 9150485859658302554128) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 139654620758136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 1098966279404814348) (lf 8121032777) (lf 8121032777))) (node (node (lf 7674638247921714299016) (lf 107212047613968) (lf 1044949469739221052) (lf 7674638247921714299016)) (node (lf 35737416605713) (lf 927828389891653660) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 950340894631034892) (lf 53331750395921) (lf 53331750395921)) (node (lf 893009) (lf 8707908114877520871436) (lf 893009) (lf 893009))) (node (node (lf 10671579275) (lf 1144006675268616232) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276699) (lf 7822239229252087496734) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 1004417077522071594) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 93469226237994) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204357) (lf 1148555359906676926) (lf 129753110380600) (lf 1204357)) (node (lf 8191075032088930599054) (lf 13691805772) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 9371873817837565493278) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 134154579509308) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187370119) (lf 3227941) (lf 8707745998485074772004) (lf 110511187370119)) (node (lf 57728185999399) (lf 1116971880478375952) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 9150512896649229615148) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 1044909887320424456) (lf 1925315) (lf 1925315))) (node (node (lf 113809185431687) (lf 3490133) (lf 882802288551755824) (lf 113809185431687)) (node (lf 97318390292645) (lf 7084261376612771282968) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 9150503897146556252218) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 765688906493804556) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981046451145187332) (lf 107212584484888) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 32439284424723) (lf 1008906378532012060) (lf 32439284424723) (lf 32439284424723)) (node (lf 1008921229187940496) (lf 116008006680590) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1675405039932047444) (lf 78069352562702) (lf 1675405039932047444) (lf 1675405039932047444)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 6272640672762163413028) (lf 2483101701)) (node (lf 1008894837821472912) (lf 1116999922186387510) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200686117051) (lf 136350717116456) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 8707493781512778776584) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3506477) (lf 1044926379994841126) (lf 1006739467)) (node (lf 128104984289447) (lf 6715389541134645952528) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 123157785346106) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 9002947931467330224136) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398541) (lf 3228003) (lf 8781713125362212110384) (lf 44533509398541)) (node (lf 12819243179) (lf 100065759117336) (lf 12819243179) (lf 12819243179)) (node (lf 61028331806735) (lf 9371900858127027437632) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676941) (lf 8781442889593360089100) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282175639) (lf 94568939094044) (lf 12282175639) (lf 12282175639)) (node (lf 34638307680295) (lf 954876376337989660) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 122609506451536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130791) (lf 747678906030800916) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 8707628904894762926116) (lf 13221666949)) (node (lf 10773348923201055662114) (lf 954873085252239432) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325151) (lf 9150485872852442087464) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 1071944681372106760) (lf 1827023) (lf 1827023))) (node (node (lf 15944059559941) (lf 3277117) (lf 7231916403891613597738) (lf 15944059559941)) (node (lf 10994736873683535806474) (lf 9150422809263519252496) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668971721) (lf 123158993305676) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 7674512144379207122956) (lf 6912794663) (lf 6912794663))) (node (node (lf 88520417976457) (lf 3252619) (lf 936853181466918968) (lf 88520417976457)) (node (lf 16040583335) (lf 7822284261949826400280) (lf 16040583335) (lf 16040583335)) (node (lf 44535523156041) (lf 9371954912317672259668) (lf 44535523156041) (lf 44535523156041)) (node (lf 909421) (lf 1062926485121630220) (lf 909421) (lf 909421))) (node (node (lf 119307817394313) (lf 900827138461597726) (lf 119307817394313) (lf 119307817394313)) (node (lf 11511308769138242404392) (lf 6715389548831227346974) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827015) (lf 950352991003951142) (lf 1827015) (lf 1827015)) (node (lf 1121531563521933528) (lf 792723705108496420) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 90163980468260) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 684626310076760080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953567392) (lf 136350985551916) (lf 12953567392) (lf 12953567392)) (node (lf 942183) (lf 6494019600652427411464) (lf 942183) (lf 942183))) (node (node (lf 774698310208405636) (lf 3424585) (lf 1098971775351881770) (lf 774698310208405636)) (node (lf 59926403964965) (lf 9150503874056812068880) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 9150422830154240180278) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 6567779557548658819084) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 878296495001272336) (lf 1071984262045827132) (lf 1543675923)) (node (lf 4362477609) (lf 900812289282998300) (lf 4362477609) (lf 4362477609)) (node (lf 5436416017) (lf 950350790235832332) (lf 5436416017) (lf 5436416017)) (node (lf 860209) (lf 9003074034455920082956) (lf 860209) (lf 860209))) (node (node (lf 837756402512576650) (lf 13087637548) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001260109995) (lf 7379535385880762466334) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 1098994318964588586) (lf 8120901657) (lf 8120901657)) (node (lf 16846250171) (lf 1044928582776586282) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204359) (lf 8523817057) (lf 127554087092284) (lf 1204359)) (node (lf 8191210140077751713934) (lf 15033172003) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 9150593953745941037086) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 5239505895649074839560) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370117) (lf 3162407) (lf 8781695104366632828964) (lf 110511187370117)) (node (lf 57727649128485) (lf 92368640737296) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 9371900847131911159852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 936823494652952584) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892706443) (lf 3473751) (lf 1071953475719888944) (lf 13892706443)) (node (lf 130303739125925) (lf 8264852997332330070040) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 9371900854828492554298) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 8560054939110678544396) (lf 16846282987) (lf 16846282987))) (node (node (lf 116558434312338) (lf 878301993096364056) (lf 116558434312338) (lf 116558434312338)) (node (lf 102816619585683) (lf 927847081589604380) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 950356288330924052) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 1044913185855340558) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7010510435711887654948) (lf 4630618117)) (node (lf 1008911880453030032) (lf 918841538850160698) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953575583) (lf 9371765736944066543656) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 639585917903945736) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3260721) (lf 936839987327369254) (lf 9597722763)) (node (lf 128104447385737) (lf 102264245534736) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 112163071557696) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 6051171644292049518604) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457605750792) (lf 3342697) (lf 1044932977064640562) (lf 10035389090457605750792)) (node (lf 11879637135) (lf 112160387203096) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 7600977402648716738632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 8560090967907697573900) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 107215269134364) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161174) (lf 1144030862041055260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680007) (lf 134154579869812) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 7674638249566820237332) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1006706695) (lf 3293455) (lf 792723698397610020) (lf 1006706695)) (node (lf 95119098552453) (lf 954875284275494988) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356260913) (lf 8265069178910537269288) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 738665109706276872) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217805837) (lf 3277119) (lf 8781442906086034505770) (lf 42334217805837)) (node (lf 11611234443) (lf 7600923328666862616592) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 123159127523406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 765699906978791436) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817677) (lf 3219847) (lf 936853181466918972) (lf 114909770817677)) (node (lf 1071961176731369638) (lf 9371846792941266337816) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5436465225) (lf 950352988990685192) (lf 5436465225) (lf 5436465225)) (node (lf 7449944145) (lf 8560145011103226118156) (lf 7449944145) (lf 7449944145))) (node (node (lf 972865490711134344) (lf 1008913529518686238) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1531963) (lf 116558836432926) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 1004399485335765034) (lf 1630359) (lf 1630359)) (node (lf 136905708339416) (lf 1044925284241702948) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1122313) (lf 3391773) (lf 855774093315112996) (lf 1122313)) (node (lf 15503532199) (lf 7526956208386795044880) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 7527091331768779194412) (lf 565315) (lf 565315)) (node (lf 942115) (lf 8560054936911655288840) (lf 942115) (lf 942115))) (node (node (lf 918828891447050372) (lf 3375437) (lf 8560172049193664806954) (lf 918828891447050372)) (node (lf 33538393350181) (lf 9371954874934276915216) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 9371864823832450269238) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 7231862344203410636812) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403094675) (lf 13087408144) (lf 1099009158747635772) (lf 10403094675)) (node (lf 11879686313) (lf 11543085084) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 1004399483322499084) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 6272631653468280750094) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126004372998013082) (lf 9150422816960100646942) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 1044951123838697520) (lf 14564368537) (lf 14564368537)) (node (lf 16779215084) (lf 96767761154096) (lf 16779215084) (lf 16779215084)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 1062946279820984368) (lf 155653)) (node (lf 10551960982613777399830) (lf 13087719478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33539064438813) (lf 7822284265248361283614) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564270233) (lf 116012436029500) (lf 14564270233) (lf 14564270233))) (node (node (lf 40134926082057) (lf 3408159) (lf 1071946878650122276) (lf 40134926082057)) (node (lf 31338833174565) (lf 756683904920027152) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 7084387488397454164012) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 8560081958509419560968) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3440975) (lf 8781713122063677227050) (lf 43432789811215)) (node (lf 59926672416781) (lf 900803493189877784) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 9371900852629469298742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 6494001588452941152268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 900827137522073616) (lf 8707908152260916215888) (lf 1220629)) (node (lf 12953460881) (lf 13690830876) (lf 12953460881) (lf 12953460881)) (node (lf 114912724066449) (lf 122604942229516) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 747675607495917582) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597579) (lf 991329) (lf 1062957274937262148) (lf 1597579)) (node (lf 123705863954577) (lf 16644595832) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705567) (lf 102265856147496) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 6272523563778688778248) (lf 1728667) (lf 1728667))) (node (node (lf 6198790635083801870468) (lf 3326247) (lf 792724797909237798) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 7527028265980833103888) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 105565330604086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 7674701293364533772296) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175854093) (lf 3375457) (lf 8707746005082144538672) (lf 26939175854093)) (node (lf 130303739076749) (lf 9150341748868272947224) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 8265042170506912530496) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 792710503989641228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080579607) (lf 954852741401444376) (lf 2080579607) (lf 2080579607)) (node (lf 1089971177395601554) (lf 1008916274136809500) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 116009618112550) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 87970862825492) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 6567806592340562624548) (lf 10000343173)) (node (lf 1351843) (lf 918841539252813888) (lf 1351843) (lf 1351843)) (node (lf 140200551866551) (lf 7600923341861002149928) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810645) (lf 8781316786604770230280) (lf 1810645) (lf 1810645))) (node (node (lf 11476787339) (lf 3277107) (lf 7674701309857208188966) (lf 11476787339)) (node (lf 1044928033423917192) (lf 116557896908816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485861384) (lf 139650862661696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 8559928838321111941132) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059469) (lf 3342703) (lf 8560226096787239862322) (lf 114908697059469)) (node (lf 12819194023) (lf 139648178307096) (lf 12819194023) (lf 12819194023)) (node (lf 131405532684431) (lf 9371900862525073948744) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718443) (lf 1062926485121597452) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573011789929414664) (lf 123158389325852) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023607) (lf 6715371534432717832222) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827033) (lf 90165524004900) (lf 1827033) (lf 1827033)) (node (lf 8121131113) (lf 1062930883168141332) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4765048839) (lf 3522833) (lf 8707655926492527198244) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 954876381639639118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222010417) (lf 9150593959243499175976) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976714764448) (lf 8707601867903835865096) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 95117487743115) (lf 3195205) (lf 93462515351594) (lf 95117487743115)) (node (lf 1417261) (lf 7600959357463881646096) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 139652204838996) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1044923083876270092) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844690577) (lf 3178881) (lf 1044942872669356092) (lf 114910844690577)) (node (lf 1450033) (lf 10603446300) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 936823495659749384) (lf 5436448841) (lf 5436448841)) (node (lf 893033) (lf 8560226075896518934540) (lf 893033) (lf 893033))) (node (node (lf 3959676955) (lf 1008898686447255592) (lf 3959676955) (lf 3959676955)) (node (lf 67624193450035) (lf 7379517371482252951582) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385289) (lf 950363986388828202) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 1044926383753330726) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457101795695841518534718) (lf 104464342564920) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 13087801408) (lf 88521357615247) (lf 88521357615247)) (node (lf 1423172670715281436) (lf 9150485867354883948574) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 680011) (lf 129757338239036) (lf 680011) (lf 680011))) (node (node (lf 79791760605869319544422404) (lf 3522847) (lf 8707718976887310499876) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 900799095143366672) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 9371846803936382615596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 7674647250169005228040) (lf 1892547) (lf 1892547))) (node (node (lf 9731956875) (lf 3391829) (lf 882802288551723056) (lf 9731956875)) (node (lf 59927477723149) (lf 1143997876691763224) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082829) (lf 9150449853951027707962) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 6494019602851450667020) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509573) (lf 1116982327450206224) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751733905) (lf 16643981340) (lf 106114751733905) (lf 106114751733905)) (node (lf 941365585509941392) (lf 1098994316951322636) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528306159701) (lf 792711603769704462) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1089541) (lf 1729451534196670528) (lf 1062977066146562152) (lf 1089541)) (node (lf 123708011454617) (lf 878307492667850806) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405495) (lf 113260972589096) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 7231754255613330292744) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454317793767399558) (lf 3260715) (lf 7674647266661679644710) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 9150341744470226436112) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 105565599039546) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398543) (lf 3539297) (lf 8707908134668730171440) (lf 44533509398543)) (node (lf 1062944631225090188) (lf 7822194189957278826520) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 8265069192104676802624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 7674638245168773726220) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893331) (lf 1144021517937393688) (lf 10268893331) (lf 10268893331)) (node (lf 34638441930803) (lf 1008918473160097820) (lf 34638441930803) (lf 34638441930803)) (node (lf 134705007206597) (lf 14161281084) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523800631) (lf 6272631656766815633428) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 7231889378995314442276) (lf 11074117765)) (node (lf 1351717) (lf 1116999922857476160) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 9371810772940340330536) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 936836692550746120) (lf 1040479) (lf 1040479))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 6567833617236861780010) (lf 7453250302387237781643)) (node (lf 58827831861259) (lf 7084369458605781860368) (lf 58827831861259) (lf 58827831861259)) (node (lf 128107132035269) (lf 136352864600136) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 6493920523659648335884) (lf 7047274535) (lf 7047274535))) (node (node (lf 97317584773263) (lf 3195253) (lf 129749620326456) (lf 97317584773263)) (node (lf 16040583339) (lf 7379562404179991855128) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125265038) (lf 9150539936938691559502) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 882782497342455820) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954929289) (lf 13087522846) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524816023577) (lf 9150341752166807830558) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 950363985986175012) (lf 1728711) (lf 1728711)) (node (lf 113643491687329514818043960) (lf 8781587009179482718228) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 7674647265562168016932) (lf 13355786375)) (node (lf 10846928731713944436742) (lf 1144030866671910996) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 11806208975238779568176) (lf 112161729380396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 7674593206973476683784) (lf 876645) (lf 876645))) (node (node (lf 112709673787525) (lf 3342661) (lf 1044928579018129450) (lf 112709673787525)) (node (lf 59926672416811) (lf 9371846788543219826704) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 7084387493895012302902) (lf 13893214411) (lf 13893214411)) (node (lf 8121032745) (lf 6125057699778824273932) (lf 8121032745) (lf 8121032745))) (node (node (lf 7674638256168252850316) (lf 878288798419763216) (lf 1062963868517138492) (lf 7674638256168252850316)) (node (lf 4362477613) (lf 954849988058529820) (lf 4362477613) (lf 4362477613)) (node (lf 5436448785) (lf 116009215295500) (lf 5436448785) (lf 5436448785)) (node (lf 892977) (lf 8781695091172493295628) (lf 892977) (lf 892977))) (node (node (lf 12550660251) (lf 1144021519011135528) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 8264961087021922041886) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 1044951123436044330) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 93469226270762) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335429) (lf 1148553160883421374) (lf 104464342564924) (lf 1335429)) (node (lf 8191210140627843104918) (lf 13825761358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244535) (lf 8265096195010743402526) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 1062965523690389572) (lf 1810643) (lf 1810643))) (node (node (lf 110512261111943) (lf 3260709) (lf 8560226089090658467876) (lf 110512261111943)) (node (lf 57727112241161) (lf 1143993478645252112) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 9371873825534146887724) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1062924286098341896) (lf 1925283) (lf 1925283))) (node (node (lf 10671497359) (lf 3539285) (lf 936845484885508144) (lf 10671497359)) (node (lf 97318390292621) (lf 7379409281792660979736) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 9371864826031473524794) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 7010528436916257636364) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235077) (lf 878288798956634136) (lf 117108257235077) (lf 117108257235077)) (node (lf 63225878437907) (lf 1116992771199516700) (lf 63225878437907) (lf 63225878437907)) (node (lf 696403) (lf 116009215361044) (lf 696403) (lf 696403)) (node (lf 16712114419) (lf 855761998687207438) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 6494001601647080685604) (lf 4630585349)) (node (lf 1008911880453079192) (lf 1144021519950659638) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575607) (lf 139649252048936) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 720654014831771656) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885787659) (lf 3178801) (lf 1062940778772758566) (lf 2885787659)) (node (lf 128104447402121) (lf 9150359758868735950864) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 136351925076026) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 8707908112678497615880) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398537) (lf 3342691) (lf 9003074054247129382960) (lf 44533509398537)) (node (lf 11879669903) (lf 102264782405656) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 9150593972437638709312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 9002803818478277361676) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 1335324) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 1144027563506122780) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 127557510103144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 6494019607249497178132) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 8781415881189735350308) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 1117002671837872200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588751548574) (lf 9371846801737359360040) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2089183) (lf 6125057697579801018376) (lf 2089183) (lf 2089183))) (node (node (lf 24740957921293) (lf 3162431) (lf 7674638261661448142890) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 9371783738148436525072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035209) (lf 136353133035596) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 8707529812508821061644) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 3424633) (lf 936856480001851448) (lf 97316510998665)) (node (lf 16040386703) (lf 7822320290746845429784) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412365) (lf 9372062998708729348180) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976913) (lf 1071933684510588940) (lf 7449976913) (lf 7449976913))) (node (node (lf 720660063086346376) (lf 918841536971112478) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511308765289750265880) (lf 8264916051025648255006) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023647) (lf 116009617293350) (lf 2023647) (lf 2023647)) (node (lf 136905708437736) (lf 90170691354660) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 1044925280483213348) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 6198790635077291409424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624206496) (lf 139649520484396) (lf 106115624206496) (lf 106115624206496)) (node (lf 843843) (lf 765686707470549000) (lf 843843) (lf 843843))) (node (node (lf 918813498284261508) (lf 3457353) (lf 8560145027595900534826) (lf 918813498284261508)) (node (lf 33538124898317) (lf 9371864802941729341456) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 9371783759039157452854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915945) (lf 738667308461096972) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422724115) (lf 9663963152) (lf 1099005860212703292) (lf 3422724115)) (node (lf 3288670225) (lf 1008898681950502940) (lf 3288670225) (lf 3288670225)) (node (lf 6510223377) (lf 950352989259120652) (lf 6510223377) (lf 6510223377)) (node (lf 7047094321) (lf 8781316789903305113614) (lf 7047094321) (lf 7047094321))) (node (node (lf 33537050976269) (lf 837764099630121004) (lf 33537050976269) (lf 33537050976269)) (node (lf 855786745484361882) (lf 7527109338470707314718) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 116010288382000) (lf 15101272277) (lf 15101272277)) (node (lf 16846332141) (lf 1062942981286101034) (lf 16846332141) (lf 16846332141))))) (node (node (node (node (lf 1335431) (lf 8523817025) (lf 129753110380604) (lf 1335431)) (node (lf 88521357598865) (lf 15033720928) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823350956087) (lf 94569274638376) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 5460866824533992112136) (lf 1827019) (lf 1827019))) (node (node (lf 92919001391241) (lf 3211559) (lf 9003056033251550101540) (lf 92919001391241)) (node (lf 31338833158153) (lf 6715371526736136437776) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 9150593961442522431532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1044909887320457224) (lf 1876069) (lf 1876069))) (node (node (lf 13892837519) (lf 3359067) (lf 1098975073886765104) (lf 13892837519)) (node (lf 130303739125901) (lf 9371657641756916432920) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 9150593969139103825978) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 8707628891700623392780) (lf 16040943819) (lf 16040943819))) (node (node (lf 954846693886673028) (lf 878304192119652376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133603213631667) (lf 1008911876090232860) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 950357387842568212) (lf 1990867) (lf 1990867)) (node (lf 16712114389) (lf 1062927584633257998) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 7674593222366639472676) (lf 2483200005)) (node (lf 303139) (lf 954870335869190202) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 8264979106917989695528) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 7674485120582419595272) (lf 15101305045) (lf 15101305045))) (node (node (lf 10403029131) (lf 3309873) (lf 1044926379994873894) (lf 10403029131)) (node (lf 128104984289417) (lf 105562780467216) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 113262583201856) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 6272532573176966791180) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605734408) (lf 3178861) (lf 1062947375842558002) (lf 10035389090457605734408)) (node (lf 16040468647) (lf 113259898847256) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967751) (lf 8265060189303468556360) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735147) (lf 8707664920497642422284) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282159239) (lf 109964249595932) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 1117015860944044060) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974919) (lf 950352990869733412) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 8707655917696434176020) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 7010555471708161441828) (lf 2617319431)) (node (lf 125905692598437) (lf 1008918477656555596) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592317) (lf 9150512894450206359592) (lf 4362592317) (lf 4362592317)) (node (lf 123709890896033) (lf 7010501413119470108680) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 80999653353768227677749252) (lf 3350935) (lf 9002803834970951778346) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 8265006115321614434320) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 136353267253326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 792721504743063564) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559501) (lf 3416479) (lf 1044939574134423612) (lf 114910844559501)) (node (lf 1071953479747289230) (lf 7822347312344609701912) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523123217) (lf 116007604027400) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449944113) (lf 8707718963693170966540) (lf 7449944113) (lf 7449944113))) (node (node (lf 972865490711117960) (lf 1116999920575774750) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638710399027) (lf 123155906297886) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 950357389318963242) (lf 2023575) (lf 2023575)) (node (lf 136905574121688) (lf 1062939682751217700) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 13745036271623) (lf 3440925) (lf 882795691481989156) (lf 13745036271623)) (node (lf 15503646887) (lf 7600743184681767469072) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 7600878308063751618604) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8707628889501600137224) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891648401540) (lf 3391821) (lf 8707746001783609655338) (lf 918828891648401540)) (node (lf 26941055082509) (lf 9372062961325334003728) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 7822347328837284118582) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 7674584201973245181964) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013707411) (lf 878301992559493136) (lf 8707908142365311565886) (lf 12013707411)) (node (lf 12953460909) (lf 12214255644) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 950357387305697292) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 6493992582353198022670) (lf 7852679219) (lf 7852679219))) (node (node (lf 10478164998020038606860) (lf 1008913530458210348) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1126002723126591642) (lf 9371783745845017919518) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 1044957720908464176) (lf 15101272265) (lf 15101272265)) (node (lf 16779215068) (lf 855780696961564720) (lf 16779215068) (lf 16779215068)))))) (node (node (node (node (node (lf 90119) (lf 8523833455) (lf 1071953479075741744) (lf 90119)) (node (lf 10551960982613777399822) (lf 12483584058) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738221912093) (lf 9150449838557864919070) (lf 35738221912093) (lf 35738221912093)) (node (lf 16711884953) (lf 122609505796156) (lf 16711884953) (lf 16711884953))) (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 1098968476816998436) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 9663905808) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 9150422824656682041388) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 8707655911099364409352) (lf 1876131) (lf 1876131))) (node (node (lf 9961376916589078724614) (lf 3457359) (lf 801737494722134064) (lf 9961376916589078724614)) (node (lf 33538124849165) (lf 918817891967795224) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 9150593966940080570422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129196200) (lf 747674507715854348) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 46730922074131) (lf 918841536031588368) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766697) (lf 13825064988) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556881) (lf 950367282910494732) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846315699) (lf 765690006005432334) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1335443) (lf 991297) (lf 1071964474192019524) (lf 1335443)) (node (lf 123708011454623) (lf 17046986878) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216672799) (lf 105564391079976) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 6493884492663606050824) (lf 2056395) (lf 2056395))) (node (node (lf 7379382255801213173892) (lf 3162411) (lf 8560081975002093977638) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 7600815242275805528080) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 123157516910646) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 8560145008904202862600) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898509) (lf 3408225) (lf 8781532981377116962864) (lf 44531361898509)) (node (lf 792728653582860428) (lf 9371702677753190219800) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 9150485886046581620800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 792710504258076684) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 954870333587488792) (lf 3691192343) (lf 3691192343)) (node (lf 1089973376418857106) (lf 1117002666804314140) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 116009886548010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147507) (lf 1044923084413141012) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 765702100364902436) (lf 11074084997)) (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 7822284270745919422504) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 765699906710355976) (lf 1810637) (lf 1810637))) (node (node (lf 13624270987) (lf 3178809) (lf 8560145025396877279270) (lf 13624270987)) (node (lf 1044931881915957384) (lf 123154966773776) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035271) (lf 113263120072776) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 720657313635139596) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520417992841) (lf 3482023) (lf 107756703416376) (lf 88520417992841)) (node (lf 11476983951) (lf 8264961083723387158552) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 8265069198701746569292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 1071933684510556172) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330573028832560988180) (lf 136352529055772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 7379454321087469649950) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 116009483075620) (lf 1777863) (lf 1777863)) (node (lf 8121131065) (lf 1071938082557100052) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 9597689991) (lf 3391763) (lf 8781442902787499622436) (lf 9597689991)) (node (lf 1026913085091496068) (lf 1008922875703066708) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362575929) (lf 9371954888128416448552) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714698912) (lf 6494001586253917896712) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112709673787531) (lf 3227973) (lf 855777391849996330) (lf 112709673787531)) (node (lf 26941055131685) (lf 7822320286348798918672) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 136354475212896) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 1062937482385784844) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6493974569610265067656) (lf 3277185) (lf 1062957271447273532) (lf 6493974569610265067656)) (node (lf 26941055115281) (lf 900806791724777500) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388905489) (lf 1004417075240370184) (lf 44535388905489) (lf 44535388905489)) (node (lf 7315726417) (lf 8707800028486463782924) (lf 7315726417) (lf 7315726417))) (node (node (lf 3959644179) (lf 1008913530189774888) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 7527091324072197799966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 950367284923760682) (lf 8120901717) (lf 8120901717)) (node (lf 2056427) (lf 1062940782262845478) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1106053) (lf 1148555360443678942) (lf 107762877497400) (lf 1106053)) (node (lf 105014166282395) (lf 13423108168) (lf 105014166282395) (lf 105014166282395)) (node (lf 1423171021246398492) (lf 9371846796239801221150) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 679963) (lf 130856044576828) (lf 679963) (lf 679963))) (node (node (lf 84122371432583) (lf 3178789) (lf 7674728330355460833316) (lf 84122371432583)) (node (lf 57727649128487) (lf 927820693310242832) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 9150503889449974857772) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 74770817679368) (lf 1892515) (lf 1892515))) (node (node (lf 113809185431691) (lf 3424597) (lf 1044931877552980016) (lf 113809185431691)) (node (lf 90671650296583557193433100) (lf 6198817661073102192664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886871749) (lf 9371810782835944980538) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 6567806579146423091212) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182728842672787832836) (lf 1116999919636250640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864788446778294416) (lf 17046683676) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1008921229322190992) (lf 116009215311886) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1675405039932162148) (lf 7010555459613533536270) (lf 1675405039932162148) (lf 1675405039932162148)))) (node (node (node (lf 872488965) (lf 3162371) (lf 1071984265401319528) (lf 872488965)) (node (lf 123708011454609) (lf 1008906383028650038) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 116559507521576) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 7674476113383164837896) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399556) (lf 3309867) (lf 8560090982201348735014) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 9371702673355143708688) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 112162668904506) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 8707800026287440527368) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175837705) (lf 3162467) (lf 8781695110963702595632) (lf 26939175837705)) (node (lf 1062946280693858444) (lf 8264916047727113371672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 9371873836529263165504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 8560081960708442816524) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671562903) (lf 107212987154460) (lf 10671562903) (lf 10671562903)) (node (lf 31339772796967) (lf 1117004865827602460) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 116011631378500) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 6493992585651732906004) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 7674611236765148987428) (lf 13221601413)) (node (lf 55528357437477) (lf 1144019869408149568) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325175) (lf 7822320299542938452008) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 1044923083607834632) (lf 778271) (lf 778271))) (node (node (lf 1155085) (lf 3178813) (lf 792726996664057898) (lf 1155085)) (node (lf 10994520700901422022666) (lf 7527091316375616405520) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455598217) (lf 139651399532616) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 666609714691473420) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817679) (lf 3228021) (lf 130849266171960) (lf 114909770817679)) (node (lf 16040419471) (lf 7527136356769936703512) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 9371900865823608832078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 936825693676208140) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520954912905) (lf 878304192522305566) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279021593) (lf 9371702681051725103134) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 1062972118612672548) (lf 2023635) (lf 2023635)) (node (lf 136905775554793) (lf 8707908119275567382548) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 8560090981101837107236) (lf 10134610055)) (node (lf 10847144912192706764834) (lf 1144037463741677664) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691323553) (lf 116559775957036) (lf 106115691323553) (lf 106115691323553)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181))) (node (node (lf 112711552868493) (lf 3227975) (lf 1062942977796046890) (lf 112711552868493)) (node (lf 33538124898341) (lf 7600977371862391160848) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 7527109351664846848054) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 6272631652368769122316) (lf 7047028777) (lf 7047028777))) (node (node (lf 7674638256168252833928) (lf 878294295977984016) (lf 1071971067906097212) (lf 7674638256168252833928)) (node (lf 3288702993) (lf 11274616860) (lf 3288702993) (lf 3288702993)) (node (lf 6510223433) (lf 950349690724188172) (lf 6510223433) (lf 6510223433)) (node (lf 7315529777) (lf 9003056020057410568204) (lf 7315529777) (lf 7315529777))) (node (node (lf 12550627475) (lf 11544059948) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610987) (lf 9150404802561591132190) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 1062965521945559082) (lf 8120901705) (lf 8120901705)) (node (lf 17114816699) (lf 882798996190953514) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1597573) (lf 9408965512754617893054) (lf 107762877497404) (lf 1597573)) (node (lf 8191210140627843104910) (lf 13826023502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356244511) (lf 9150539910550412492830) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 1062972121565462608) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432581) (lf 3309861) (lf 8707800041680603316260) (lf 84122371432581)) (node (lf 31339370061861) (lf 6198817656675055681552) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 8265096202707324796972) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 855758700152324104) (lf 1990851) (lf 1990851))) (node (node (lf 113810124972175) (lf 3359063) (lf 1044931877553012784) (lf 113810124972175)) (node (lf 130304007577771) (lf 7526983234382605828120) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 9371873833230728282170) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 7231889365801174908940) (lf 15906726091) (lf 15906726091))) (node (node (lf 83572884127876) (lf 10939990040) (lf 83572884127876) (lf 83572884127876)) (node (lf 11289920815357227327522) (lf 1116994970222805020) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 679955) (lf 950349691261059092) (lf 679955) (lf 679955)) (node (lf 136905641320661) (lf 882783596854083598) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 747687701855387684) (lf 1409392645)) (node (lf 1008911880453079184) (lf 878307492936286266) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691372703) (lf 7600878305864728363048) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 6272532570977943535624) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033271307) (lf 3211569) (lf 855775192826740774) (lf 5033271307)) (node (lf 97318121808009) (lf 9371720687753653223440) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 139650460008506) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 8781713103371979554824) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389073414974177288) (lf 3211625) (lf 855781789896474674) (lf 10035389073414974177288)) (node (lf 16040468651) (lf 105563317338136) (lf 16040468651) (lf 16040468651)) (node (lf 100948774286038799349235726) (lf 9371954901322555981888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906480301) (lf 801717703244398604) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282159251) (lf 1597468) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 1008922871206674460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002017000365523092) (lf 129756533358700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 765693304540315668) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 6567833613938326896676) (lf 7231862348606289805445)) (node (lf 10773348921001831055364) (lf 1144024269602144328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 8265060171711282511912) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 6272631650169745866760) (lf 1826975) (lf 1826975))) (node (node (lf 42333143965709) (lf 3211583) (lf 8560081977201117233194) (lf 42333143965709)) (node (lf 10994736881380117200906) (lf 7379562399781945344016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906121) (lf 139651667968076) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 738678309214519308) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 3449251) (lf 1062977062656868408) (lf 114908697043081)) (node (lf 16040583311) (lf 8265042148516679974936) (lf 16040583311) (lf 16040583311)) (node (lf 5436465229) (lf 9372063005305799114848) (lf 5436465229) (lf 5436465229)) (node (lf 7449976881) (lf 1098955282677465100) (lf 7449976881) (lf 7449976881))) (node (node (lf 972865490711134356) (lf 954870333990141982) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94300641436780481776779288) (lf 100066161770526) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1826967) (lf 122606687060006) (lf 1826967) (lf 1826967)) (node (lf 136905708437720) (lf 90170691387428) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13356032135) (lf 3473689) (lf 1062939679261130788) (lf 13356032135)) (node (lf 12282306727) (lf 83572547584016) (lf 12282306727) (lf 12282306727)) (node (lf 106115624206496) (lf 6863008545114027376684) (lf 106115624206496) (lf 106115624206496)) (node (lf 942187) (lf 7231889363602151653384) (lf 942187) (lf 942187))) (node (node (lf 7527046280383705464964) (lf 3244363) (lf 8707718980185845383210) (lf 7527046280383705464964)) (node (lf 59927477723179) (lf 8265069165716397735952) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 738667308729532428) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82814444134824463330082835) (lf 10939924496) (lf 1071986461069115452) (lf 82814444134824463330082835)) (node (lf 4362477585) (lf 1116985074618007580) (lf 4362477585) (lf 4362477585)) (node (lf 114912858317001) (lf 1004396184787566604) (lf 114912858317001) (lf 114912858317001)) (node (lf 663601) (lf 792721504877281294) (lf 663601) (lf 663601))) (node (node (lf 10478020865789331144716) (lf 900814494413422636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126004372998078634) (lf 7822257243650597011486) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368585) (lf 122607358148656) (lf 14564368585) (lf 14564368585)) (node (lf 16443613405) (lf 801737501433020464) (lf 16443613405) (lf 16443613405))))) (node (node (node (node (lf 1597575) (lf 1040481) (lf 130852622024764) (lf 1597575)) (node (lf 106113677910169) (lf 15033172035) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823350956063) (lf 6862963506918730334248) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 720652915320127496) (lf 2056415) (lf 2056415))) (node (node (lf 110511187435657) (lf 3227943) (lf 8781713118765142343716) (lf 110511187435657)) (node (lf 57728185999397) (lf 6862945479326081286160) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 9371954890327439704108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 1062924286098374664) (lf 7315726437) (lf 7315726437))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 8707718983484380266544) (lf 7600770206283894702214)) (node (lf 97318390243469) (lf 92369177608216) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 9371954898024021098554) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 8781415867995595816972) (lf 16040943787) (lf 16040943787))) (node (node (lf 116558232961156) (lf 878307490654584856) (lf 116558232961156) (lf 116558232961156)) (node (lf 133603213598867) (lf 1144019866924613660) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728659) (lf 116008409333780) (lf 1728659) (lf 1728659)) (node (lf 136905641205973) (lf 1071934784022216718) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 319523) (lf 1008913531397734458) (lf 319523) (lf 319523)) (node (lf 140200686117023) (lf 9371783751342576058408) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 8781289765007005958152) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3162419) (lf 1062940778772791334) (lf 11476770955)) (node (lf 792726454291169416) (lf 109960827043856) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729796874249) (lf 116561118134336) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 6493893502061884063756) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724190736521) (lf 3244397) (lf 7674701316454277955634) (lf 79724190736521)) (node (lf 12819243151) (lf 116558433779736) (lf 12819243151) (lf 12819243151)) (node (lf 114912858267791) (lf 7822347338732888768584) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 76969840934924) (lf 8523735143) (lf 8523735143))) (node (node (lf 6715326495144419672198) (lf 112163272884252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220062870) (lf 1144037459110920220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 581655) (lf 1004396186398179364) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 8781442893991406600212) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 7231916400593078714404) (lf 4764803079)) (node (lf 125905424130181) (lf 1008918479804039244) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356228145) (lf 9371873823335123632168) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622460577) (lf 7231862342004387381256) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000833945388945089052676) (lf 3375425) (lf 801734196187250730) (lf 81000833945388945089052676)) (node (lf 12550758539) (lf 9150449830861283524624) (lf 12550758539) (lf 12550758539)) (node (lf 8560262138234951729288) (lf 139651802185806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 87970325921804) (lf 16040911047) (lf 16040911047))) (node (node (lf 97317584773257) (lf 3383707) (lf 1062953972912341052) (lf 97317584773257)) (node (lf 1071961176731369614) (lf 9150539907251877609496) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510223439) (lf 122604673794056) (lf 6510223439) (lf 6510223439)) (node (lf 909393) (lf 7674728317161321299980) (lf 909393) (lf 909393))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 136350046027806) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002143725928598) (lf 116009885696042) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 765703206855852070) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666230281) (lf 3473693) (lf 936838887815741476) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 7822104113566684741648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 8264961094718503436332) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 792708305234821128) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3457357) (lf 8560226092389193351210) (lf 1171471)) (node (lf 59926672416805) (lf 756688302966538264) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 8265069186607118663734) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835670185) (lf 8560027917512914272268) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013723795) (lf 878304191582781456) (lf 8707800059272789360708) (lf 12013723795)) (node (lf 11879686289) (lf 12482723868) (lf 11879686289) (lf 11879686289)) (node (lf 114912858284177) (lf 76971384438796) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577896691) (lf 738668408241160206) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038557708) (lf 1116987276527599660) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9224227823600260169882) (lf 7379562407478526738462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711950553) (lf 1098994319367241776) (lf 16711950553) (lf 16711950553)) (node (lf 16779149532) (lf 882802294725836848) (lf 16779149532) (lf 16779149532)))))) (node (node (node (node (node (lf 155655) (lf 8523833407) (lf 1062947379332612146) (lf 155655)) (node (lf 10551960982613777367054) (lf 13087752250) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11658630518499585654812) (lf 9371810767442782191646) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 761931) (lf 127557509644348) (lf 761931) (lf 761931))) (node (node (lf 79791760533807327459983364) (lf 3473695) (lf 7674701308757696561188) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 819734300642738192) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 9371783753541599313964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 8781442887394336833544) (lf 1925351) (lf 1925351))) (node (node (lf 9961593089371192508422) (lf 3539279) (lf 8560090987698906873904) (lf 9961593089371192508422)) (node (lf 59927477723173) (lf 954846689523630104) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 9371954895824997842998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020815994978472) (lf 747674507984289804) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46731190509587) (lf 1008895936393117712) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318390276241) (lf 14227767324) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085524113) (lf 1044951121422778380) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 8707628892800135020558) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 8120967233) (lf 1044949473497514064) (lf 1597587)) (node (lf 106113677861009) (lf 17047249022) (lf 106113677861009) (lf 106113677861009)) (node (lf 11732696719620923932726) (lf 109962437656616) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1663131) (lf 630578718380752904) (lf 1663131) (lf 1663131))) (node (node (lf 7379454313395251101828) (lf 3195179) (lf 801731996895559718) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 7822176171160722800656) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 136351656640566) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854089) (lf 3440993) (lf 8560226095687728234544) (lf 26939175854089)) (node (lf 1062946280693907620) (lf 94568200896536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 7600977398250670227520) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 7010555458514021908492) (lf 7315693613) (lf 7315693613))) (node (node (lf 3691175955) (lf 1008913529116033048) (lf 3691175955) (lf 3691175955)) (node (lf 8929061901273685835922) (lf 1144024264971190300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 116010289201200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 1062937482922655764) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221568645) (lf 3227913) (lf 765702100633337892) (lf 13221568645)) (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 17114325179) (lf 8265006128515753967656) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 792721504474628104) (lf 794719) (lf 794719))) (node (node (lf 11476885643) (lf 3211577) (lf 8560226090190170095654) (lf 11476885643)) (node (lf 1044931881915941000) (lf 136349106503696) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912455614601) (lf 116561655005256) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015049) (lf 3539313) (lf 114354578489400) (lf 97316511015049)) (node (lf 16040419495) (lf 7822257240352062128152) (lf 16040419495) (lf 16040419495)) (node (lf 8191291231262545068174) (lf 9150539935839179931724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 1098955282677432332) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560988168) (lf 139651063988252) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279136297) (lf 7600815249972386922526) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 90166329311268) (lf 2023641) (lf 2023641)) (node (lf 66528306077753) (lf 8560172037099036901396) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134560903) (lf 3424531) (lf 801730897652367396) (lf 10134560903)) (node (lf 1026915284114751620) (lf 1008922877850550356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575921) (lf 9372062974519473537064) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976446263456) (lf 747672308961034248) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112711552835723) (lf 3260741) (lf 882798990016872490) (lf 112711552835723)) (node (lf 33538393350187) (lf 8265042144118633463824) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214667) (lf 139653010145376) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 1071944681640542220) (lf 1908841) (lf 1908841))) (node (node (lf 7674566190327676371080) (lf 878285499884830736) (lf 1071964470836232252) (lf 7674566190327676371080)) (node (lf 3288703017) (lf 918821190502694940) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 1044909887320645640) (lf 6510223437) (lf 6510223437)) (node (lf 7315726385) (lf 8781587004781436207116) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671579283) (lf 1116985077504344104) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 7600878300367170224158) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 950373881993625642) (lf 5973385241) (lf 5973385241)) (node (lf 2056379) (lf 792727003643379754) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1138821) (lf 1148555360443547838) (lf 127554087092280) (lf 1138821)) (node (lf 105014166282391) (lf 13691543628) (lf 105014166282391) (lf 105014166282391)) (node (lf 1423172670715166748) (lf 9371864810638310735902) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 614427) (lf 130856849883196) (lf 614427) (lf 614427))) (node (node (lf 92918464454791) (lf 3195173) (lf 8560172045895129923620) (lf 92918464454791)) (node (lf 31338833174537) (lf 1008885487810871312) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 9371864818334892130348) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 936823494652919816) (lf 1990891) (lf 1990891))) (node (node (lf 9731956871) (lf 3473749) (lf 1098975073886732336) (lf 9731956871)) (node (lf 90673421238059478307602444) (lf 86871619387416) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 7822320309438543102010) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 765688906225369100) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182981046450943836164) (lf 1144021517400522768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 864791188308672540) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 950352989393338382) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724918087124272316500) (lf 7674638246268285353998) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1071986464424575084) (lf 1409359877)) (node (lf 864779649745617040) (lf 1116992774085738550) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691405471) (lf 123156577386536) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 8559919828922833928200) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3440941) (lf 91263492096038) (lf 1138699)) (node (lf 97318121824393) (lf 94567664025616) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 116560715481146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 8781587002582412951560) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 3195235) (lf 9003056039848619868208) (lf 44531361882121)) (node (lf 11879669927) (lf 9150359763266782461976) (lf 11879669927) (lf 11879669927)) (node (lf 1695823) (lf 9150539929242110165056) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 8707655913298387664908) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893319) (lf 92369915805724) (lf 10268893319) (lf 10268893319)) (node (lf 34638441930791) (lf 1144026463994478620) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 116012436684880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114800375) (lf 738671706776043540) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 8560054952304818077732) (lf 11074183301)) (node (lf 10773096719422698307588) (lf 1144021520621748288) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 140200551833759) (lf 8265042157312772997160) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 1062937482117349384) (lf 1843423) (lf 1843423))) (node (node (lf 24740152582155) (lf 3244349) (lf 792726996932493354) (lf 24740152582155)) (node (lf 10994736881380184383522) (lf 9371765723749927010320) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595131529) (lf 116561923440716) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 7231790286609372577804) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559503) (lf 3277173) (lf 134148203708472) (lf 114910844559503)) (node (lf 12819161231) (lf 7600923333064909127704) (lf 12819161231) (lf 12819161231)) (node (lf 1712209) (lf 9150593983432754987092) (lf 1712209) (lf 1712209)) (node (lf 7449976937) (lf 1044912086343712780) (lf 7449976937) (lf 7449976937))) (node (node (lf 119307280490633) (lf 878307491057238046) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511056563710617518104) (lf 94568603549726) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728663) (lf 1071972720797663268) (lf 1728663) (lf 1728663)) (node (lf 136905641238745) (lf 765702107344224292) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 8707664933691781955620) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 1144050657881211000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953567408) (lf 123156845821996) (lf 12953567408) (lf 12953567408)) (node (lf 876647) (lf 8707610875103090622472) (lf 876647) (lf 876647))) (node (node (lf 112711552835717) (lf 3408201) (lf 1071950177185005610) (lf 112711552835717)) (node (lf 24741897609229) (lf 8265060158517142978576) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 8264979114614571089974) (lf 15772278987) (lf 15772278987)) (node (lf 108807751456828358694338600) (lf 6493992581253686394892) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 774708755769425936) (lf 1062977062656868412) (lf 1204243)) (node (lf 35737416572945) (lf 864783491727163420) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 1004392886252634124) (lf 53331750363153) (lf 53331750363153)) (node (lf 860241) (lf 8781713105571002810380) (lf 860241) (lf 860241))) (node (node (lf 12550627467) (lf 11543273516) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 9371765731446508404766) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 1071972721200316458) (lf 5973286937) (lf 5973286937)) (node (lf 16846315707) (lf 936842191719497770) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138823) (lf 1040505) (lf 114359947362364) (lf 1138823)) (node (lf 8191210140627843072142) (lf 14228414548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956091) (lf 9371900839435329765406) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 1099008065611399276) (lf 2056413) (lf 2056413))) (node (node (lf 92918464454789) (lf 3326245) (lf 8707908128071660404772) (lf 92918464454789)) (node (lf 26940786647049) (lf 86871082516496) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 9150539918246993887276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 882780298319200264) (lf 1597603) (lf 1597603))) (node (node (lf 13892722831) (lf 3424599) (lf 1062946276330930224) (lf 13892722831)) (node (lf 95119232770189) (lf 7822131139562495524888) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 9150539925943575281722) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 7674611223571009454092) (lf 15906726059) (lf 15906726059))) (node (node (lf 954846693886673028) (lf 13087473688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11289920813158002606098) (lf 918839882200645660) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745107) (lf 950352989795991572) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 936826793187835918) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 747687702123823140) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 900827140340645946) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140200686117047) (lf 8264961092519480180776) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820701) (lf 6493893499862860808200) (lf 6241820701) (lf 6241820701))) (node (node (lf 2885804043) (lf 3244337) (lf 882796790993616934) (lf 2885804043)) (node (lf 128104984289445) (lf 100065222246416) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 109964048269376) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 720654015100207116) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 882803388063383602) (lf 10035389090457605750796)) (node (lf 12819243175) (lf 109961363914776) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 9372062987713613070400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 801717703512834060) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546503) (lf 107214866432028) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161190) (lf 1117009263874179100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729111) (lf 130856044986478) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 792714902304587796) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1105927) (lf 3244303) (lf 792723698129174564) (lf 1105927)) (node (lf 10773348923200854310916) (lf 954875282128011340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260921) (lf 9150503887250951602216) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3244351) (lf 8707655929791062081578) (lf 42334217707533)) (node (lf 12550774955) (lf 7527136352371890192400) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 116562057658446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 747685508469276684) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773261) (lf 3187075) (lf 882809985133166652) (lf 97317584773261)) (node (lf 855780697633505422) (lf 9150485864056349065240) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523155985) (lf 116009215262728) (lf 44535523155985) (lf 44535523155985)) (node (lf 909417) (lf 7674701295563557027852) (lf 909417) (lf 909417))) (node (node (lf 972861642219094152) (lf 1008895937332641822) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511308769138242289688) (lf 105563719991326) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 2023623) (lf 950356289807319082) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933528) (lf 936838893184614436) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 1098968476816965668) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 7084234350616960499728) (lf 11342766215) (lf 11342766215)) (node (lf 12953452704) (lf 7379517379178834346028) (lf 12953452704) (lf 12953452704)) (node (lf 876611) (lf 7674611221371986198536) (lf 876611) (lf 876611))) (node (node (lf 918828891648401546) (lf 3342667) (lf 7674728333653995716650) (lf 918828891648401546)) (node (lf 59926403964941) (lf 9150593946049359642640) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 8265042165009354391606) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 7010501415318493364236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10134659219) (lf 9664225296) (lf 1099008059235991612) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 1144006672784883740) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085573325) (lf 950356287794053132) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577299093589848621104) (lf 87970460172302) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10478164980977407000588) (lf 918828892922937388) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998078618) (lf 8264979101420431556638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885013) (lf 950367285326413872) (lf 16711885013) (lf 16711885013)) (node (lf 137455329968348) (lf 96767761121328) (lf 137455329968348) (lf 137455329968348))))) (node (node (node (node (lf 1204363) (lf 1040449) (lf 134151156957244) (lf 1204363)) (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576148511) (lf 7084324435803647606824) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 6051162634893771505672) (lf 1728715) (lf 1728715))) (node (node (lf 110512261177481) (lf 3260711) (lf 765703200144965670) (lf 110512261177481)) (node (lf 57727112224777) (lf 7084306408210998558736) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 9372062976718496792620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1071931485487333384) (lf 7852597349) (lf 7852597349))) (node (node (lf 1187857) (lf 3539291) (lf 7674728336952530599984) (lf 1187857)) (node (lf 130304007577765) (lf 7084306412609045069848) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 7527172407557188288576) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 9002776796880513089548) (lf 16846250155) (lf 16846250155))) (node (node (lf 116558434312324) (lf 900827138058944536) (lf 116558434312324) (lf 116558434312324)) (node (lf 837769598262853778) (lf 918844280247222300) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 1062965520469164052) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 765699907515662356) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 8707610890496253411364) (lf 4630814725)) (node (lf 352291) (lf 1144021520219095098) (lf 352291) (lf 352291)) (node (lf 12819325111) (lf 7379562412976084877352) (lf 12819325111) (lf 12819325111)) (node (lf 1843421) (lf 666607515668217864) (lf 1843421) (lf 1843421))) (node (node (lf 13624254603) (lf 3195187) (lf 1071947978161750054) (lf 13624254603)) (node (lf 1044931881915957412) (lf 112159850332176) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485877828) (lf 123158187999296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 639588116927201292) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417992845) (lf 3309933) (lf 8560145031993947045938) (lf 88520417992845)) (node (lf 16040583345) (lf 123155503644696) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967695) (lf 8265096218100487585864) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 855760899175546892) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 116559171977244) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 1144050653250650140) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038938879508502) (lf 950356289404665892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9372063017957968363702) (lf 882786895388966932) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2617368583) (lf 3440913) (lf 7674638258362913259556) (lf 2617368583)) (node (lf 774711505958748292) (lf 1117004870861127756) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362592313) (lf 9150539916047970631720) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764496) (lf 7674584199774221926408) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 8560090984400371990570) (lf 81000834017446539126980612)) (node (lf 15772115115) (lf 9371810759746200797200) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769480) (lf 123159530176596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 87970325954572) (lf 16040911015) (lf 16040911015))) (node (node (lf 114909770817673) (lf 3506559) (lf 1071961172301299772) (lf 114909770817673)) (node (lf 1071961176731336846) (lf 9371900836136794882072) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5436465169) (lf 936823494854443016) (lf 5436465169) (lf 5436465169)) (node (lf 909361) (lf 8560172032700990390284) (lf 909361) (lf 909361))) (node (node (lf 2080612379) (lf 837761900606865448) (lf 2080612379) (lf 2080612379)) (node (lf 33539064487979) (lf 139648580960286) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 116009885728810) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 792724804620124198) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40133852274697) (lf 3522845) (lf 1044925280483246116) (lf 40133852274697)) (node (lf 1384489) (lf 9150269686876188377104) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 9150404810258172526636) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 7231916385199915925512) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204107) (lf 3539277) (lf 8707800044979138199594) (lf 17043571204107)) (node (lf 33538393350157) (lf 10200776728) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 9371873831031705026614) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425608) (lf 8707601870102859120652) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013756563) (lf 864780748316999696) (lf 8707908145663846449220) (lf 12013756563)) (node (lf 12953460905) (lf 12885426204) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573265) (lf 116007872430092) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846332147) (lf 8707601871202370748430) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 1116999921515298860) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 7527136360068471586846) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272217) (lf 14160461880) (lf 15101272217) (lf 15101272217)) (node (lf 137455329968348) (lf 936845490254381104) (lf 137455329968348) (lf 137455329968348)))))))
set_option maxRecDepth 524288 in
private def p35831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c13092251cee1b041218e99080e0f641ef8e8b240600441324407864638b474c8e77047e1b041698e81048609940278e4108ce101a919c2610d7a48928fbc24323ed48c64ab8898a4433ab41698e810d6e4882917c24300a61b0c1324933906e227241fc67b107e24ca2a1c47f00e2150c36e84aea45b1adc35e8eab0ece3ab2915c70d059d48a638987150c55489e3b58eaca44b3ab4908c2d32421488e2448ea6a4370b8c169921b1d0148863b38eaaa43b090c360878104ce00441d1521ba3ea0b3c716870d06463ab2908c76b1d0147d605982e9059924b644d840b92b2229a169c40b05520b4c9008ea704860984496825e909b48442044839865e39da205ce9910723a8c2058eb10d820b4c121884d07b20f6c8fa8e8a909b39ac41c8ea3109a39dc7478457075e08f419a83331d5e38ec366805f04e6227441b88d7242f2024213484d85a63a3c41c8ea308ae39ac2058eb10d8208f44268e4104860f748f1840783e602cc179840724230b34906d213119947fe121826690733a642058eb10d820b4c1218839066239dc17991e39c5a012c133494b867a38ea41cd1e323fe0b4c634440b9cd6213472082d30486485c74c840b1d560adc35b920104c63a9c015804b0b4238b40f9921088173a3c3e3869f109a390414886cb12961bbc258921b0f22253c41c88e7129a20dc467920d1d161e24205921ca43f11f402986c309354876169921d0ec63ab290ec6bd0e6e1c443ab8eae8817213472084f508163a9c23c803d0915102e169884d1c82090c23e80530d86127432087631d5a102c3c287faa437167c2d08ea7243311f402986c30939252e1698e8f0f8e1a7c4268e41048624d4419894b24321e42205ce990752148471681f323c6102c20783d905e60e9c73b801f0e2e0b8290bc84d1c820b4c12192172433168475380530d86099a90bce6b242e0adc75586cb1d1e1f1c13f823d24321a7c4a48790a42f213472082d31d1e480475386ab0b42485c75587c70f220a44365823d12924866417889904d9485e169921584861adc130521392ae2292908ce990d5611e474791e30f8a1e444a6894f106e20e446788e7081e122c18582f309ea3ab473b920f8e2e1cda906c23d109a39041698e8f02e61dec1d68397117a20bc4a4920d24023a9c35585a10f8a1e3a906ce8f075a08f43bd884d1c8205cc1cb88bf1066226c13f82b71d561b2c136484d85a6090c027884d1d5a1af4133520b913648264ac88be909b2134716804f05a63a3c121826704be1a6c35b86c105523aac73592091cee3ac43e3827f241603c4725c1571c95482e365801f017238ec8f78899105e25240ce859f0f2148261698243009e097c4268e2d0702474a426c84d06163a62903c007072d47ce1978e6a909b0334392804f05a6090c13386c31d4e13fc4264c6b8b920ef2426cc6b0a5b191429642d384860c7c18e83111d5a3a647168e77109a0b4c75386c306f20992429c92110a524f632185b292772144472c95111c90b4e18e8e2d00720c7c75684ff0d4e11e474c83111cee2134059870d047e0b8c121837904ca1a043608eb10e5624ec49e882f106e229447282d309160f641ef85a11d1647cc720520592761caa426c0b30e1a08fc1718243002200ac029804f1d4e390423c86a709fe07cc070884d10a220bc41b88a511ca0b4c24583d907be16847458eb124071e041d2492d809e39040258e2d0056004423c82430d021a6c35b86bd0d823aac7568eb109fe168424588e111ca20bc41b8899125a24f49018e770e1a0bdc3955203866a0ccc1978eaf1c7639ac38586c900be08f433d82730ef60ea41d18e8aa403090c02986c304c547fe2368e4aa3fb0eb474751fb92a222428fcc72101920b828fbc6c123eb1e041d2801104cd47ce0bd83a4a3e318ec2f98660a3df08fc02f826ea3db216c8f5c95d110147a635a86fea3cf1aec3fb51e58b7e22144aa8916a3bf1e043d04d399a7215c42b191de9a7334e48ef855515c534e62b5855f1a71478e74c84651d1d47865638b4100fe332a8efcaed0ab22b828eec05b0d9609ba605c2c5057a1adc37f4bcb8c9e197440686250a891c1e3838bc50dd6302a479c94511e51c1e37686e917951c16383867d0e09476e14682811cc1476632785fd0cc5475e327857709d6151a8dcc6512371475611e823b047e40c28e9c0bd062603c28e8c71b0e9913863f887ef0d3107a68d4821903d200a226dc4e10b8a136a38dc71b0e3218aa8e7c60303ad473630181d8a397256c48551c98c6e16940fb91c7921a47164aa887aa38718cc0fb8659238321e44ad8924a37f13c42a651b78bf6193c2bd91b70c2a197a8dec651094a13ac2ba8546a3771f9c16b83f8a37312942a551b7894a193c2bd8546a36b1fb440851b38c9e160431e865ea3631f9c3ff51af838e46b6440895d10dd46ae30281d887eb2224494895e83b71ef434c41d383b617240e943f387ea18a41f951a98366079c10c51a78d661bfa8d2c72d23471cc434c51a18c9a077c8cc519f8e5e1ccc34c519d83d6084a8cdca2314421a628ccc4192325465e3ac875322dd46565a08cc10782329a8c9c1a9040546467578ead0eaa3a028c7c0bb017e18aa8c6c04f04cd462e11f83dd059d462611d8252a30f461c01b80311c55461e77c802d1cb9461635386af2139) (ReplayFast.packedGroup 6 0x7bc0f68028831f10b41f9406182f60652004c97305a639ac73b823f080e09fc74782c50d6e00240308e8b075a09b444d8833114e22fc3f789731cee08fc9218243100239040b983970cea0b4405991e280c3002474789731cd639dc11f840704fe018475183af04da226c41988a7031e486c1ee8e98831f101c13f8e8f1cd6018475183af05a63a0422e89731cee08fc004826d113220bc46283d10f82490c44d8833114e238416286b7048627bc13383590056012c029804f0da638b47538e41181602cc8fa84b105a20f6433591f7091216847584061880e0b4c16286b7048601840c7826706aa012c92946c7847e2264452826f05970014168406180c2063e75782d30ebe3a02030c40700120b4c74789731cd639dc11f924304fe3a0403083a904da226c41988a706aa38ec05b82d10e1a3ab41918e991c5a05a4231812308662aea030c9731cee08fc030921b0d8e0b2c0c746c78486101c4b982d31cee08fc030921b07b20e7c0bd8e411d1e490c13f8e8105a21c3475683231d3238b401a846303e61b1c1bb923701b51b3e4ac884e8d8f0b4c740812312610186203800912e639ac73b827f114e20cc44d91ef126100261698e8f1cd63a04337920700120ea41d68e8b031e229441788b300c2118c74c418f92e639dc11f92430486486c16883d901660e84716878106461a92030ce8f1cd600241d78ea3080e481c3668eaf05a6490c13f8e8106ee0d5471d812300c1002690382d312e639dc7408009016601867168323244d0026203920704b239ac3668eaf0d8e19cc33786691d1e00244b982d31cee08fc921827f1d02090c41b82d11d162294453882f10662314470889b04d6000402b805f1c760d54751845d00c20f441e78e410f8206fc0bd819b181600a42cf84b108fa488a030ce6b12e60b4c73b823f080e09fc921866f05a2229c419889b04d6018402f800700022354452882f118a21a441b8e8b0d9e1b4416286b71d1e3a046b18d5f08ba0f441e785f10b7e245c42088850f8a1f046b18eb10f021e8440b859f084e10a40c781e10401481e73586cd1d5e1b1c339866f0cd2101c16982c50d6e3a3c4b98e77047e490c13f8e81240e00ac0258053009e38b49298ea71c8202cc1aa883705a23a8c74588a508ba0ebc41788c511c20f443e08c0b096212242cf85a123be3ac2924c81707a1484632287fa919b20bc4668408a40f0b4c2038243240d0026169800f048600242039207858a1adc13351fd9d5e24c61aa8e3a906f25cc7358e77047e490c203827f0cde19c416888a7115220cc41b8e8f113623048fe400992e639ac73b823f080e09fc0048e8b0fde229c4548833106e226c46089310ce23a3c8fec3ad240e09aa498c97300123a2c3f788a71066226c7358e77047e101c13f91fd04d91fbe4b98e77047e486c1ef8e98801302bc4b982d31cd639dc11f9243080e09fc90880091d5a0ca438680b905a238ec24fc8a9126647ba004d2111d32101c12d80af0046007c00789731cd639dc11f924304fe090c6b08d65064638b4924826d04de47bc1d480091c760e7c1d180c501820f643f783f90ef21e0431582cd06aa3ac44548eaf106e1c3c498867b0d563a9c2868643093d492620389731cee08fc921827f05a63a0444c889b105e20cc45988a724360b441ee870f1d463abc1aa8e8f1c76118c92452119d3202bc4b982d31cd639dc11f9243080e09fc740866f0d8e1b341688eaf114a229c41788331d1e22cc46a846306ee484475683230e2238b40918e3b02320d543a68ea310060f741d78426a4a31c3c757482d905a002a924c12306ed25ce4b98e8f080e09fc1698e810486494415686b71cd6099c0259253069a0d24751845d246622648c8882f0e2e2334924924307b2102474c52539c5a490c1698e811c7605a40918aaea4a3101c1698e811d560b141a3875b1d5d493e0f683f6a49b08f41d6839492e70b4c18c8973069a46424b9c2d31d023a3c74c8463062e38b42038319248609fc71d8169024625cc1bb88b3105e22649208e6b068e4642920d23300be3a8c920826ea49722cc1bb48319062002a924c00f05c1491e4a888cea48b08f4136826f0762017c75183491c75490e1698e8124861af475683011d31490e17182d31d02090c74c82ff23c54906366834b1d5d48ce11e83af04da09ac366805f1d5e0d3471d52218b3e1684753918d88fa2536290849e917b11e435585a109152006121918c8a1b1474286862a880f090c20382e324651fe64ab88bc880f101c74746a58ff2185c4004407880e3ac435286ab245e3a9a038c0710bb91a9635286bd048625341324cad88fa127a4a6ccad1c5a0b4c7408e9908c6101c7588053009e3a9c72081f30b42103c4678837129a1f143c846a5a45e0b4c7408e9908c6101c7588ead244232b471682431d4e1a94720804f04c948fe3698702a47b1b4c380523b91ce48e64a0894e8d4b13fc01c84790d4a07cc2d0840f091623944674cad8486012c656832324420992916c3511d4532b61698e81048648b413144079d32101c9128319062e48e416b8e2d1d5a48bc753852d09fe32b291cc407244a0c5c71683191d5a1b041698e8104860f6491782651d4e14b400884ff24063a2c1ed8ea3069238ec0b48123157d48de427923592b222d2912c6c104c3090c13044078d82)) (q (ReplayFast.packedGroup 6 0x38b4199832f066a38ec7358eaf00be0ec41398899113a255c4a8888d11ae0b8c12a8e4b183a09fc1c6425780c23a2c0048e5f01f63a8c1ed823b04ae22344ab8899114a0b3c5948e771cd60ccc1d88d5f1c750b2e139800505a903ee16580091cbe20bc07d82cb8012397c11d82cb1cd60cdc1a18351069e3a0473b8eaf1c760b9493288a912a2224443442cb9d320b2c73b80091cbe0bb41658e770012397c4349243111a38ec4ab83550d8e3aba165c0611d16002472f833106963a0475786cd248a22644ab888d109e21a2030c0091cbe08ec74780611d020a5460f884d111a255c44c83e71cd60b2c7518c751cee0d249208e3a98eb0b2c75183e71cd6307c426888d12ae3a3c0048e5f00c23a0414a86c7248647f2165c3e71cd6307c426888d12ae229444c8e8f0012397c0308e81052a08ec1d7923304da09ac73b866f05950f9e1f38ea3183e21344468957114a002472f823b06860d441a792671ced307e0308e810012397c427c2f91d3121061248011073d0f9e74780611d0211741f38249108239dc1a283471c76213c71688d92321213e74780091cbe01847408295109d236638b80bd06360b82420c0611d02002472f82e5109a22344ab88a511b20d4c71d88411d31213e17d8123109a0ddc91a888e87cf3a3c0048e5f00c23a041ec83e71d46117474c82f9109e21324a7c3af0d9a496246cce810ebe3aba426ce8f0012397c0308e81052a21a21f3c3d907ce3a3c0048e5f1d3201847408e7705ca118c14a894e878f031c3154061849221340308c1f1d31018603083311cee0f1c0048e5f066e0cf473592431c7521361e380610012397c1ec83e71cee3a641768869111a255c4529226878f018407dce8f0012397c14183371cd501d635c87fa80c33a640308075246e38b40048e5f1ac2359418382ed1d5a39dc1f783f12436392c03a92371c5a213474780091cbe08ec05e80f50056013475386af065e495c73588990506495207bc0f7001e03ea03ac3c7109a01d41bf8c1a80eb018403a83a9078e0f647518e8f0012397c11d82831cd60ce471d832f067639dc75780b7183a0b3446c89411155307622a921696530cbc4988e7693df491c4484075878e0dfc42680751835253e427886880eb3a3c12480091cbe35846b28283053a39ac75586d904fa006403a807307461a043c187030e0218042ee48398c0a075a1e3cea3109a3a3c22f8c6880c3018441c8ea3109a3a3c22f837f18d101860048e5f10723a8c4f782c324c63ab41978e7705de38b47518e8f08be20e44f78eab0f9209fc1e380091cbe1a8c030888f12b2231c1e883a9112625044a7824907420e7c34087790f0200440bd8eb11c8248843c740618012397c11d8255005600ec0308e4093df09fc1588e6b1d32092474783af0012397c11d8c1f10d222344ab889913de48cc73b4839878e3a8c4268e8f0492002472f823b10720a0c63a8e6b1cee0ce471d80b71d32115c60f83dd16520b341e288a70676256475788d5242d252e3c187d490733a8c4268249107239dc74c8c1f07ba307241cc2491072358c74c4839909a306a1e3cea304923a6460f8839078e39dc4a58c759d1e002472f828323e50f1e1248c1f1d1e115c42680091cbe08ec6b08d6507ba3074141829d1cd63aac36c83391c7602dc166833b114e3abc4ac88d5078e0ea490b43c7983a092463a827d078e006403a8073190a0e9c30287830bb920e61bf82491d32307c7478ea308ae213464183dd1cee20e413f894b90d222344ab8899129520e6747884d049220e460fc0092316397a41cc4570012397c60f8c8305060f7441c8e6aa4d31ac436c82b10e01498e0048e5f05e220e24a5d2571d1d2136747884d1cee002472f823b05c60c5475686a9062638b401b8257111a255c44c9256909b3a3c0048e5f05c62134735828324c6490c4a546c78e1e1b1a426ce8f0012397c74c82e304760ce419b8e3b1d4602dc42652679d5e38ec932c70f24bd21a60048e5f047621a2426c45707ba2132921c05f0476499413786690cde0944921925ea4cb08ec44c889b12ae256444688a704a219ac92f52638012397c14182e304763a8c1d78e9913de255c446886984a221a412786a91d62233c7564bcb8b8a171c5e548d192822342930c7e10ff5497e05b82d08d8f1b34363525d8c7616ca92dc6010dfa1f5a92cc23b050609b292bc0091cbe0cbc1988e6b1d460a0c919525592ae223412a49ef913222944f749318012397c176823b12620b3475780b7068238ea929c66f04e5490e909888c91d3248447452378012397c1828e98a45b48c444652278012397c11d833f24a20b3a911c0f924371444291862aa40f129c26f51f5850e39aa8f1c0490329358e0048e5f060a0c1c6b18e2ca3170c1417683071c5a39dc6b1cead017a1c5c4b94d5f80be09ca4f7c3dd059e0b34337800504e51cae386872a92e70c4c170494d88f216842444841816e2102498c70f231521060048e5f05f208ec16888410e1e0f749168eae919f1ae40048e5f005600fc01d80371d4e3904716847d0b5a2532434c23b0d5a0942427c89112a2233c204484184760b94166483785063a3a419c5f50bb920be74082951d1d1fbe35987028fb70e543e9c3ab1d1d101e03a827c85a71f4c2e387da8013101c00482d31d020ab43b88eaa84cf) (q (ReplayFast.packedGroup 6 0x4ac631e85770a49110e10f844290d3193c10f8868a55f19340d182029d4f18dc0c48ea6a55b1f943f1869891e3255447848df8d3222fc3d687d090ff237c43f500b8f661f62165c655089e0b2a2d2c5930b4916be06a81fa891f16bc805848f0e6d4aae223880ea55318dc953c189183d4a96040813aa5471c4493352a191e2255442f529f8942130294ec90110b50ede31c83b6a537060c49ec5f71279233e31b88cea53318143ea52978f3631b294ac7d90dae1772949c7af0fa94a4624284be9077002c490883aa51f068c0e2528d80fa071a945cab501aa323a63ccab101aa31e28c9c64d084a464a203c653080d24a643c885c922324a4488486391be218a480c95d12014a26369874ca50f010407852858c7e49b6327821f24d924f62cb893ca017165c805528381aa155c09b52818b92176c3ea493d8f3624f293fc113047149762f3925ca4fb19143fe51c5831207e2439c873238a07da93dc655037207ac10c52798bb2175c1dc43b781aa07da1dac3b50bb60eda93bc6370312068c60f52758f763592939c6170c320fda221c655088549c6327926c811b02540468028886f194c3f087bb086e203a465c95b119549be2c984850b4549b62ff8662a4d71d0c933491592ba24542df52678f6a1ee434c4905928a2412931c07f038d49760c481c4a4b3193c45352578caa11248ce4c8389c210fc1fb83f90736320a92ac6d90e05494e8c78028a4a31ecc3ea5249870611ba923c5bd0385491603f81c2a483195492045e98bd215bc32c5241885e467291bc117237948d62cb925c9117237c44552338c7a16143305227813a1c0a910c6290ff5485e493920b92aa21ca8fec7b10f5a1a628f9c7e70ff547c62df886f12ba24526b1c653087a084c314880e9103358c44051918fd61fa434c45b38b2e16ca805c48d0b5d3fee80584631ff5462e2cb85ae9d631c4412b4eaf82f60e7a753c1e1080207e2751c87910e122660ef81a31132080a056d1ad038902ae055800d01593a3e3f08e8b8c7e1fea740c6d31cd71ac43814e4b8e861d1c34c4e418312233e2c988ce9c771ebc6b2c6530fc2203a6b1c95d1245358632a84350372084a463c605118d307e2f38593183d357e09081f699070b7c34c4443888206e48ce44078886101a46ac64f11a931d625284de9217193420a81e3040511d61c1847491df242c4ad88ee921b25544864c1f8b4e071460ec90b12b621c2594c7ed0f5e24c63298431101d235e485895b110523562fe88a6919f169c486895510f607e2466c6d31019231e0d881d49187040c09c48c18faa22fe3c987990d312226494888890f3256c43c48a78c7e198a452c1b10f760ee244ec1df234222660fc88919102257443b4869835a4672427c64f23e121362fb87d4906f17ac32c4253807e094a417c0891132255c42147db8dc61b842ee44078fda0b2e3dd880e82ff0914371840680c31a3c349817f0749000e0048e5f00063a04427806081f7012407c40618596000c74080fb1d46018474580091cbe3a3c1d5829508ba21a4446888f12ae256446988c72492109a3e9c0bd01e11b1e3588700872b1acc38042cb81f63a8c03088911d15095e3588736800703ec75180611d16002472f823b04ae3ac4356877b05960f8473b8333065e0cd471d8e6b1d5e017c1d886cd04e6226444d895712b2223445f8397000620dc12a42cb80c23a2c12b8eb10ef6002472f80fb1d4608ec3638e77059639ac19c87d31c7602dc16a88a912a223043ed42cb8d8e39dc0308e8b04ae3ac43bd80091cbe03ec751823b07620e544618941113e22ac4178e3b06823abc38786cd059520be05b805f24a60b52363c0611d16095c758877b0012397c07d8ea304760ccc19783351c7639ac75783b100be1b341ca920b04e5095e07d8ea300c23a2c0048e5f0476213412b869b0cd21abc3548ea71d5a1b1c199832f062a1c5c71d8e6b0e6e0ec402f852104e638b474c8899060a0f6c22d88cc8d8f213412b80fb1d46018474580091cbe39dc1f0882f1c760ce4735889d076222a44a886c6913b03ec75180611d160f8445246c78cda08ec363482f81f63a8c0308e8b1cee0f844678eaf0012397c426823b016e0b5445488a712a22564747889d11aa202441748cf909a095c33480fb1d46018474580091cbe08ec19a833b068239dc7358e3b07c20ec402f80b704e624b416a484d81f63a8c0308e8b0012397c11d866f0fa639ac1d8884d1d5e0cd41a08e771c760f8402f82731136256445388a592623a62426c0611d1603ec751884d11230f6c74c484d8012397c11d87d31cd619bc0308e8b01f63a8c1d8870f1cee0ccc71d805f04e6226c4ac88bf0cea0e523e9c32f0676494473b425781f63a8c0308e8b04ae1f4c07d8ea300c23a2c0048e5f04762134757833506760d0473b8e6b1c760f8402f80b705aa22a44a8889d106e09aa426c67101f63a8c0308e8b0012397c11d86cd1cd60cbc19c8e771c760f8405b82d511522544363c8c10729095e12b8ead109a1b1c757484d81f63a8c0308e8b0012397c11d833506760d0473b8e6b1c7621341d8805f115224cc139484d84760f84178922a905f03ec75180611d160eac92b845f1cee0f8421346c784ae1d4475643e7828203c212bc8cf01f63a8c0308e8b0012397c11d8e9907b6095c17683051cee) (ReplayFast.packedGroup 6 0x78c99d4bd1834a068c558822117a12cae9ca8b2b0bd632529cac5e70bc22cb241bc07d106d4e4e4758896a7231aec24d538f8ad6139408182011106221c47a89050a0a1d4429b5389901a203c39c8411271214e29c6c1df23254e2e0ef8202a603040c98045a38b464bec2835389920e222c1025359a6b208029c3d2830eaa14129c2d1eb04094bd62c9864d0352464c44192f511094e0e05c80f0a7031fb440a537f8bae137a9bec6d7234d4dee2528544a6f34ab43fb537783be07e29bac4e511b54dce02686bf09394dc60818204a3bb12848ee536f893a1aec294536da6561ffa9b5c8810cb14da63f093678f5e20329b2c7dd0e4a1fda432c5c50bb2075a005c86500154d8e37c8698a6c313ac2a6535f8d8632b20ecc5db03b14d5e9ab85a4a6b74d6c2d3535d8b4a4d6e8e589250cb14d662de8534a6af120c26e5355883e078c96d53538c1e08029a8c4a50b194d3e3a38743117d4d363888736a69718fc996534990f207da9a3c63d23b14d163f387fca687485c8ed53418fc24cfe3dd844d101d4cf60d283c924b9113e2278212a677108c9575339809a126a99bc1a30206070c99ad20b0a814cce05c80f4a663176c109532f8942040c9978540a5c34b842d3532f91e21302923c4c309821684923532d8bf6198a995c6250a554ca63f08451101d4c9e37e86f909354c9603280a4a647112498e5321814a4c7e00c8194a63b1fb4407531b920a221a98cd2ad0c554c5e28d80f4a62b470c26e5313809203c296fc44b25bd4c4616e83f88b7f16fc47984c0a61f0fc4315530d83d608624a0c01f032923be261871b91de168a2a0c88512062502279c71b0a8213ca985c4a50a8d4c2695687faa60f011c24c49438d721f5a0ddc1bb12854c162fe865ea607068c0ef8200a60307dc97fc89104014b3604f86010dfa4b3297ec4850b4a140497dc8fd121d4ade31a8485256e169297cc5f324b106ce0d98028a5ef114471d52f5a396219c25985a4a5e71b9c3eb52f18c7e1992977c60f0a694bb607e8200a5d71c9435252e98fc220424b2c639031249742428964a5cf18fc972c5fb0cbd4b8e35a849a8a671d3c29952e1983a070a96fc27507794b6605e80f8a59f18ec2f9865ea4bf014c36191fea4571f8440651dd89ca14ca8edc63325b147262fb82d3231616cc37c8e40a387175c3ec4e4180a2126a4b9c79b05a5259660e85a492bb09d41da495b89ba175c3eb49598a1218aa4abc63d0cbd2556956880c906f0f1441b49538086011c2d8495180d61772249c4932315251635c86bb0fa2175c26b4943836a00a24a0c649259d123e2cb848e9133193444c49398c6e39020f4c65503d124be2c991c88c8f191c8e145e98c8e17a2129c6af04a524861238972923f08f492f491d8516476a48dc29323b90e5e11f922a840b1934102426b847a09aa120c241072d09be11e826e84e708f4139426d847a09b2168c23f05a10b3611f82cc859f08fc16742d5847e0b52243c479090d122623c8488891711e424542518476094229ac6490a69169e2c985a68b47164c2d142098c9a0822100c64d0401081e32682069017192c40545398c9214e2299c6490a6514de324853684ab08ec12a424f8476093a251c951094520d64a88834908f2544423467b92b219ea418c9591061238e4ac88e290d72564435488f92b2223a47ec94511f921864a2886090cf2554433417592aa05d247dc95512a523b64ad88ec907b256c41e48f592b623ea46dc95d11e9219646d88649233236c4a1491791b624e2475c8db11d5216649088589093248442448f792822592464c941119121b64a0886c905b255c41648d392ae234a33dc92f0cf5184648f861091eb246c30848ed923a18422dfc9190b7d219e48b85be89d323d4274486591ee13a2251c8ed094505d64338174907b21940ba400b907a002a41ac83500154b763658271847a09c296dc1a90407193410152d98bd619663238658a5af007c1d251998c9a4662466c653119948ce3279232a01718148054eaf84923aba453c653114d22f601e88bca4cb08fc93251df8d82477a901c249240546d632991b4a37f19448df42658486099224bc47d092d127623e849c8f0f166c3c341818b3a0602131c24304c5097e121825e84fb091413e46658c9e1992331c64f0cc5198632786608cbf193c32f45b58b2e16d22d8c5970b6113ce24084f2893311f424c449b88fa126a2a3c6510a8d199e3278666895f11fc25742e1848e0b822a4c6510a91151632885448a9719442a5454d8ca2153240ac65310292036329880c9023194c4084e5f8012397a1d2c24907490e9e12483a6874709241d1439f84920e7a1d0c249074146ae0d891aa842f195410b42118caa08428cec6552339084e32a8212842b195410a480f8ca6203a409c65310254afe2fd92bea4f7110493d48d9848e23628fcc24723f146ce2fd91b2a35319548d452d58372112c10cc65504314b4e20892aea5a3129c2ee52cf8402183c29a52cd894a15f426f4837834a17ac32381c7242e20da965c04101454b260af80aaa58f1a2438048cd8f722332962c7e105954b0e7148f0705263d3a465c8cb11054b0626485dc9bfb16846fe52bf8c9e18f42c08660a57b1e2416952bb8d6e1c0a95cc1b103ad4aae32987ed25554ade47784bea56b06b492b52b389d6)))) (q (q (ReplayFast.packedGroup 6 0x16ce8c593e70b654fb68cf87fc8f0b0e843c28783101d4fae0f58230a7d316cc8c5817b27cf01440ca53e58c2e18641fc53e389e200a29f0c5f509bd4f7e34386fea7bb012402685b0a7b74ab43fe410f8d620b02085d2671025025e085810f0051023e04b808f00512ac60258ab0a6874d0c92e53d9a3224f4e407926ba4d620429e6c681074124c63f68930a797189429253bf83d608529d9c5c90bb213729d8c84301114e9624388e310a9044625681110a8d4e4e34787a0983f012c60f51a3a726121a491c5e10c66220c8f588792396248c0fb85a509f61962323c7112345183e32285698e6a1ff223dc5e10c6e15a406a86590c8e249430788f52396141423d85a6a747212449b53978a7e16329abc04101e54cde40b8af8a6631f9c1fb5301902e2e3297fc63f036d4bf60f683a2a5eb06940d18bd492bf06944af41b79aca1f843da87fb27461ff20d9c1b7036514ce2b184e50a664bf275bc63d1d6d02b60c485e703be02b2969c57f0cc917962f285ed16a54a9e21c92978226085a6b1d2970cc6171c2e48d62a52f186430b843d26624a2e21e880ea4c317ec2c386668b7f192425085bea42f1ba466651938c6e069495350db83be4aba75bc5850cc938ce34787369abf4f1410445a38c6a12142d140ad835202b496d4c7f894231fa64ec5c90cc5326e64d8c9f193a433c1828f0a993f0b9417d82f91e21327617682ef1e49326e64a90591dde0bcc8204c95992a3bb417f904699330b9417e82f921d9325e17682f1222d325617482e71de9324e59786ff0d121e82648d11b1e660bcc86d4c8f809e323636091fe9917068c05692ae99131f8c3fe4c878c6a139495b876325f9320640b8b5e98ff01fc99b44c589a213142ee4c7d8dae1b542ee4c7b98f6151a5aac5e10bce178c5aa4c7b86aa151263cc1a3015931de40b8b4298db205c5ef4c1f95621ff435287e30d821e825e9cb2f25592f4640b8ce2979f23d42824b27964e2de6557881d19d12cbe35993cc964f339c55ac81719c92ace40b8ac893df32cc40b8cb4881f09444f7840e95631af419191fe955f208c40b8ce6838b06940e24971890a16924afc1a317d90b3605b82cc925f102c45a48d79d6e38cc0968f7491134efc26b488190f207ea0cfc881276d06660cf8011033121fe7b388091ead21ce969846e80bb017463644e98fc210c49d291f28947003c052405d98d213a4112822d16f201744398817164e2f3c2f381890c7e18dc0d18aaf09ee1e248f98611190a2acc99d8c8909462212439c05d086e31ca39ec43308dd18462fe925089ef068c0ef85e7031218dc97085a71212244c8f5887f1abe0802251d20b248911ee3c492ea816b178c97e405d964e089411688d7102e2f3c2f381890c7e18dc0ef81a300ba2ac44978c7f18ee17f403f873d10e6070a02ec1a303be192c2f381890c6e164c3d584252326220c4428889111621e48e5920b10ce257c0fb85a70b4a070c23d878925ea01743fd87dd0c22202c05a84f70945235e1128bcf0bce062431f8637045a068c46b87c1156a2cbc640892f0fc231dc03f897125c12cbe0d181890c6e0f2499e8c1f10de1e248f591f326aa49846434ab5831218dc9e98ab5183e1f844b84b2b8c7e2cba497c1a303be17ec32f873d0af607dc4978c7a92e31e243fd48d78346179c0c4863f0c6e25c446b8c7f1566322403f92e103861e2443791f323d64d546424ab383be17ec8d9865f191a15ec06a9301192124be08192fe91af068c0ef85e7031218fc31b822d0bfa4c1446b8b2b2516323c0fb892f090a21dc64591eb0af64e5c10048d79c764f2c20887890406235c2d349718c7e08b44b7897115662ad4597c5fd27651cf663c863d2366197c63b854f0aee01fc39e8c7a965718f48d9865f1916153c2bb807f19261cf6250933689d313a464a8c97192a207464c9297279513a663493b1165610dc64f8c9d1935128e39f873d0e76128c2744b2d809603c2595d3b116562de45e88b2d10462cba5e8cc6917a208845e993d318fa062431b8823193e15cc4ff89fd18fe1f8421e8d65276e06941e288110b8e175c3da8925124e306c8e5920b0b4e070c3c4807f0d4a3224388935697a70624637882318fe2acc0d28573242d2f466348231023e2f445e993d918fb31f41e48c9aa7b3208c6384bd3831218dc0e28c1f10de482c3c491eb124e4f645e981df255e104492453d98cb2208c64f85670fc2484464653d7818600a29eac09300514f4e55883c915654ec69d88c68a7a310ac23753cf903a31ca9e6c6b10d494ec6637881d276231ca9e5c2d30d4a1ac435287e10f5e1fec406864526994f261c5846ea78f1bf42c853c5a63614e29e1c6150cbd485e0e29217276d4a361e6928ca78301a496553bf808e32b29dec4810c554eee0408138a77310b423753b78c5e19629dac78923e54ece3f087af101a4a4c3ec87fd0f321e4c369939e993f208c40e8c9e992f208c64b53b1887638ea9d7c6d323211fae2ed82188fd3203c40992930fb21fac3f486d30d661a6264ec81719394eb637888bea7571af49d4c04b23fd4d5e9ab93a78dea1bec34c53a58ffa1ae46b292a310214e8e35c87a0a7431ae49cfc7110d314e761bf846ea6a7040c9a98536a6af01e40e09356a7370b7c1fc5399820604d29cbc10319254e560818200a677) (ReplayFast.packedGroup 6 0x27ca4fac2470486004c010838513630c9c192873501e525be12382430026008412481b71c7627d407a8ef112de27f44fb89b101aa50424fac247048609240db8e3b20b63bc44fe86e913ea46cc41189f8a0b7004c01080f0a0ab091c1218013004209240db89df05c603c477849df836e410c3b881b72086091c12483f30486277c82d905520ce41a41bd89f293bf091c12483f3036e277c60d90a720d60dec88250a79c76279c12481b70f9244d2835c24704920f741bd90caa0b7410c1228249050e429a821c24704920fcc121824520da42b489c913f21be0bb41ee89f313be0a041bd91068c8f191c2374fe38d761afc3524e658dd2309a729ce6505320a341528e529ccb3f8c14f82871cc93f8ea0c8e569fb33f64875907f05ca44527eccfd905ce0be48274fd9a0c20bb486a4b91972241fc7a782fb22292e465c88f2d05f23bf25c8c30505fe4182323c37b0c8d1e164118b908c8f1f849358f3b0c8e1e1279dc6450e621ff2323d26b0c8e1f846b285c723ce50c42384f379c9a3f8c1428fd88f0b50b493586470f0a1f846b285c723ce2cbc0db85d7102238ec97f8f3b0d7e1b0479b4f3b8fc235942e391e71c764bfc59781b70bae204435286bd0d763cde3a5837f0b1a306c26b8d392156450c143906a8f0b416c6b287b5086e4a8c9f283a08c8f49ac6b287b90f6a1f8440882e31e76191c3c28f0d870603da3c2c7e11e761ae43fd86bd20b64f940db84370f0a3bc67788f3721ba0c147864f3785da0bbc79b4ef1a086419c1798ef0a86f50dc83e82ef1e9950de17982ed1df550d68748f17060a4132a0ac17b074d3cee17181b70fc2204421b87fd0d4a1b04a0a833527ca1e1479d541587065052935cd650fc249aaa11d43528463c441788ef4a8470bdca1154359ea2420417790eca86750cc179830520a150ce78d82ed1dfd50c622a8389044e0172853c29d214d41a683483dd208550be17b916aa85b1f84408833b08dd50ae007801f032d507e143828d20b113a6123871d09d20b82a09c51b01ed50360e680a283fb1af40fe8262a7ff1af4131535b86f611ba274c02324cd0e3e2f0935a836f38ec0db863f071e28844118a1a871f06dc31f84e91c760e3c237838528193c9e3e48f3c871f4ffc6b287b91c762a1c1c78f2724e5503e3e490e2a4e749cc1f083db21d549ce8ad83df21e53c9e71d8d650f722a1c9ff81b70c8a18fc321862d09d21ed42eb85c71e4e33946708c3118e2334c51185e10dda159c8cf8ccb0d4a1e8435f86c109ba135c195832700f205840668363158e196409d922390c624aa793c1b70c7e488a1c7ce3b071e06dc939863f1e4d501e10e8212a7ff416c237419f8bc2067a911c6eb104630ba82dc7e1066a2042793d413196528be06a813a836f1f84408941f071e0fcc6b287e110221ff438885c71c7606dc8f394070b9a194c51792a327fe008c240862b03e22b3610e8470945f49246b287e110221ff438885c71c7606dc8f381fd09d2008412189ed0e6a03cc1bd8324945b28b45174a03871211ba274c38f1aca17342e387e1102238ec32982e3284213a40db87fd23ce1c44a0781fd280e416c5018383140f0b8c2398c9b0442463c0f89222940735943f08811140e0b8c274838f28421ff4a0794151e4e2b3482d90e5086e280c9518245213e0ec45004a039aca1f844088a0705c613a41c794210ffa503ca0a8f27159a416c64d8437140643941d8833b213d416e3f088110ffa1c4412382e100464a8a793c3db07be416c17c83051e4e0cd4789505b9dee412417f833520b5281e274838f2842281a9f8c5770cbd281e9f88a07254550a61159258950f2cbc38044e9871e5084274863f150e504aa13ced905da3b52543ca8708dd509683e8f4d05f6444a543c6450c7e0b8c3f088111aca10dc19a8383282a50943a58341067616345438acd21ca0ec484f4acd85c60f847a482f705de4574a079078950f2b341f08f491f262a1c8ac4acd9e223e148748a87959a04945434acd81b2034c566542587b6100c1ef8a851706035c78954238612411a951cd650b8e1f844088e3b036e1ff48f392a2a8431f8440883f3283f0cd423744e9871e38ec5118a21283e49cc274541f9c762e2c17187e1102232cc201846f066a0e0c56380d3282a3c44a0ec3e11e9150566b285cd0b8e1f8471d865301ee1914a0a81b6910322044414b95972a034c568541b869a0862a07c7110d7a07f48ff53ff8b8e1f8432193ff23cf190c3cf91e723154ffea07802327fd47068e081fa945b208c516540f8c861f84933879f281e1fdaa0cc293206541be15a825e9e77506483782f105de3cea837d06f05ee3bc2a0cd0e120860c247865417803e0672921c28324854ffe2e381fd280e499c00e93fea82b463c9ee80f0a827208c65854119e6a1f2479c540f8b8e16cc8c586bb280d5036638882318dd502e4fc882313f9502690d80f1254e07c2a03c025004e499aa02c6bd04c1500e024819c83fb004c00a926683eb07d430481fca8031b543df53ff832a00a423e85b0a7fb204440987b923214fee02693f9817203ca9fbc0bd01e516d602785b4a7eb013c02985b0979f2f3c49253f399ba15ec66653f18492091c1f98a048c17221c48288850c9a040c25088670c1614d29f7c74b23694d2644180d50c724d229f3c5f30c76)) (q (ReplayFast.packedGroup 6 0x52a623f85990bb9529e07180e90051529636386b1288d205619d83371029528e198832f07793cce79985a11d9506060d5818083ab17042e781d4a943092412283baa93f17342cd83a50775446e888911b0b423eda5f7c41517dd527626f84d929371ad4656547b80ca01040534af58ad6159c2aa8af4937f164c31a88ec8e3726fc4e08028897f1c6c25f4119823246fa9dfc445277d4676222919c993b085410b861919394c2e2be930aa88b1f8440793d30b8e479a330c5c50cc125c631a897097df104c20b8bee8b5f18e42d7528d8be24a324a2c6b11289503638b947aa6ef0584a224a078aba281a64fc04328190e3e317838e992f0b9464b4c95993e32522cac63326ed05d62ca8174907b165441e45ad8d7e16b29e0c2af278151d636986c6a7e318f49f85407835a501a4b7c0bd12dd41be022906e8bcb17c42f252a784424a9a227c1b9089d094e11d8252a6bb1784317935c843b06b410e54298be651d29f1c5ff2851358e1128d62906718fc982454b8a96152425693e2843b087492044f38b2e20ca062c62b018a13ca7fdc1eb0caa1f9c322862a88b33fec22b84591fed526604f8588a92f15342c452b188fa120495854958be618ec8c55493890211fc2bf81170a8d521623e847f0d161a0c2fd858709ae136404f8700a86f18f433141c983921772736c2b504c5394e31487fc923b394ca42891d207a0a5c7365435a86e50d2a48c37b0e79523e1c48476a91b092ca1183072865522e1f5862aa91315942d154878f92413a9b8c7e70c552f3e21193708c6318c42a984e5179e432aa42ce531d06418414290a4a38318bc8e090caa9070adca2d547f83c6067aa3cd47910521a64a3f8a0aa90318142cc847f0f6606c42ee547f92422074513547d887a06da0cfc19f040551ee18a8736a8f3287c34c5477885a11c295bc8251046205c5368a49124310ec0db44f1817a2482086c10d09e2151a299c4a10c7217bc24281890b4a4adc48489010a6551d631d85b0a8e709d421f83bc8b5b16b424e53638de64d8a49cc5e7127151c636987190d311fa62fe87af0fd137262ff88a69b8312742924dbd9b8237246f082f91b7937261738dc89b8337d46e082ed1bb151be21688d8a8db057c053546b801a005c07a518d809a1aec8c654698a26487aa33c6c10ffd519626785269b9b040c5e64d89865e1b926b7cdcd1b0635bc1838d88a8c70d44162491b847a246aa30d22d04a94f060a993c0a8bf091c1708691005137261728dc8a8bb004c07c53ff80964ffaa2dc6b728b3012c1315457a8aa35e46c182f91add5156a2a8dc105fe3722a2ac2fb060a37d2a29c1e3255d514604d8232a89f1adc15c944d808a098aa16c2b3285937366e68309060a382aa25c89510920212a24c8491129511e34387369b9b37241858dcca88b0aec1c6544380d2510636f827ca87f194432784d30292163aa1ec4d3014d50ee1a1846ea8731b6413e543180d201941ad466d8cda0902a16c6d900d209f2a10c8f1253d50666e48df505023752a0ac12100b20212a08c3f51015502e916924ca813092413a8277282a1a540144be1883a106c20b8be0a7f32dcc4108b76a793016c88353b7875e09b29ccc0b705a14c6602d8270a547194432a80b925454bfe38782d0a54704f4856524d80be441a8a1c05f04d52f0e2108423178544fe02f826ea26b1b4c32886530e221d32883c6cd04dd437e05c811ca1bb017c365826ea19717849db50ad80ca0472497c92f06ed42ae01b824ea14f18143ec506d8c021814054492f925e0b42835c8eb1095295e52c8a57005141a62ed880d06a2203a82ac7810745410e020813d27f13a4635986d30e3a469c3ca8698940f15542ac8d3a940717dc321879b231527fe322931893fb133c35a80470939256e300895a93f3155c9cc49f78b4e471c1db45a38bc6168a4a1c6b1128527ce79290590612445a4efc77b249926c638b86bd06321cda4b7c317009603e2323c319280906de71d87e11aca1ed44b786470d0606dc3fe86a50c861e820dbc1b70c8a26c20dbc1b7136325bc32386910d0611bc1bd873689d313a4839903d051e3982274c4e905060a6c73644e99d220a1485841b78fc2194c4b78647090235942e6862b0d06204439a81b709d20fbca1041b78e6a25bc32380150d0606dc9ce8262836f1cd44b78647002a008c0db847101e2055c23741b792de191c6b28027036e1ed421b89b107463bc24d8c65312de191c2408d650b9a1f8431580270f6a10dc1d1896f0c8e38ec4ff8027004635942e383f31362208c4fd49b1a4b208940f8496f836e35942e387e104921a140098243048e1a4c4b789b113f2277c77889e70ffa1cdc4f985130cbd279e32186451959277e009802101ea27dc29087fc9363091c12180130042280c4d882e31aca1ee471d8385150e277a4b7c2470486091434281b71aca1ee42eb85c71c7625bc4fc8389064a11cc116815102b2136437f82c12086394c4f3882313c527e64fc93c91c7627f40db8d650f722a1c60d86eb208527e6123824907e61a4c12180250026008434281b71aca17342ed87e10ca63bc44fb87fd0e6e281c0ab940893ef004c010864501f125be6b287b91c7625bc9ce8a8693eb12c437f49f39c76502a4b7c24704920fcc12181b720aa27d44b7906d227244fc86f82ed07ba) (q (ReplayFast.packedGroup 6 0x568e113948eab43565c631881d18cd488e9118136a83711240f5931d236a176ca0d559fa4621fe498c8671048156768358486ab375314194825eab331e9c3d48ca8ab2f30cc40c8c2eab2b15745605593808a564635b8264ab1f16742cb819cab1b1e041d0558b83c606a420f8208ab13016401681210111561e350891b253b121c4f9c8e311351fae4f9929c818b03143f555858b6e16f42604db185124eda38fc71f05c136be6d78db10c55560e05880deaaeb415c839828d206927ceaba89f305f20bec7a849f3aaea3cbc18289f2aaeb0c1c18482fd1e494a7694e95751dde0c2c4f95575860255d294ed0631dfe0bfc84043c388aa0f0c8ca50c7920247ac8635283a53a4a0aac0c17903294e1e2728557020618e406a81df040214dc441888711ea21849c342cf8e1e0b3aabfc02d0d3a13fcaaec4bb090d348e08f955d0ae2348aa50c6430f3647ca645c18919154eee0c48898a6a720746984d1583621ecca50441d883a108c20a8d2c883b342420e8d149a1b1cfc6864bef920247ac9a9436f86de4eea3ced3630fb1124e3ce85f709252f865f78be0928b18044a2418183da06024b8c5e312e151ee09e947aa48f17bc92349f78c6e27da643c559190d50260bd94089d23091c748460b8ab6182a477c5e311dd25962f38964a5c3179c97045338aaa14ca635cc6b0fb155f61b68138aaf755240558002aaf31bc43e845bb8b76202a8e1c5c523852b764148adcaa3720a440e8ade8a6f040ca8d8536aaef55ac1fb5381888e4e02abac3031de931363d887d8954f2a9c03f8c4caae709e416255718de21f62ab7cc8f29a61ffa7c7c48108fa14aa760cec1025a3e3aab6caab00fe3142ab5c59d0b360e8aab4c6b7055a4952ab3c81d198534de40e8d36aacb46f41a0954aa96b13aca5a5563a37a32ea690c56d1a414bbe2b98836840f020c65b4205920247ac0818207040a16f49775509aa122cd2aa7c43f2a9e320aab0c5d9077904362be810caa1b012ca8653b38c064ecc0eb555f8afa05a29dec599277955762b6857315a9556e34186950f410e662cd87a083030e640c055598122473aaabc1170af25556275854890db21b4473550f89d6543c2a64495892a16c2aa9c35706ba09ec3a28698aaa343341798f22aa9f09ec1af554d91c624d29a9c10326a616f429c554b89d615d49bd53d3888e4f4aaa4c4332739551e19983f8a6b31394863c10326b13aae7559093050a431aaa2c7e129f134862ae8d20a4a7173c0d7925287eb0fd4104554386fa31a20ecc5c703b14c461339311005155060c485a6aa7f062465e553d802600940ca553ba31e03e2a89c4032a25347e2b685671a3d32b635d8cacaa731a041d2553785e23faaa9ac0310d520952a99c04f033954c646694f1234e1fda2d6c0510b5954be027825e97df10745f7552d85164f22a95c45708ba3fe2485d1eb121554a622c9012aa4f092412383f2aa4b3f8c6565523888e46d2a90c06f04f9547e35d86b9231554760248196aa37241c4458200a35f48bc29548cb834646bc10043e591960f92a8cc0650051545e0188254a6df4dbc29346078c0e07eaa8ac585109d544e31c80d903f553eea7d8204979f078c5e7551181a607ea8eec55123b9543e2e5862aa70b4e1446e43c387860f2c598491390c6244a67ec10319f9543618b94b8aa071aec24b549d894a15f4a4e54fd919a1bfa444c4a50af617ec44484d70d7e540c3ff485192662142948c563252123fe2b580d711fe53f2a7ac5fb29e9542e2e6880ca46b17cc91a48ff826e218c47f55098792328aa83c7e707f246ec16f8736aa0b216c09c54ed90b604da9ead2ad29d922262bd84a50bf622249ea55038d761ac426b550185b61c8aa7fc6cf108953f62b580d70e521412a7dd1ed026d53de32694f6a9f31eec40654f789ca040c2ab931b040216e44768882a9eb15ec32f54f3813e53c635886fe905f246c02d882ea9df15f48dc54ed8ffa1fec3cb919ea9d7012ca5b54af848652baa74c7db04f91efe34586950f7e52a2a73c6830d161bfaa72cc7d0dfd1a16342868d0e01538e1de83b50f6e0e9253ecb21010229f2a70c38508ed4d7e029935ea9bf3f8c24b54dd919a2a1aa6dc67f0d0e1c02a6cc04f04c9535e35c940ca9ab134c38254d3809e52eaa68c17b0749533e3de87b7233d1a4e34286930e6d254e2668953093538ce3408e32a99b1c5c17045078486091c19245038a06181c28354cba996108c20f8d06a99734742128cee9ccb1bac73252e389964b8aa64c6c31001531e5a183c91951531635e82648953171c2e483b8812712a404984dca98701940515011a9864042a2cc6c1063a5162a61cfa70382393a0dac3b5077a06d41d254c18d7e013465654bf83464e52a5ec7bb1025170e2e1862aa9771af48ff54b9817a03d2a5bc6c104c952d6256854ca9671f843fe54b18e4a168aa57c247064d2b4e56981031a2952b620881b6a6a313749a884da821b129408654ab855e4e4e03480a699e715242a684a50b2117d633f9392891f17d42474bef883210546794be197c22fbc5fd53d58bf615ec63a531b89ca040c100931b0a690dae1b8836b183545062fd857b094a135c26f804727a93e1e8318c9721ad3dfe7cd8f7f05da3e1a870d0e121ea45041ef915ca1c352ac87683db21c152ae1f083dd2275) (ReplayFast.packedGroup 6 0x4e0ab1bc4bb00661ca4ac352eb8096097e171825e8f2300f43c8484b8e4a212c975494d807a2532b19c2e324bd588e421808aab3f05ccacf53198d6e4ea2837c2e320dd064645e803d0b42064292ac2bb099e570a803c0a51f4f005c0784f9f8082570c0784ed78c8a1492475c8e9112a095242ec2b124a90f9e05c83e690970b8c9128c8f0d8232349d4827f0056014c022885d2c4658e4aef82a910963fcc7d390232c6640ac8088fe5047e02cc23c86cb00b6022c4219231105a4c640b983a9243a401a425c2f71f3e3fb47f88fe91fba12ecabf81c100b623ac425808a90bb09fc1718ec510ba3b947708e1d2bbe0aa43538ee31dae3b7425d805b0382022c42288e30e52121ab15d62b1dbe3b6417a8ee4a4a73f3c7ed82f51fa948e619f922a8f1b1ab425d829f24a6224c44b9239122e1e3433886eeac4b5894a9bc3072a6d58967f982ed20355886b1796212c4a0b8cb1b906f2c73393c17b8e44ac6f0b8cb1286bd1cda588472282f31c9158d617182609cdb01147365621ac4258beb178fcf060a3faab17c2f305de3f52b10c2e32c56534cb1082f300f23e8cb1781d317594e8e37793a301155886b1582e329a658bc7f580791f3e074c0f981c12c412eb60e08a7994f2035c06c8a7094f329e40698b0495e32bc406980d7175958ce81584bb204558c67f882f3203158be7f482f3201158aeb158ff305e6406ab15c30b05ee3faab12c86d2c565892578caf101b22a42b16d62d1db20b9476a562d85f60ba47e7562bac4e0bfcb14c2e91fd5589e76f82e71db158964368fe71db60bcc7fc486d85c603da0c8c86d0321588eb11830305ee3f9ab11cff305d2400ab10ca7101ae2c1242ecedb1dca0bac76c46078206077c0698369026e216c42e90c710f2181aa39c0a105854f0e0d89472a62b17ec2bd93c326f516d63009314889f014c2da4419889e18a416540ad88320f04056561f8c6e062420a8401113158760d985dcac0b1ecc30296052015239e3d792930fc24da43c987d90ffa1c449b1420983521eac2128208907b12842ad85388cf311e4355848711c2239c91c878d0cf21dec41e882cac37191439a93448b4b06242d256198f3617dc949561788224c763d7931ca61f08b48ec43ef87de4c3ab0ac7e71ff610bcabb56138c6e5502b08c1890bce27da4fcc0d51202216c4fc5241844a49042e49608ac1f0104052801701e5583631e85770a4d582e31b818903ed496e3d7925aac13089492c53798c8618aa0c9c5ff0c7e197c3cd8a03127a064c94c82d30f624b8c35a851326f1581e11488d48ccf08a433352a58f621eb48cf436586ca4a92b02c7d50f321c0ab01c3f307f258060f690549b93087c6e455ff920221daafec2291b9157ee45f9292a77f044c9df487383be21caafcc64526db1cd49b653fb8a2a4feaa6cc6c129b157de124824507695576350955ca50707ac3f6844907f10016366870f000919be918921323de19bc48f50f78ba217142ec85cb18fa0aec2648702a07743dc81d82931d5543de125829f1d5514d627292830a6939de87b84bb1ced461e0199186abeb55ac31551cd81424732af9cc9b064a31a2af8d1f90e2e0f1c1704cf18832105467855ef8492091c1fe55ed8b360e92104c60b04110dae1b58c6906ce0db454f493b9db6048472340e1927603824a8c1af12a14bce9798fd0aa2f0bdc82052f39fce0bbc76d52538d5a545a809c245048e0d6a48ac1ab24a521d631f865e90df128432485ef0b26062431b92e103861e244378875122a23cc3d192f3253d11862309012abd357a4af5d19722d21d3c8b555e9a2da45c43b29174992f57a464c8c97219d57a682c908105d6411aaf3c5f70c86572aaeec7c92bb9579614d828f206d578e369871128f1578685c828320f953763f094dcabbf0adc90a55dd8f8a45ca477c565090a23ba6afc4a10ab6040c6af490b8b6e242c43b55db84364ad22a1c6050f5e06b432a821f24e2184c30b86190bba4d9c2a18210abb3087c333554d805e1a7c25d85a10912553437755d7abae4254353908cabaf1abc354917cabab1ecc1dc4431886206da8d5c8c72356010c0ce55d395ca0feaae8c22511a9573e0ce81d6ab9b07ac22291baa69f1ebc9a7922aab971fec16987d50daa4ab2a95c5cf0b82075aa94c6b105a503be07380ef005149fe109927f04311166a9484592a564022572c42d05c1127e24f891e954f1ebc40947918d561e4253eca7d154e020c03e8ae494fb29f45a955c98d6a12729ccc70d2731571e27c84b7090d199e2ff8666a4770b8c39b47918b42253491d87909a6f1a1c3814d359a6e209441188171a6901ce0bf827d00e61772a05d40b04a957162a6858aab87005c00780a6ab833fe41408fe0a867005c00780a2a847508ca19830b05ea3bb2adfd5bf007600fc7df55bf9f5e00f483d55bd82a601048e955bb8d5a00ec12a54498066512404455b9816e49940838859115956de3518254ab3f0eb4acf55b585060952002c26f000a0b42ad9d3fb20861362ad8c629043107161e081c4a5cb161c97254ed845249c2931c5ef24c52fbe0818bef29d94d661159270920324048f581df26b156bead593510b2156b625384dcab5718042fe8590ab5313bc2a64d379a6e207c4148d549a6f34dc69955a7902e30caad2c243048a0af2a24d44904a5))))) (q (q (q (ReplayFast.packedGroup 6 0x282c402886f09ca13d400a967f004e065c32783d90c92008c2c9863511aa089411689ad01e625ac0f081890aae03541db8ed110ee196c46d87dd2c9d21be2fe9609132520161b7807b141659fc4828805134221bc4c9490593aa2964437c225268d201650a807b06de282cb3f8805002a009c0cb864f07b212042cc80230d160074437863d23664764052822503e226b44b5964f13a206243f0807f2c8a277439f8e4290df17f4b0489d28f6f21bc52045538446235203dc36f142a11f403d8a030c7e20cc2a78553133a29143db898125ca26e42998a408f6f11f45018a450c6a068c27281e3082a14dc3ee87df0e724d9c527455391aa18fc23e8a0303c607fc32783d9045a593c3ee87e10aa61edc38d8ac30c7210523dbc4e503c6192431a89bf082a220c99d898e8aa713940f18649134a259c4d589bf11062f3a273c9c714d614cc52a4415834653da03dc36f11aa20cc03d81c30b0a25e20e1ca43045a261203dc8330a9e18fc23e8a0303c607fc32787c107b228543248015004e008c00e84151342295c0d185930bce4e54b2789bd110622143ee863709ee06248e5920b11da169463f81c309ce00cc03d4415a3661054419854f0c7e193c0f181a3272a2214905810303fe0f64b2787dd0fc214e44e3968b0f6e295229cc88b12c2221c482873f084616ec29c4415a366040c419854f0c7e07fc32783d9133e1284b2787e113561cfc9e28bce86df154c4cb836f2ce2193c4d383d9290218fcb2787e1103e28ca1b7ca150aa6269c4ec96712d1a0ea432781e308aa0f64b47863f1066581cb27854f23321f84443845310c2193c1ec863f2c9e1f8400e8023023a105450a881f14c2271c4c791b30802040c1ba860714aa0dbc7c6805d06f227aab47c1e307b2207c27286492332220c327863f2c9e1f743f089bf2d155a361d485fd0c9e42c43d7881f1355269e41485532d1a269c40f94a913555a3634886950d2e1a2c34194792d13087c46a49d990520f644ec864f0c7e593c3f09683903e2772b40ca0313a9154e34a86970d061a44345855328f206fcb3f968d2d02195c40f94a9138e5a0cb445681903e29aca54c7af2d0252a2b46c65703420694a5487af103e5a222a9c81f07b2154cb38864f0c7e593c3f0968b2c3e271a753c68328f1154e50a881f08fa27743f08a030ca627541ec89ad2c9e3a9c31f864510f227644e989250aa55a2e23e8a0314d55a1623e9684ad1329b451981b92cf55a1e39f8fa8ad0b280c533471b88fa00540138023003a280c38d568387825962b40ce3b041e2352b3fc47d002a009cb3ec195285159ee3d994a8acf31f9c9dec65503d64ef2b3bc7e708fa005434a80270d061fec0ca94290f4159d66b196258fc2593aa54c64f0bfa52a2ac9c2b92b25494eb129252ace71ecc32a81b9295159c634a86970d061a449a4c68b28f1488e0ef9349271519669118658acd7100ca884e538c32394a5e9cbd30ff944be0d1966a95e703640698af29e8f3d1c3e48f6ca21f056407b510da21e1f0c3e2910d20e60bec7a0510fa21e44bc3e4907705f63d1a897d09b05f63db2887d12f0f92443ab37c929145d076e3c0958d240606d401381daac630d2423746798e1e1d0203dc07b0cf157feb188ee28b5f236c43b85aeaa63048c70e483f847a1b3441f53cda79a099299ace59051640da8eec90523b94cbe06a85a2a6371f84a985263850644324fcd2290ff91ede0c4924487371edc1cd83b88b7b155c4fc453582060dd49c385bd0a69467647c850498e706b48ce4c6f83464e1a02ec05d18de205c63945ed80fe17b40d1932f0f92498a96fc63f29d947263cd8a0305a6132c8e44c6983721ecc96f405d80ba31c2306c4a10e7e040c9e293948a8301fc081932f0a821b9c3ec87a30c16219c3069394900b18fc98745b98c72077c32584e50aae4c6c9ca85370b72220c40288ec93db077caff83b680bb27b440f805d18d149162f79244a4c7040c2ad84a103464cd4931566d8c7a4d62b2ac57f0ccd31be6379654a7eb4fd4646566b8bde01fc9974c6f900627b46375669848a090c15f48818c7203540ef88812331599e10b8465277531be4128c7093db27b463744bf8bc612142a884a1097d59961e091929227062403f8971122628ba02ecc6f08aa23549f185d300b9598e2b9838eacbb1a4464556478c2a18943fe5581870611da9e7c4d30b21442e242910a8ba7190c2cb8a030f3624f4169884d08fa1ad4028953d0ba61ec43d695810d324ab4b234c6facba4f3c63752118fc64844719532180864c82b30c42b08e1597e359928aacbb31bc4149654acb70f040d296599d4e595e751925caabb00ccaae5655924231a2b29c7af255559460ca85b0a163007401381bd29514286858829921414ebeaf28e66a5171ebc55393af101d322e34a9478842f077c2f38c8a842b085c10a85db0c524a2ab27c023004e07c49de564d8f123a3a477c63511dd592ea0292250d494e169c2846aa5a708b4969564980fa232e0f188caa77718dc9dd486f80fe21ba4f8c5ed0c15154e2a991da93db27c44f68b2b18e5591e91487f6aa6f017c8f7810510b22282971c51525c5212ea9b884b0e4a494ab22c62b0fc24742b21c6b5267159060e0802f011558fe0ad851501ed58f6918891aa6330b8c98c563b82a603dab1cc04102a6) (ReplayFast.packedGroup 6 0x287c52a820887c7176c9914369841219540e187c1035a10f41b483e30bfe110c3df43e386d2082421e821d18f2070c5188a4886d3082421e821d035a31e450a84492bb621a49868989149203f41f189fb06d21fb49de862d090216647fd8a5d09ca23fa21ec20918f201ec51e85ff043e229c03d8a3f038610f440d8a34887b19542ff821f0f8210f430c93588a6f11240f592ab0bb649fa104c209139e139e41281c287fb4f8cb3f420980f627340e18431102e27720e1c1c307fa59c45118209135a01ec4e68b2913ba285400a8691004e1a2c00e874d0e7e139c31e91b3261e4d644e880a512d6264cb3f819700fe27540c48e4289cf274c4d688d527c618fc76891f310de08b44c981dd0f1258444b5420987fa01ec0e189cd139e3944b4141c389ce25f40e182091ca2293a104c1c312fa59c45118b29138e23549f1863f23e65a2c11689ab0f1213dc4c741c3ace218fc2738a0b144659c42fe8a15261e4d6432f967f0a9e070c4e08ac3134a077c0d18209236618345284209938216e452c41c3944659c42fe865f0a9e4d649878a15038626444b48103041226f439f8a1509ca068cb38897d0a6e0774768420992d2264400e83fd004604744019671142a0054348868b23661d344dd80a50e7e01fc71e41c3802a59c45119359004e59fc0cb801d261e4764401897d09ce2854348868b0412259c0c48611038646cc39f874d014a260c721808312da201e1bf93b88c234c3c9ac89670312179c0d1863703be164c32484e511f2220c9c6938b12f618443c495411212201c46d48f9a3964ed42d342098c6e0054b388a2326b2009cb3f81970bfa197c2a7801d07fa008c987811d12fa2854104899909ca240406a88f90a0a1c949a2499993424ed427b4209942a040c0ef88032ce2288c348868b23661d34513899f0c1a178c10481a12cf62662513c10303121cfc7b9497d89ce288cb3885fd0c9e0ff403d8a15146a26dc0ef93e3133659fc51d85e70c6e062431f930f2c9e197c4be87dd0a9e105463f8a39236628da273c07b144e207c2739341147d139e40f8a232ce2193c513948108aa0ff450a8e511f1a139c53085851065139e4d588330b0e59fc2734f8d845e2352768c64f0902166431f93709ca3594c5114a27ace20ff45118a271ca201ec40f8a3e9ca317f432787af1f1a42c2513ca232ca6207c5134607880a181a639c81f138d29be21287ab28224e321fecc7907fa287a534c84b20050ff651183fd00f652a440f8a3f14ab18fcb3c43fd94aa288cb3885fd2c120ff23dbc1891d890ff603d8a3507fa31cc4ce8a15002a1a44013868b137259fc52281970312111498e8a4f0e9a5a1a1fec981142a157c2fe9673145601ec51a8015004e008c10f899d2cfe065c4dc81a5148a06243db91b301e6290c06a83fd1da11ede4ce89810bfa1eda52aca2314aa235452a807b18f24efc51e4a55844659c2529c43b154d276e208938a93531bb494f498d831207121fec65b2cf10f8e3f6844903d61a5401382d7267e0e8c1fe407b8d221a5434b868b0d0651e450a807b14aa0f8c4c689db28fa29bc39f86910d161d349f19609044a17eca738a5325f229a423e8015003a409481684850976297c7288eb70149263603d8a55138a1a4434a86970d161a0ca3c8023004e07fc1ec81f107c601ec52a8a15002a12042cc868b0c9e4f8cb3f863f21b226a453481972c8a29bc0c4873f26763ea429c822d131935f631991c49ac3194c6b04c798cae59c252ac3e300f6285495b93e307b2205c52a90d9138d2956b3f881707b2005401381970c7e43644d58a6b031231e499694e714aa1ba47d24c79831217c41ec90d90c7e193c112822d1afa263c27b89c30f8a31e286cc63f0c9e59d2869c5c9254d35f6b1289dc9ac351f4b12443d9ac210f4a034d619ac235f279fd0ef21b20be48294f35a1d2434c17c904c9463206c536421b843606b45184d6788fa005401386432ca128c6228929687c759c403d83e31ace489c412864f07b211f400a8027138a26a431f87e12c9e0b2c51883c1034a5964b3e8a689afb06b43df4d6787c601ec6b3881f14dd359e41283e294af088c75b4a338be20f34b2443e380f6292c1ec86910d2a1a5c345868307c651e440b864f149e16fe31f962487c70f8c4c0807b14961a4434a86970d161a0c08985bf28f2088c64e45bf88a227622d7d429191e52521f1c07b14960f6450a8015003a047c2af8a330ca6295c913899d0be218fc3f0964f059628ac3d481a507c646cca738a41014a01fc3748d670b7d0f8e525899d0fc2194c1ec863f2c9e0b2c51583c9004e1a541d389b90902166431581dd023e192400a8023148603cc27280d51e6a35f41f18edd041a3cfa1f1c63907c60f6c2d7522787b23e36329863f0fc24a14b274a5780f64adc5254a3380f6292c4ecc817149d14e608187df0abe14e24e1c1e3297d085621e8221022608524dfc221087211d24d3ca030339265e02e8985a91a508a482d36b271521be23e9680900b026c913471b8e36270c31b968480f701ecb38471b8c6618bc38d436f867e203a03dc36f142a01ec402886f2c0e2602437c86f2d12273a437c64f290228ac1ec81ff0206562c31f88332c9e153c3ee87e10a72293a402d3e300f717f41b7807b141659fc402960913a9201650a807b06de)) (q (ReplayFast.packedGroup 6 0x1e3425880a5037e0f5a3c6c41d1bae0a546ef82f90d46094444a88e9000e3744122859b0b321d6c4a68def1be21b7c9d045ad9bd610746eb82951bbe0be4125859700f20b1c60d85ad064a12ec8c68de48d5b1f1c3c644578c42184c3fe441d800e374431186210c3e172c2e685cf0676205419c83371bde15346c78de304320fe420e83830d5a277422b8bfa93bb202456946ad8c4618840038dd1066e0fe46f18ddf0b3616741ed83a51bb5115e0038dd1067637bc19b88091bc510766ef80071ba20cdc6f184570c4618841fc85cf067208646c785cb0c3e0cec2a68def0b9a2054356841d1012301a20ec41d0846369429881031bce058c56f46ad9a1a3422334cde308ae17342e78ddb07720f6c1d58cea8b5b00c414a824f112a21240038dd10eb612646f783531b1d126602c8127011109a60238597093a1aec134440f897631421ebc7c908d20f5a134c7671bd90906024958e800f001c14185970482225442482690d5e1aa435686a31bca37b46f88deb231a27f46b98d59006e016c3388089010a12c40e085ad1b2d09a60038a3b067a0a0c1208895109212646f2803f081e35cc33483ad1bb6092451d8a3f1ab2016c4ee80b9000e166c1d4859d074e377c134824b0b9e17046eb82bd08c60be451b8c1b064e146c07980491b2e075c21681c1163d28ee1208669075a376c2cd83a90b3a0e9c6ef83d91126234451d8dd708c60be42044a3b8506090424c8de5007e363ca058def067e001a334c241111a48c400382830cd128de6ac8de50b9617046f384d9096e04cc55049dd823e050c04484b71bcd19a6136826b0d9a017c6f783551b1d103e14186691bbe0c1444b8d9703e6119420748978086563a3fcc1f316f519a612084991bca00fc44a8849000e0a0c2cb8d5900b619c451b80851b2e06fc0cc4499912a212424c8d730ff2165c33488971ab227f426693071bd6144c3b18dec912f00dc00382830b2e167402d8671146e02146cb81bf032d19c609086708ff3001c141804700a235646cb805b038228dc4e08671825a363c19e8dd68cd312646b980370506379c334804700a235646cb805b025e28da334cde71ae6225442486690ede37aa334c59713fa57246ac84b100b6277224cc897122e225442482830b2e013424c8de70cd237ac4fe95c91ab212c4018805b01161ea40df8a3b1b2d1266026859725c614546f594c109321b2c6f884b10f8e1bba334c597231a1d946f6424184820a0c2cb8670800f0a0c2cb80071136223c33486718d5e1aa46f28ded231a35cc85583051bbd19a6003889b111e0906ada802b006200ec6ac8d97147a3692003cde3075e0a0c2cb80070ff2223412092dd04e237ac33495b5007e00c46f289fd1ab1090614185970002016cada95b71ab21abc6f589fd1bc9001e6f183af050609b46f183af050619c45228ddb0482001c1354a458b9a173c13483bd2ad528fe02085990b3a02e4a8c4a3d8b2e16740e6819694030eb45004a3b8b2e1674a8e4a399b3a07046ad45c38b82170a51bc28500620704a2595b4946b14c4518d24d114221640834a2b85ce3d42514ca2914563c2c17a8f2494570c2c17b90ce94533cbc86b82f3222d289e51382fb06060ba48284a27944e3bfc1728f1a944f0bac17e8eec942b178c93749fb93f615ac2b38ae693f72b842b98d3a93e3082411a492d8e1e4f2449682d087db0fb4a4549dd825e02224eccf5321060c248ba49d59e663ca24e9d62d25e527464e8912d0ec644c24e8c7510eae44aa4e7c4bb1d5910f61b6843c891312ec24449cd8fda4f4a4e3c0332b0d263e250898e8c5b00fc31649c1805a50524ddc4311ac112fe31a84be8b4b179c2d249b78d4e571a230c46708c1260e2ce898292fb1abc4be49ad85d64e624d5c079230d26960a193fa9343179cb09494d8d5625324cfd49300f5266e18e94828c830c8c9ff44938c82124a4ccd2b100f5264e809954e911318fc44448ff86da23fa4c7c5e3190d2626328950e9307173ca4f40b58c6a02d24bec03f091525ee3d886d9214d2416319890492db1d14391496ba33e533c4b3c27b077923e6202951091b701049c1486f968606245c648698fd6206e196805c8f7f010405e815501e11ea60e0808a8c5b1abc8d182528c2301348c6852127c24e422f2d0730f8641da24ac641092916fe2f285bf2aea0a2414890608bcb17948508295053a42922f2d03520660a8c81e45bf85020a1c93145b98372538a273d5150c7a4afc6e041f78d024b1a0c5c09b1071034631b80d1031607da23ac42d08e90f2e7668ecb05f23b1a104c63f0387199443a85ff045d01ee1e582090c7e01ec0e192710c7e1f04b3b4443879249da1b4c5c724550826273844306d201ec10481c3142a29244ec89b91da207743e08649080e28ac3d481a90b72260496f94852cfe26745208a450bca12842c991f1267916e69ca9387148646cc4f88a408887208c0e143698386208c1b4443d81a604da1b4c07b08621f9c104836914da18fc9f1822d138e1fecb3f89ab131e1e2427b8a6a86d3205c0e1407b841207fc0e1807b06d228d463c8a3d0c9e206c2df8a3e87974adc0e1436983864adc03d81c321b2110a104c1c300f6082463c8369087a28f41e58443902e28fa1e5c9b71336358c51a83cb2cfe1f841658a3b145259348c9443d98f2) (q (ReplayFast.packedGroup 6 0x35c5c14d099a12384c18495169c273bbc1788f0a9be31f8c96b871e9bdf206465947db8fb631f42df4ded803e00440784deb903a2e226f3c81d17b53796007941687cb078c1f293549bc725843af880a9bbf1b049d44ddd855a48522b0c4850ac24d726edc817177902d627280b49baf0d8c09981271d8137468159023096a40a26e0c2d700b936ee3a387b927010da61b492589b4b402472482a72031367e0d185eb12092f1603f8bc49b2f2ab440e8aa89b1f1d3c7714d7383d60fe26b1c81d1559358640b8aac8c5330cc40e8c2e8ad318a430c85689ab315cc2b38aa298cf013ca68868104c9318e6ac8c63103a06dc6334d59836e565a085c67d0d0e042a0d7c1af2ab10fd62a285470e7203f41fa880a8f070e84ac687832531351e06983649a77075c0e981ad046934362fe93f09a13289c83190d705de3cba678cb8b080232ca5f6ccf117da104c5fc4a07940e34aa07dd18f01f503162e680c499d74d8c1694c9fa92a390491a4c878d460a7c8c44c7f85de0bcc6e24c798cfa511a417c293105d317e3c987868a531914294482f805a20ba61ac5f70939306e35b82b70e051c0635b82b70e01301e322852697f7180426c4bc78ffa19140794ad380f64f643a64ab79d2a39cc1f08e8894db0914123835894d72c3c9aa8b3094bb003498f49dd93ba399a4a0c00f1281296616480cd05de550caf94a558022029a528c1211ccd27764ee90ba94931a6413d81b4948b49cc89c4213835a087c1094325864a28f664d805c821f1af40874a3b864e325c02e4a379cfa0a4c88a49dd853e40da4e3c59d2bd9260e04d8381058d25363029250916b13349834897986a31742128bc6905b367c70b85a11c25205631087fc8ff30c6402e47a9848e166c2cc87170d7a1a62339c28d21b919c602f823d246220b4339913e89bf165c2e585c1195a540c02384de8cd31b3413644638c42542a207c6c1070f1f643d041d58c42184c3fd4007800e36ec2cb859d2a66377c2ce859b0c42188c1c383fb07460fe4215840f1ae607546eb8ddd08c6365c0f98b7e881f07546eb80071b762ac46f68671000e36ec02581d51bae377423185970b3a35641dd819b1b2e070459a43bb8b2e16742e785c12b9d0e1e2cd859d074a103c3348d7303aa001c6dd85cd0b9e0eec1c38d59008a0aacacd4669800e36ec2e685cf00960eec33482ad2b21103e2078d73000e36ec34fcab108ad19a60ea8dd7000e36ec55886691bd919c6ac986698ece37aa207c59b0b3a0e946ed81d5000e36ec06683871ab20114acd82ab1ba237741d68ddf112e1fe46cb438780f2377c0038dbb0b9e17046ee840f04e3165c2ce953283ab001c6dd859b0b3a07546ac8271063a35cc6ef869f05520e141c38dd11bba1ea41d289831bb619a41d68671156d1ea60ea8d59000e36ec34f82a91ba2016c15b8deb04e209fc18e8d73005a0c7c6f686230c42166c2cb859d07f20fec33883a307524b7444d88a111c62124abf80891bca12c490c469f800e36ec138831f0c42184c3ff8ddd03aa35640038dbb04e20c746b98ddf0b9e1704a6c840f9b2e075c0f981c115fd09c60038dbb081e48940ea8d59000e36ec2078c8f1b2e00bc13f82a9056e37446ee8deb00b61b2c34f8de509761ea4421923104e20ea41d6921d1bb51a7e003925f1b75103e0ea80071b7617342e08df10d3e103c15b8ddd1bd61f5c3e394c91bd635642e585c11bca137425d8cca881f001c6dd804f1be235642e585cd0b8248041318de51bba1adc6f587d709ba1f1c153840e8d3f37740ea8d591b2e00bc0038dbb0b2e173c2e081c103ae205413f82a9056e37446f5805b0d961a7c3e3954d1bca486425893a2902b07546ac81c1000e36ec310861f0b2e172c2e692011bca1684590828f1ba20ce419d88151bde15345af873f16b507560038dbb0486187c2cb85cd0c26170415a8ddd03aa28fc6b9894d1b2e22d4736944f24021af43608deb0fae37942958ded1be21f1c2d084ff1a8d22d60038dbb008a0ad4a5b8007116a36ea4a6c0071b76075403282b5028e327c6d241d5800e36ec15a81d52a5e001c6dd82b503aa536445ac6210c260c7c3ff41d5800e36ec02282b503aa0c7ca5b878d8c42184c3ff41d59b2e363c6ee80071b76011415a82430c46187c2cc85970b3a172c2e685cf0b8239b4a2792010d8237ac6f28df10fae16843e38c5f05223744034833b0f1a00a42a681d5066e032c6a5815104322b0c0818c149127184c2e0865e8b5b1b4c2d6478d8b32167412280690052188c30f93c10146051c065441d850a502a1ebc4bb138d09a60b1865e81bf055c11c40079bba001c6e88ddf083a375c23182f9052a037c134888f116a0f5c1bb45ad8b361664358939e87af375c1eb8d8f06a61d7c6f743d7823e048c093812b1ae635646f3804100d20acca1e4269883a375c14a8ddf05f2093c12882690d5237b206fc41d1bae377c17c824b01be0c9c02e40df84d2037c6d242698b2e00fc01b8de5231a35ca06fc0071ba216b46ac8069083a375c14a8ddf05f237ac3518251112a214c12285990b2e16741eb804704d21334656918d0052379c27a8d73015e04c406f43d78b5a356420e8dd71bbe0be46f5824b1bca0f5c192805c87af001c6e88069083a375c14a8ddf05f21a8c1288893119201040a88a3d1b2e) (ReplayFast.packedGroup 6 0x248453287df082a2f62531c201199e108431f822d261e24846718a632676220c43c83f51ca1299e112843902363272532cc6f182d298e40b8c149387077c0f08bf4920f573402e4421884210c47764903846251da2f5c42d24911126679858c884310849378bb48843337c210844928fa495a224ccdf08422d1c1008ccf17ea159c40e91d91b3d108666f842112424892210ccdf2376337c2f58201199e489c5ec84490822108420f81b71a05232e30a85df8c4a1fea224cbd90346159c48243f583c2544a100ced1040259b466f42018402298c327863d23663adc9a386630cca2b0c2e0854f0aee177c1fa890700fe11249a2961b0a36142402e80d31dbe3874055847108ee0fb415a942687eb298c8d98201268e3adc561863d0cca15dc2ef854f07ea11222efc9210f4d11265db8ba1102e1ba45dc947d17610fd6531863d040219942bb86630bbe3adc561934723660fd4490844919c6205c6a08d4b00fe1cfc41e80fd0a8310e464e4449a68e232a1fac20114c63adc561863d0cca15dc9a391b307ea24842248d171a96354c29c89c287eb343c4818d3c84030fd41008a650a82343448345419da2299c2a04a6584020fd403d85410c7a46cc116822517422d4c69e8ac31812040c981888710c2241c982854f087a28ceb0d805c920f46cc6a088170862350a2a0ced107ea080469f89071a9e180453286450fce4d148f98f3b0e5a1e4ca3c91fd2ae108061fa854104022f3c1128d0d14652f3e100854109d60fd47688c1303d610bc3f392632c2908062a084eb07ea298c31e822d1a1a4fc456185c50b8e475c49880fd0f4e068c03f87e72c36170c02e81dd0402221c43085712af9241e21888171aa11506531822517b2298c31e8907260a153c2fe822d1586150459e490794c608941fa89071467305421892a6920f0fd448384310f4d241e531822d15860fd40d1843108922edc6a58d530ab2077c3064449889235321faca63236608b41128ac307ea2e846878b531812240c69e8d0d1a82205c4908d429207040c4e1855f110e14e44308d43087a193693b805c87eb298c112822d236619342bb84eb1a1a4fc42e285df23ae03f449087a707ea232e9538c148f4f32045ae43f5958601fc0d188cb0f4e0fd440b8d1687eb078c3ef842307e91e9e561807f0f4e1eac68085712af5232e68c8d53119628cc1e48be91a05193653182250c8a241c982854f17b208b456189030c9a2d1c5af8b5b134714e45e7464d8bfa150666b81a30bde19342508540920701ec1168ac31656240c4d1490794c608b4561822525622d7460a8d4b0ae217bc03f8103120e44ba958ca63045a2b0c11289211902353422492a7902e305a6a6c8171a994a7e08184a10ab64e22531ced119bd241e3ab883c920701ec3d785fd0fb21b9c8978a63165520f62b884a1107a240c48388f110c613043b8813897d355246304929925204ea210c42108462fa25d8cb0716d62e848978bb0a4df248493752978c2e1894293518b83c259aa768d18b12423b4293bc6450e6a52ca698c6b70d821f5a410c8211a6149c62a6807aa4df20745dc5263a4f60fe4199846ea4af207468c5227903a10dc6715225903a2d7a90ec5d926194766a568d18a38b506c941482190424d4a8ddd47d1da134c64148d30a347034c0fa518b905232f26a3c9211a3124ae5af8431168d17b649588631a8d0b5e16b842d27ca0fcc3f387fb2c0246ea1f1c3e324ad11262ad85ec818b07ac32a8449264603148da51878362528a102c103040a541289fd13f230e41fc1858efca30f0c1c1848f4ea27f3da484b830522dd26a62f780831351063e1238249031d44c630080a4a1e350a486cc515259d435e55890d702d20114acd50d784862ac40478168a1570114a6250a5809656422b0cb7f166a32e465f8cb7197a06242b050a1850e42ba809d53f16693fce45f86a48223044427590729e5f3cbca014f359e6a404c1768ff2a027404c83e49d7a996275a83bd4bb191a1a92839c00d002e03e2831cecb1c4a07047915051a1aa3cb41799114a083444479482f321a140f60a6835aa06b0ba417f90eaa05b0ab436c9520a04b19bc45950139e6a0b9c82f4ff3a1d20b948894fa99f4a3ea417682f91fcd3ea67e882e71f9d3e967ea8feb05ca3fe27c6c47f0902151403d4f8782b211da64cc05d192f325c64c8f8705ce0c048284f87a0c60bd48204c99992e32641838f86945328a402e4f73817a236438f87fc9e6702f41704f1f869611ba4edc1a31342242423791eb13b5285631a8a149e3700fc6f0c6af281537666ec907121c60b948844dd99bb2433417c90449bb30bb417390569b07190c3f187970ff535e60ef81a32cae582a6bac02128b932466488d751eaa0ba48784d7585fe0b9c78f4a2b945637d46bc82f31bb128ae5158de105fe35d2515c2e905ce360a514ca291e663c6c1748a2a9e373ccc87682ff1e353cce180830305d63c42797c01f002203e2728d48f00b9073e2cb93788393073cac781c88bf317e47284effa3fa1f52281c563090a140a777d23127913bb666f8ed1903a338a684c84b1fe5289e5138d08903332946548819194d3b1e40e8cb49d5b0114a278c8d05a539463218e41a4be3902721d3a91bda54e2720d3f5231538f621193ba9bdf32d46f78cb09c2f1ecc94083bc9c27)))) (q (q (ReplayFast.packedGroup 6 0x193c31b805d01a607d40d8894d077210442d2818303ae32d403c8929231516963c486370fde21dc43d91eb121a169c2db938b17bd07ee942863f0c9e1f9c0fd961b268a1fec3c985a50362345421f948112d516965ef8ca9110233520fdc8330c9e047c22a805d01a607ec3d981b1087e224480583bd071a09ecb028581098a03dc6bb41fb80ba4a140fac637195207ec5ef40c591f2235440f811f08aa08bc06284052b9a1002062c81f11f218fc44c8947018a07d43d98cb503c216943c48939168516962fe87d483eb207c65440c590de2d0c06283c12cca069443885a50f12596443c848303ea033406a936d1a25251e437859f0332047c419805d0fde034c766887b01ee146c48686a5128e2d0a44cc86f023e115446a822f1066153cae6805d0fde21f4430843d01fa49ec6548b430312031475187ee8aa7207c67343b9a01606c43d983b9077a271c13a827b098a5812200c4011969116e056881f1052116c67396071591116e40f88f9159220cc2fe881f10de1ddc2a985870afe257c5a1966708b6077c31b81f910f6482c2f3889908be4a3a4afcb1b181e30342998c1091f3207c4148ce691231ecc9e144c38ad6178c04086ed090a28bc95084c28fef508442f47ef880a468c02e47a38faa1fbc3ec421b8d6221720e2c7ab0c964e340d491e4818b179c4c640ad843602b49a08ca6815b1e8c10d80c50fee2b1c0568dc917ba32cc0f08cf10bfe1f848cc81a91102334c9f891b319b6071466540c5815a1e8c062821b17ba077c3fb8ac71442288c31b863f080e329c8cc888310f223e463893450e6627323fbc0ad2bfa1e8e10d860b905233920fdc1df2342224447c41c58bc64a7c3d1860a818b087c95a40ada682086c5a0821b078602b4062895f2c9a4aa2062c21b194e086c2cf8199078606247d080ad0446179c3f081a523260714b2c878910e221e40628cf103f62e5456880d5190a18fc3fb87351a21251e3c489a08a6f472c4b840ad8a6e086c4a380ad0822599c53140ada4ea14dc10d8a67128e02b4531c829183114de962821b0a6e298a2d2c63724ba30742d2453788aa14da531ca6314ce596c4a34a6790523412532cfa3202a168480f4a639052346a500d22b0e5e499a4e1c6150e4526a6228835c83f718dc0fd494790522d820fdc1f503f606245a444c197822a646148c2b0aae13023f4c3ad1841150e2a19008864f0c9ca7583288b770c9c64c454388d23fe210dc5bb0436594c4a385430ca61f8431f964f1c761ebc40687e906aa0d4419f874b165627244d48401140926a60ef824906ea38ec2088a1302064e147c08a011f1125963b49112928f16ec10d96530fc2150c329863f2c9e581c4ba8b2a918f1d2c03d8e4a8a8718143d78653035a150caec926d0c26177426291c2914b46449b3421b9052086c2dd84550b3e4bdc11a8947089a22948d5817b118d251eb298455046a2b141ba8e3b26d21d2c1aa8351067e3dd47ef894719fa2faa4a3c7831fee0eb47fa492b85364162485c37900b9233e85d876321791e9e0ef863703f2242c467437182c214b210dc5bb06e220a4b29821b080232c210dc7a7043632940ef8e3b0fc24d9c19f841125b647ac46e846b12560efc617421b84362f6a1b8c5bb10520dc41b18c2f12574da43a5807b1c760d4430287af01361f5415e8243269d1e9e329900b1a2a5204226965f129916ee2dd87a70bfa115497b822f114d1e9e97b87a68b774bdc2dd49018c021f42431c559135116ee2dd87a70bfa1ddc3f48863162a2f940d283c12cb2594c5f948638bfa1ddc59c961f015a599cb0b8cec8f4f240443187a6920320a471d84112cce2cfa3d3c82916311dde2c289568b7716ec58785bb26d21ce43bb88330b0e15fc3d3934116611e9e3d391a08eef20a459f45bb9c761044b3388631066161c2bf96530eee4d042dd48639c761044b3387af10524aac2268bf72cb62faa3f4c7af089a204c3a5807b2bee1fa23d3c8871676477459b4777834a0f044b2965917e116ee5f3853317c50fd61fa85652cdd07ee0f0840103f51016202805c88eb11d467040c583d61f9c22295ef0c7e59e406289cd0e621fda23ac825086f080465e4421850241f21e4d3f7064d08061e4881d04024f8c66f43c99242338a100cb87079210849208437084218fc1008ccf07921f9c3fe8725162e0f644958475158615ac2608b5b29ea2d4c216939d16420dcc53e86ed145e216c42f886323d623c44a395850eee20249c544c181aa18e42728901233911d6987881716b910de1e48421086e2f641008ccf158615ac1e48421085a4e743f3863f0ffa1fec35c950703ba035439284310c72068c9c78cd729ea29f46718c2d06e628bc42d886323d6251c95788090eee1bb46634437845a11d220ac04109b90f2621083c9044a18fc99692f104021054533858a882b434cb044135910e218409a43c9995e2cf420a84210c7e080466783c91586248421b8cd729ea2f64419854f19c61f7c211933b110a221c44588f110c2258466385ef00fe28bc3b8875f0b76130221bcbd119c10f2631f822d261e49849698d3d1a961ba46a68437263633ec1e4900e882b108431f8201199e10545a38bf503464e1c561930f1a2e205c6a34415884218fc20a8b1712421e9c5af930f13462b0a20ac9c30402333c31c8a631586) (q (ReplayFast.packedGroup 6 0x38e227fcc191eed13f627f84fd22222edc889485181622142657c6450d4a32bc3fe4cb58c8a4f6a657c62529d646ba038c11d00da01c264ec02d01112556372895480cf019c05181cb08ed326686090b70b423ec2643d35f09964b3a571d4dd1a6929ee5528a7b01062b8a642ce2902620022638c07b27b528a66388e29024638e2194c329145132062e2854c98e3049c0968ebe98df04b474f4c5f917e47f43ec85c50dc9254605380ab0c0a2542152c2a5051642ea036c06d023930fe1448e8c985b0a848574c2b8266405a614ce111c0216846ce4c1d987e12fc6214c19824e392260bcc171d360a848a44c17854a0a8c7464c1585fa45ba609cc131cb20a9483f4c1385320a5c74d4c11a66a0a5c1408e6698130d248ae4bf98d921b3485d4bf7868a42f25fac133024e3e5a5f9c13f08ed138612384e10e3d2fb65f6911717e31d4488c4bed8ed61d7c8ba4beba55a2f1a5f4c25322c92146016812110a12f9e357803f050a016c25b929d220d2f9602c8129020d264e358824700d250b41a2804111b2099c4c94851a49a214406e4b8780ca2e1a5f1c4d316e12f6603482b317612f4601680b12b1253fc06e4bcf86a22b4a5e2c3212c752ee60ad832101ed2ede265921e96c3134c5b04bb180820554a1e4ae18ae62b825d0c6bd063e39b25cac66f111a094a070c03901c2121a5c3c149014d2dc636982b925752b862b38ae096c305842c84ae18ada2b825afc6bb26712bf65418afd00fe2dc25aec0b10242036a368c3af2285018e368806304dd2d6e02094c296a71c3c42b88551266102c88382d104fe2d26171838c968f18fca594b3d8ac62bba20bcd290ad62b6a209c4171a3a104c6834b1394ee2d2c0408b1e961b2cf4589808116192cf603e8bc49657231c19f850680c301843154b2181ae2eba58dcec51dc216847744b199096406a4c2c2e323621ffc38f8984962f0bec7ea4b159e7a41c417790e28803406c2008fd495af3cf4568d0710612452a53ec041200d299e4a0931294c725ecb02498d85c62632511c71526f5285e65c8485196d27b605680d301b22b5a4dbd0831ea60bbc877498d8fd6326ca8f920e8927124c2ea496d927a32f2277c4ef12d91e8e36c87a29317262c54f808315a9262e03f807d187d25ae21c822508e5259e06a8aba92bf1ef44b34947a2120bec838493b828a0d7a49cce7d222612dc888425b84b60172494ce7d02423e2a48ac2e305ca0ba47ea93ab1dbd244e7938f4e921b1d0c05c8b2d05791016069840491df003c44e48dd898a1bfa056c825015918e631b8639199d236e397919f274e56b246bc789296120fe41f88a2913b13b49b745b78aee13ac2db489980fe020459245578aae27b22a5cf8d0a9521ee3d9918687e30fc46f844898d421222438c031190d20863d68c5e8e8704f446d4649806626da306c04d25c5031606295528c0f157c30645d58f36579a2d2d5272621139e2c284e68ab7190c8e445538baa2452280c6b12bc5120e147959e88d702dca9b43bfa4221a921bac079207507b646b893b024e54c204bc1ed04ce025c13b835e8327497c2d740ad815a064c23a88990906169497c8501043e064c2ad8cf110e20dd43a18cd286eb16942f993f12366064c2ad889909064be4280821f083620845f692cf0a9e18ec98d837508d60efc6188bdd1996336c0d486071abe017439c873506f22742235c5a50326156c44c848325f2140410f8cf110422fb41ba846b11ba47ac8d08bdc8a0321c40c984550b4a17cc241811f25f208bc6b38a210aa5120e2d292f9090608a432444838b4a4be42f981931ace23bc241822310f6262c2a944838ab6064c67885a5259e115497c822f0afe064c44c855b10422fb42a79195121a18e448991a1113a220c8f5818319b623d446e942909ca11ac241876b0a01244e0c98bdc921b064c66948ef8b4a17cc6b392f9259e064c22a858510f6262c2a9822e9133064c4108ca691031144935474391022f722adc8710fda16942f981931b76111c95591b50f6a1d0c8f3919a827701fc2ad813a90f7207c57d48718326207c6744821903e064c9a08ce88c93064c563460b88fe120493845a58326182a2a9c4512889064e2a985a50c925864501847d0326207c51246498ba616962a985a5015a192431f864f0fc2594cb278a171655154e0568821105258642a948219052337a3f7c2db064d1e9e3ea82d30f621c0a36ec3f325fa0fe22d2c0ad0b4a1b7494285d28dbb4bdc324c81f19c516de222811b243a151a2d2c81f015a20a42d2961919cd169622a92f7104235422d1c05309b515962a3807a818b09141238356815b207c05680c519d114d62b289128a1719249ba445b8c32488220dc1df03c22fe220bc41b082e33ba202c0d915dd10061848ede877345a483e82872171081628580f683f715c466441f58dba4742062c0ad08b6207c47c88330c7e153c062928503ea10142008bdf2c364d143f38cd50e4a1fec06a85350f12168c9f941f586ea207c47c80c5250a20cc2a785fd0c9e07ec0fa85a50362253480583b90f121b9c20885b70306075c5ef807909a633344778cd527e2081466e45b797be1e9c65a45a5903e0dd422a845317c22f7c65481df234206a444091eb19aa23749f885810e6a11ac66e8ccd077e357c619875106f244720fac54f0bfa) (ReplayFast.packedGroup 6 0x1c8e11a962a839b1c8c1c181cd062603dc32293451ee51c8e0e68313071a055c0a98c49233a3fda0e6c1cd02ae1c8c1c48cd68e4707340a9815702b61c8c171831d01da3fdc4f987e10d4a1ff43218fa1298227cc0a98157023e2b8c5979369247e12c47248fe11faa405402d94488e4737c40e6c1cd06f6073418e8c4918961c8c05c834128f6410caa5807b00821a945e387e50fc234d44cb8c6327591c8e0e6831d1892265c5718a670d4a34d43cc81cd063a312c6248c630e4648fc26990d28e47182c3914c6380362ec486947238d4a1f343cc80410e462f1c5f586210c3a1bc44a847238d4a1e6405f95c30de23fcc956872298973fd4624c9f314ce209e41380ad188e208c6244a67a6d20cfc71d49f399f602b4623881d18950f5611a8ff6839b467402e8d4f13e658fc1ea80412c7203c46a194332322017c6a686cb132e09bc929876311360734840888f2b7e56da1eac05d1a9e0e3422a8dc914ce0cf46cf8ff507a9299e02e8dc91a9e0e3422a8ff51d460cfc6cf83d598c61f0480f82f180b60ebc135889f11920f540df81c114ce0bc2751c05d1f020e324f9cfa113e6010407880f709da495476b49f380ba267c6a780f709ea0e346e4805b234204a49298d4308da4e0c1a08d9f203e3fd402683af1d4609ac77089f30c9146861c68ff5155220744908aaca33b5164352519ba172451c1489168a33308d458c51938b1e52d42c8519189a6570a8c5c97b0fb2180405551878d6e48fa897ce731d3a0bdc714511da20e447251cca391bfd44768b7875122e1441e3ab876322e944160a980412725434e81d8769210242f4858c283229540eeaf0914685e33ed47d782f11f85407e871914b05e241c2807c5910de256ba7bacf751d313fde7f08e49050a3f527c0cf8106c127ee2b889fa9feb3fd49d790ae9feb3fd414295e520e13fd672c82831d193e8e85f9083050a3a7a7d0cfa122d61d8c8b44fa18ed21dbc8b74f899f1245b43a8916a9f131d743b491749f0311b49294d3fabba46524cbc9971a7e4524141907e9eeb41f414290b89ddb420c17890ee9dd33a6471481251c713b868ba908117ce3a72751c9bd22c939b68b78e51a1d60bdc7a74e4b9c96458c25e8e9681c302cc0704e4b896a12dc74d4e1d9a2638740928f99050e3df270ecef5050e3d3a34ec69d0d4642026a6cd4d22dd38467ea8fe1050e40626f8c15719ad372672c8e9d05e239ca0edc24903b534fe69f8996933f267c8b54dbb9b7641fc72c82a720e136ee6dd829b053a3a6a6ddd149053e3a326cfd0e520f20bc48ae4d3f85220a1c83849dd9a7e27726cecf9b1d7e0c247be4d5fa0f245746a9c3091e9135460b184008217551419b810b04f9353e38c90bc9a9b41fc17890ea9a97175cad44d3f9a7e0a1c1498e589a8f0a441498e8c9a873e6c6a0cf7d05e23e1269fd07f1d360a1485d4997a17640dc14e90ae86570cac4cb4d3da2d641f41848f4c9a273c1c0928f82952342e473381291f0526f683d82f121cd267e87482f120f91c6681b82f1213d13f65f68d171522445c38c863f0ffa13f44cc8d1289fb2fb454887190c7e1ff43f186a5222e345c69e86c11a3651c401189bd133e13f47924d3d97da2a4438c863f0ffa445c68b8a3b10d202f44cf8d139a361f8c5979470933f00544cf80f28f0b0d2c93547199522445c68d878517da1c64193cd13064d1c665f686d30f0a2a4488b8d170dfa1be435287930e321ff43228d3d0e8a51e269ec58912c933b688a910908de0a441a890a2972708cc7fc47859522445c68b8bed1a7a1a943608d3f0ec644543698ced0e320ab4aa487fd2212428c3c28643075a477c88247858f0a2e4a69fcd3d0d4a1b0454891171a2e34d43b187e1222a1ff4a6e8643055a477c88490a3220a0eb4aad85f524ce203c2268b8f104a2e4a69ecbed14763c7c3528bed14761c745488df3222e37d468b8d350ec61da43f0911522261b4ca6e8b2f234e51e426987b511ba41a415e4d1d850a39f268dc763222924a64948f249a33442485183ad220934461558cc69a1f04a47c54a919522338a67dd3f916dd0c9e19386a498e302841184b9d83a2072c2ee4a918d4a394c68b8bed0da62cbc5488793118e2e7432788330c7e1ff431092ad23a2008c00a8999133e14fc079896910d2564c5144b9d97da2cbc68b86a515221e4c46386d31a261c6451d83291a1e31c46888469173a11dc0ac8cf098e31ff43228cfa95232cbc5f686d30d4a345c8d38a910c7e53d46384a91952224845c58823104a2e6a548cbed0da61a941ca8d3508de11dc1a5835514760ca415c876b1d3a3e6c0938cf102b22a4238cc7190fc651e268bc243048e28ea689c6a50f262cbc36982470e3a51e2688c76b22952e765cd881d1739343e36990a52b220ca400a8d04904f2dd45b7882716e50c9e51d83272c953416123871d1fe5340e3a5807b048e0d2c945484d9a0603ca054c017001e02a23cac79510992a465488823151d321660c8c849a07010415e4d01a6c61f3c3e6954921610a6614c8281051a41fa14cd037053242ea67ec6d30db61f6267dc76b0eea338c9e3916a99e31dac677c77522d533b635b923c99c71dac670c77122dd337e32a961c99af2c6402e41b383660862667d019051a3f82663d46308dd3066099812d1e992fd65fa8e990256))) (q (ReplayFast.packedGroup 6 0x2bc68b81cd057228ec05e804108ee0544078846f0d4a2f1c93b86210c3a1dfc2ba954908722b2ca00823109a64df45ce457588fa133c4fe86f90b524df436a8b9d19bd13fe07382f1015e073467182b9147611dc05e815126ad039e07382f1015e3e1c3a240e7815e073416282f1015e13f40568d17039a09fc27f804b0d6e11dc237853b0e8a183465a88cf01ce2fb43698c0b0aea01ec5f548cf8a76233a65ac0f301ee164405c82e3096210e411881bf196a34163b590ed1d3a3e6c093866f249532d673e805b219e44447c580330cde588a565c64527961ff2467c0af039a1adc68b8b2d121a008c1ad86d319691d1605789648df312348f4453b817a0c5c59643bb8572338a178c2f1077602bc1948d17039a2fb4671871d0da61be429d43bb815e34d43f088690d4a1b041948d1717da338c38e86d315950bc60578d17039a233c1788bed19c60ae437986f914761c74a3c86951a090bc646780af039a0bc467186f909fe0eec0e680af19c61bf437c8bed0da6259468b85890e8a14eea3c86951fe50eee07693a885e3233c05784fd015a07345f68ce312ca1bf42c8858f0a32194429d853f057a012c68782f1047208d430281ad1abe0eec2ee4d5f8f9a1a92687cadb2966546a467c0af119e343c0aa89649a1f02bc0e682c5119e047c05784fd1a6a1f843fe86430c8a1a94a6080ad039a09fc4668b2f234e12c4687804b12de25940a1907705c6357c3b5837721da40947cd4d5f9cfa433c8888f8b00b600cc33793b09a1f345c51d8bed0e3a2b2ea3c877d0696203a467c0af19c602bc69a87e10ffa19143218bed0d4a2cbc3d0877d101e11443a582350b1a37c2391d16f07ae459238cc14306b51a76687911289ff073405782bc85e313fc7fc40af85e2233c0e68381015d11ae874942f1e9902be05782f1066a4472057c2f10d3a07341bf81cd015e0cac15a82f104fe1c648b790ed1ea23e6c74e86cb024211ac1bc81ff0e46017238cc7631cda242a057c0af05e21a761a0911c815f0bc40e680af1f360dfc13f90ed22de1b2c8f7889b11c61a7415a831d1d3a03dc27a955d22ca58fc7d0469d84fe43b48b786cb23de228c48b88a110b2226c447805f21021a747d0871909621bbc3e08d350fc20de43fe851901ed1c6687680b70b1e16442978515021245940ff919904a502be17881cd0e321d8c15a8acb00b60c7402580f1015e09fc87591490e1a447419f915b075e09ac44d840b05aa0f649398e4322712b2e3b18e9a8e330bc40e687631a9a242a178c1cd05e21c6485e83350ea242fa38cc2b7217a1c6448542f1839a242c0e6838105e127660a5901a8e4f058c80d42f1839a0adc178832b0e4e3d448a582bb1d3a0ccc15b8d9d02420dfc15b832b066a0cc44ec8d5f08be0ebc4048acb2a8a2b7a178c1cd05e2242a1f3c33d22b90bc60e682bb0e4e3a7415b90810062452c13f82e305e20f9c02691650d5e56d4446923106824f248ba42f18e4e0bc4678c15720350bc63938f9b039a0aec74e82b7210200c48a5827f19e20dfc1784cf1866a474c8ba804d249a459444d86af111e56d2178c2e301ee416c39381cd05763a7415b914b04fe0bc47c4851919e2406a393c1cd0e4e242a7e2cedf02423dda770cee11e9a04847cb4ee1825e04a475f4727839a0adc393876986561d4419a89d88e4f073415b87510e4e0ccc1a08eec8e4f073415b82bb0ea23b84393872905c609fc3b48335017a3e24305908302b61834102803101ee4c4c8b385191f8a54d444a88e9090e22f425891790b1e1acc2a686d709c21ff23b4c1cd056e0aec3a88ee10ed209fc80f899f02b63bb41bf82f185c6416c19f8d9f08be0bc43e092b71a6a2cbc9354ee19b920cd474f4cf18c1608d41b084511a6a1bcc37c93da92cb33c44b291169beb1ec48534d1b808a52da193cdf51be63b820e6c1cd064e338e6718d1b222d0c9e0e68ff7064e2fb27fbc1cd17da1b4c5434cdf99be08c27c7d0bb054642ba4a8c28d051245223e7c7cd0f9e2542140c28120b1254696089509f030b8c0784a37946e0a341458e9a985b428c6168e669dc32e747fc4c3f9dc20a2c61f4ee19cfa0a3c884428185060a048844d1d9822347482c4c9d80b6327276bc6c10d492e1e0228be309a6163c0538b872969369685f914d051e3a7a6b7c28f22950b6e7fa8b61132d073616d837b0399354627787fc839b592c16d837b039a0cac1238e531b4a0b6c02e83331ade354432287fd1f1e188431284ef066a3f8c1c189ff223a132c36b8ea38a9a163a6a8c05d039a0cac6d28d5106660cd4b2384489c23186c63e4da585b60decb2581cd06560cd47c44caf9faa3f841419008841f083c11944ef8c2e4caa16dc2db04861a9436094d91b4a32bcb25922f04ca0c4400a804506fa38442c6900f117e4ab42774e119f421f3c7c4923f09b2219411c8df1a02e1da480d4da59a6a2b8c3f087fd0c2a19147d08df102c2058c6d28c489be316343a58cf3067a4ba2625c1631fed0b6e16d8c4b19f6350e0568c2499f72dbc4148b7298973fd40b090d2898f2b8c66b882685b71a940e6832b048e0e3462582db06620ccc19a860b19f64ba469a87991fe647f42634cfb8c8a183c31285290a5613340239193014d131e7c4859116c2131c3724cd793ba05747084147828e3fd2631c33125d1) (q (ReplayFast.packedGroup 6 0x51c1ad813d057931567d2805c97eb53c42eb85c72b652556933895486b310ec1ac4b5397ea2d4a32ac413028e0d6c05786550e6a24341924c39930e30de3ae87752231261e889884d8ebe45b232ac14708260c941ad80b91099104e0a38381082514f631789eb0e5a4d24675936318bd10564f583d08827195419e92e90caa0cf40a3837900ba0dfc0578d3513d610544db8c6518b220243ae94350a7a142439689871b3a08d469a8c691ff620a42094987949a293c9b18d628a7b16342c8811b0dfa3674a398236882b051c1bf8d350caa0de405780b9130e146c2c685912b5603d429e86fd009a10524c3c655028e0de44c381470e860b0a4c4c3d722d1261e7c6837906fe34d44f58c37015d19560a3837900ba30e4632898706c20dfc0578c5518c230f42848989046a191432a820d0c561fcc1694c65800e31fc6c049898c8a142437e858f0a9a17142eb87d50fe62624106823498c3051c1bc805d1872304262ac14706f2017461c8d9c987b11245e48615187530e60578bb9187130ee3128074987335240a38379130e0dfc4f5860b015e30e411c8df507a130e63058379186f1bcc1e849eb8f260efa4c3c361028e0de402e837f1a6a11444c389ea97931cdc38a844893d708d46ce498786fe34d43058379015e48ac3da87b907a3416c8d280f6828f261c1e88325028e27a65f9835a930f0f4419280cd130e051c057835b06b203f421d8433085a10e4ad08d971a3a1cd43998d970822067c6328c3718aa2f2461d87ab0ad64d543ef81e31116378ca7d419f9ab220744f589e9187230f45e685d50352078c0cf8c609a3b0c94057805d01ee0c9428d8f3506da1d7488c4a539b8a37cc17280068c5f1ae4a9443d1828e0e0c4c3814707a218bc68e80af064258e45298361155211b45e2851b202d0f461e8862f828e0dec02e89b7130e34745298aa9015e3674236836101fa31644048c650c5e358e3ab8659a0fe3d3c17790ea8c5f27a455689eb00ba0d8c35885d518c21784317865901a62dda62cd07921ca0bbc7a44c4fa2d21d5c8b643d1815e0f445dcc51b17710f460a389871a3a1f0422a93691a9211b45548e9922b2451c85c916d27920ebc44f88c907a12aa66b18aa90abe15ac2b88c5918aa55946274d638ae6358a6a4d0170eba407268ec9212b41261e68e832512fe28ec0a38d1d064a25fc14c94311762261a68ecd491a393676b178ede9a933fd4657c15d195d34764cb8ff5015e32bc68e8a591a921d7481d4d498d6243dc5de84d3287e0bc473586d5173934766e98dc5050637fa671d4d528c930464db875d28692fd640e882315f52d8645f95ca96a74cdc57b4a3b82a22806ae08fd4930f0d6c1ac8439286202e4a3d811d09aa1324aa595b2828f051c4f99369104d051e0a3832512fe50c4210c29912fe2ec4140c4210eea0a048514421a226108485c42998532428ca0f911492ff347460890a287ab1ccc500414787aa312451d8147067a4ba462480af071a1cd44bf82db207525fe05787350a9e3e344c38829103e15ac6a44417917e4c221eacc491476051c6248997189202bc1c68735082e40ec5b0858d02360f5220bc54f1f1a25fc2b984169477312451d8f831efa0a0c7c84a3b9476265a4c3c733130d28ee5a98a3a977b1ac487b8bf496a702b4414881f17da2ef24c3c829103e261c5008af8947728ec4cb497f871a1ccc4bf4a3b9476296685f90830506453251dc0af1476047c1c686b10eba296487b8bf520752966057832114a2296414281211de92966057832114a2017c5e9811f1ce602dc5a98a590a5e04240ff83d494b3047c52c4bf596c2134c2848ea294a329447834a598e6a163251dc0af0d62182c4bf8a3b1f46420c877815314b23d4a51dc0af0c161ac44bf837d00ba1d7451d937718952fb653394dc94773dd40a9943492ff0e344bf8adb1402546a178c4d3259102be05782f114762fb467182ad214a2fd251dc0af05e228ec5f64c17982e445488482a71cf9304e60990591cfa0a7c88a4d5f86a211ba68bc34f08dd343e8fe90a69a0b444425d911499bf3b5c025826494770d1c51d4bf5868e0ca234ecbf50d3a39f265ac2ad09a601149c942f1815e0cbc1784beb9f8a39225e9cee11dd12f1e36c8a86959708cc80d49c3a2de1d5c8ba4929854e452a178c0af06760bc488e44fd808a41da178c2f1065602bc12286d90d6e0ce4305870117a64ab44e18ff285e313f467880af06764474494837b05e124a6057833b12524472514c29d229524a60578339048a182c07b86d9125125963e7894c925319145e944fd815e0cec27e48cf815a2a0a3a2d2e91a6913f688e80af067613f43a2837b00b91d164cd87511dd913fe0068fa689fb0bc419d80ae85e302bc19c860b05621b641228ae3165e4ab47f989c30ff9039e0a9838c815f02bc07390bd0ed6428a073c0af01ce0ca417884fd08dd0eee21c8230839b28a449440e7815e073407383bb09fd1be61718eac89ff0bc4057846f147613f61a58bec81cf0bc405781cd01ce11dc27e80ad04fe0af416286b70dfa13fc27a8bed12ca18340ac858f0a7614fc9d482e31a0a445c8678f8b22221c3433786a7240915d67cd82eb1f0913fe17881cd01ce02bc15e804b058a11bc23b84fd015a09fc4b7932712ca056465a40e7815e338c27f80e705e2) (ReplayFast.packedGroup 6 0x2bc35881130e2e1cdc32281c90a7a0234193805d146e515c123893b078e02a400b800f0192031c31589ff0fe6227483686f10f4d22766718704878f02bc35881130e2e1cdc49d81c90a7a0234193805d146e515c12383c713d6227249dc68b00f6552c381489da3fa1a6436b86f101562e7423b43c7a9aa30e2193c0bd0636010405480f0839302341c181130a7a023405783330c1656f43588717062a095c15d8247177a0cc40e489eb0d321bc405586050baa11c44fe81cb180e187c70841c9822602bc29e82bb06662ef4ad0903b0eba29620d5c13102463e5a054c71715ca24ec239408d8a7a02bc35881130e2e091c69a808d062a1cd405481ab0dfa1bcc61c8589029227a20d5c0a90a7a02bc0468113062a27cc61c815f140102a629e80af011a1cd40898315012b4f3c61c408d9a6a14f405786b102261c5c123805d0e6e24bc322868b0de61bc43d886d713e60724a0c8327147628dc054860518fa025494081ab0a121fcc1e3808c8c530fb41af432786d60c9c05541c99a6a02bc08986b1125e1bcc4f9853d195e0e320a2ce0f0eba381204ac605012a1b5c3d886f10d1619140e48c7d127a06ac44e808c815328040a2823301525334222835e8a7b14f415e853d12fe18a251bcdc51be60bec6c0492f8e2e091c32ac9eb28f114f629e80af0d62044c38b8247062a0ccc12b860b13d61a649b186f10dae195449785090a9a0e0c2c7492f815e044c1c1892e893b003c24e492f866655547fa83311552365c701916d1f2e45645e9880911b2144462e8ffb1b9919560898247015e1c5c29e831513d60ccc3059363071a27cc7d1875d18963dd229ec53d12fe0af4ad0453d9a6a0dfc7fa95a086b30d6429e911318323a6229ec12f026239f21accf25183238a20a3cc710b21044e0a380af022601141ac86bd048628dc0a3959302270d649b481130caa14f41bf82c48a7b0d640898655015e051c35e8243056e1bf437984770a7a24bc39a872f187216240a689e98c164ab445f91fd0ff61f5430a8c80925f14f408f8655028e0adc13f80af00ba27a449790a3223239f47929109005a4f2402d88a1109202140e094d31f6d27a60898147056e27a229ec65506b21bf40a382b7015e2fcc32a83590dfa051c15b80af048630e429e85908cab0d640a380af0c822ad4a02922f063e1cd41528bc9023e19546428f24979356bc6328d96956b2ad45e4811308ee40f461c4bc9956a02bc0a3835917921cd439780af0c821af41218c2d1b2e31945db95ab201e302c3ea94c5002a22fa605c7ad28f12f260579405028d299619180b9262d1ee65328ac282270d6405781470d7a090c08987b9008a28de1698793191a1cbc9a48c5e930f0114558959a8f730d6408993690f720a9416289f2854b28dc15290a282270d643dc80af06b6261c39a8bc90dfa302c08981170b11044e0a387b906b20d6c4c38bc905721bf43798c0b015e1cbc19186bd04863e340b691fd117e4a640898232981702bc5f9c7350b2230e25e4c1472b262f224c3c7b906b60d6405781470486513c4f58bc90dfa1bcc4c3811700f646942c48c38930f1af41218c3728f21cb42c8898697931ee41ac9369185a27ca3dcc7b90702315255ac0af028e255618f95de8bbf19142ef8c068f730d640a38c55056e470c16980af063e2e8435e824320ee497c00a85b518be1cb438a85910a8a31823a0d22b0f721ed435e82430e5e51e21acc9550e320d64ac9814686b325541ac87198caa44643ab91148cab1d7c3b89170854b28dc15243598caa0d640a389550e8219546168719048602bc1ad88270fc223346058da5028615f403d83d500ba24be3af90ef05d23d4a38cc6550e82047c4aa80af2146446473e87191e4a537413f93c91142212464e84b129e21b5491547198e82255461b8719222519563a089551a6a0d6c4978477029a1952497c14712aa34d43a0835b17e6047c85190cf223239f4792805b016600b461693c9125a2284171884908ee02240a68c3e8e832f2455a8803028e356413f8955015e1af412187e1245623343da87410ebe51e48778f53229a31bc38480b305d211a44974da5a456175c2e382431f1a13641ea925e8e83428c86791191cfa1b349e4870f186e51e445191130e5a24642c6852f0e812f2655a8147015e0c8c07b8bc90a363e325e4c3230d7a090c9158bc901ed2ad64aa814716a60d6c6d28ab50ebe31be6378f52956b051c4aa8b531ab20d6c6d28c6504fe428c86791191cfa3c9402d80b30d9a4f2449688a111460b8c4248919221209fc05786bd156a12c4b2088011f6d2ad62c7852f0cf2207455a4da5815e012c19193829ab32554a6e8c2d2b4134760af8476854b0a94733435992aa0d62642d0a31cfa4454682882e98ff3b347a585a11ea930fe92f8938985b30fc616495192a23e3a632cc851cfa3c94097911292ab25541c1895518ca053c7c680af028e1af41218d35067a4ff2632c14712aa0e0c0578ba1063e34d491583810b8e175c0fe920118922fb439695a909ba16246d2875d233525560a38c55056e0dfc4aa4bc98e5a499a4aac0af17420c7c35e82431a6a4ba4915833d0b8e175c3da87b90c1625548d295a924be2f249a88c619a72313a62ac147015e213618f94048827104c1924655986e2132209c0ed18a9051e32a8413064a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b475682be835b1b4c37e8b71125e0c920cfc02500d6019c057808d0e2218bc05286d30dfa006c39a83230b220af4089819dac1e18149ab8021028f22fc77f401b811a02bc033806b004a0294369862f0e2227ac9a694790a36004c34b801b2b49029655882be803701ac4f5805d015e18bc1e3802500ce023438886d30dfa0ae49b1892f1e6a006c12480a506da15c42b98d151a3233da012c08d068201ac033808d06fe0e041bc8147004a27ac02e83c7067e0cd405787110c5e4d344c4819d04862e84a3c8bd30e92163a0cec0af0c5e0f1c3888c59162a117c69194350b1e1d24a3c8a4d103a291a012c14700ce0dfc035837913d601741c083c7011a0cfc19a80af0e221ac415b82bb0da63ac462c8bd317d6144c501947900260094afb95270472067c0d6819d1071067e5f089d7103a29320a3c06700d60de41c0808d028e02bc558837907021c4431782c323864d3402085110a3626242a3874d0db6429c803414793d602bc3698eb10a36044c1e8406b828e01ac1308d34828f34d4035819f08ee0eec0a3815f0391051e44e8d3500d6019c0cf846f087211dc0578b53015213f439a814689fb067c27e8786913b1e1c55880ae8f0f0eec03582bf00cd10864b995f08777067c0358d3500ce02bc04686d329e211bc23b80a1013e0eea0cfc06b00ce023405782c5021e1c44369874d29e246f49a682bd06460734aaf8b5280d734d41bf8067833e019c0358261913a02320d5d1691d3212ec8b0419f80ce01ac04680af13e6067c35e81ab054a01141318319130d06ae05786410e221b4c3a681170a7e0f1cac98358833f27cc4bf8065069a1084192406780d606ac057808d0e22019c0cf878704861af413094c5245e191c39a800f0022005402290d705a616d445f89978e9216223c3c78713e601ac4cb83251e3e02324cbc19f00ce01ac0e4815920321dc47fc493b8f3646320e4c1c90eea1dbc88a481988de51bc3d3cfd90ede3cd23c3c19f00d618963d380ae85b74ab43c3919e850301ec2c491fd12010726889877122d1067e033806b035602bc04687110d621b4c740874d0c0248dc2be930b269a044c30a86250ff6105c3cd80130486141ca4e815108ee0a044f9406780d602bc0cf864100ce365c85581cc80cf02bc0cf86bd00ce01ac49d419f80ce0b6c03581ab015e023438882990392206439987350b1a56ac0cf8507128b1d244a24973a7d618aa4a2cc0b0fa223063c99478833f019c0358299039202bc04681ab05b6206439a858d0e661c4418d873d06ae1d2416b841108720b4c0cf879313c651e240cd4131e3e0c920e4c06b015e365c054808d03560b6c033881903920c6c39a87330e7a0d5c16b84110872067c61741c98e223e7c4a281c8903302bc0e6869d0a3656bc4b9918c80cf0b6c03581ab015e023438891350da63a043a684a5237a019c61680af011a1c440d5806b05b644d4369874d1d0212948de86b100ce4d34a4886011b2e073418d8357082210e4216819f13ca278c60588c080cf1ac49e781130a8e185430f8625082e1fec00980670f9d0b6e03580af13e60b6c3d3c2990d7a24ea16dc3c700d6023405782db0c8207345f180a885b702bc04687110da61d3474091bd13e601ac4bf93cf050101ae046834110320e0c40c837b015e02340d582db0e2221344cb8d9700d6017419a8aa9286a1e9c317934d0a26294406989890156163c8538749135e302a4c4c6012aca26243ec4a519e0e3bd47a78f111d7e3d2c36586a323de00fca3047a78c5e4d3427a851312a21e9c4f4812114033e0c1eb8f9493d339cc1778e5892a33c1c7a78e2907ae3d2a035c0af03560b6c0468711109a265c6cb8321155225447cf806b178a559485389898f621d324a8c08d015e0c844a8862f2699254627a85210a36458474c8989152101aea198321008203d4290851b00d5206616d80af109a206466b89f2903327cc4a8838c85b706ac057808d0e221ac43698e810e9a5594252934d06f627cc057808d0d624d341be837b078e0c7c38886d30e9a0d0416d81132076151c30a856b0ae6296c20b41ab815e0234a3a95a10356206469a41ab9a6a0e0cad0947503562d4a4a8c31f132d06ae1a081ab132e2e8496187a71a8e29447c147a79d3604847cc41ab8c82265a054c0a903561e9a49dc299054a0114132489d86aa11ba40cc95119d90726020905b039203c2035c0ab2596180403584d68acb0ba47a6453d808a52ea089c47f09021592054c53d1d7d0236046811325d20d2404680a9015e044c3058717048e48ac9338b2f0e311e9e7c58125222502a60898c63011b023405487188a7b3c940958f4c894704ac7bb40a98152128c1bf80af0c8e044a054c4a306fe044c05783330c16023438b82470152265cad044a3822602bc199860b011a1c5c1238d35015318bc05443c7aa362b6c40f8af8864f005c25141c98046343ca1940a998be0b4a046c113015e023405481c9063211bc38b8ae5001e41da0e4c3190d6234d449786f30c8d02a608980af011a0c64aef40958ebe3d4a046c0af01521cd429e808d0392025468e8c38812b14f40e48094815302bc089853d011a072419386b10e2e0b24123805d0e6e515c51b8645015258c4237860b08222b9421980c9018e0fb431589ff0fba1bcc21c8aaf103227bc1f28bdc8153) (ReplayFast.packedGroup 6 0x18342be897f140633ec05681499882311c62186311889023e00d87e100c601ac04680af011e05f40a4838d18921d2c5f68a6706821cd42c681ad1c3a0ee20a4c0af011a006c03580630fc2023c0be8149098d05f6388831f03fa0dba0a4c08f14ce006a04ec9e11052278a047c01b00c601ac057808d013a0524571882705320a9435e804504c61cd404781ad041e02a20a4c01b0f5e02740358149265205ae11a90170eea3fe20a4c08d015e006c0318281041e0276031806b013a2b8c3128826813b02bc046801b011e02bc317809d015e023400d865300d6018c3d78e3b050205a4089816b02924d34283934f05a5052635886d31d023ac440284d50992141c2d6817c813b018c035801b015e02341308ae3104e0a6415286bd008a05240af82630e6a0c643a5835708a2162404e8ccf17250986031801b015e023413082818e621cd4b2583bb06490986057808d003638ec130934d0d7a0d2c1924261815e023400d806304c21c4439985071c761d2c59587930501098638886b10da63a042be858309a201ec9a685072bf5023e3a5874706aa0d34012832480c702340318341015e023400d8063011e098408983210fc20afc3a3833f101e1ed41e842bf8702018a130c15b033f146c107408f80c6006c3f0806b011a02bc3a5874714ce0e041a08335067e0de40d6880f004a01743dd87b518b2023ca1a8d13162a117c1d7857319e9023e03d858d234a09247788b15075628b2031c01b011a1d1c03180af15620afc031819f015e006c39a808d156209841aa8e3b011e2432130c19f0c8a018c00d86530fc202bc39a805d011a2ac439883bb14a6463c90d8357088e1144052819f00c602bc0468ab104c2023a1ddc74b00f6091c3c24261815e1cc400d808d1a060af411bc1510825067e057806315620afc046801b0e960984057806b0fc2018c558819f1d620b8c18d823706aa38ec5fa880e846f09fc1ab845107761bf40d6869d014208dc80b84a31ff10eeeb218d392172458483e8f97172a43a2130c19f0392023405780631562098404742d9815a20944148bba84c3018c046801b0e96067c03586fd057a05442a190171a42281a0cfc0af00c6146c00d808d033e083e3a5858c833f02bc0318ab102aa0af20bec20f0bb9018e035801b011a02bc3a5874702fa067c0d682610b1a018c0548355004909863a3874b0e221cc4130802515a6091c19242618e6a0d541a581cd0a7a0c920d6c1ad10462b720d6cadb104a2bda0cfc08d00361d2c3a3806b015e1c440cf81ad004a0c941238ad3165e07220d6c45106aa05aca288168833f023400d87470e9602bc388819f064a091c1a58ad30e625264087419f82fa023400d874b00f61d1c0358653015e1c4412186bd004a2734463888124ce10442cd8d83033e4d34322858320ee4c6c02282c4833f1cd42c4809f058a1af42a788dd0342067c0d68825197d06b669980ad1775067e41488231a163014a3f8d2e82fb023400d874b00f61d1c3f0806b0ca602bc38892f70f5e594c71d83550696113419282430d7a231c20b88bf0b36360c410864526be3abc1cf817d033e02a40d689f10f7106b60c5823302d5067e2c484c5050102966f681f0811f0afc15e86d329e501ae490801a80cf1ebc4804063864a0d3405440258e22090c35e8ad28037018c01281c9015e018c0128067058a0afc03582d31d5a1cd404687110c5e59a43c994790036027c4cb40638036009403380af011e11dc0318151033d018e047801b004a01ac0338477044e02bc046846f08720d2c208954908aa1c44369874d022e1bf489a86b10dce047c3e0827f064a090c15c81690a9e15e45db934d14060b8c100819900c61e4c680406396aa446c64c8377116e22e449988f700c602944158b8917b6164c9dd81c51689029640e90cb124a249c43c88f1014a06b44378594835b2ebc9488ba6814b303c9488c0c811f0294057808d00361c44369874d022e019c03586fd0d6200940d6809b05720c94123834b125e51e439a82d90d2a1eb43ca808f235208cc2a18560835b0294057808d00361c44369874d022e019c03586fd0d6200940b495a50af2156ca3c87ad0f264a6447c8560814b02bc046801b0e221b4c3a68117004a01ac03380a502a20ae40aa81ad06360d5c13085d70f9a232c63d426180d602bc0468711004a1b4c00d874d022e0d5c08986b104c2150c5044261882e22fc30a87d50b8a31ea0d6c0af0d6201744978fa4814b1ac415e95a50646195200dc02500d6019c046801b08de11dc21c834b014a0c940d682c508ee11bc21c834b064a06b41698243015e18bc38887931d5a1cd40e4858d0e9251e20d6c243015e18bc38886d3033a1a54280419d8d3247f43c99299046102960578067004a02940578067004a067c0ce851b279d0676057808d0e221b4c033806b004a006c0cf86fd08de0d54089819d0e6a1b4c20a419d8c5e06720cfcab10579006e012806b00ce02bc0468711078e067c1a6801b064a090c35e81ad00ca011415c82d30f2651e436d87d9214e44c20d6c71118ca14fc9cb874d0b1e144c36986012b59006e0cf80af00361cd482180af00360c8c01282bd00cd067e1e3802500d602bc0468711033e073405481ad0e661cd428393cf2b5625142c641ad804a0f1c0cf81cd00d6019c057808d0c5e)) (q (ReplayFast.packedGroup 6 0x1b6403380af06f60094122860b0d8e27ac8d28c3d2c96017419780f71821018e057806700361b6436386b10e060094122807302fa182c45283c700c6031434e806913260104a1692cb028a0d741d9894d033e1f3c1b58df2818b182c28d8c3d08921cbc062417d8db21b1c35882450e22322c1074073815e019c00d86d90d8e1ac438182450e7a05fca1c942d001a00740be8bfb13ce4ab4039893b0ff505f600d80af00ce009439e9439003a01cc28d819f28d501ce03986d903921b1a039d439003a1b6436386b10e06180412287110b5a44d48fe807280cf019c00d82b30562009412280af0316182c0be8d35035a073434e83d50a3630f20bec60b00360acc15880af0d621b6401282450dfa22941e3817d0399062e033801b05660ac405786b10db20094122871101ce322c69a83c7028e105c34e86452b55019e00d82b108de0d441a1843b085a10e403340a9815239f2033c01b05620ab419280cd0c1611dc15980af0db20094122806716a653c434e854f0a36132c2688c3d11b6360c1008aaf19ca2e2c20d91c082fb1a74088c51b0b21019e305801b015e1ac436c8025048a0674396872f01ed0096012806700360cec0ad81571a91031645f88ca80d709140464067815e01ac012864100ce0276329801b12421f84834809d08c655149b4922b104e2b8c2e38c1300d253a204ec7e11242006c057871106a2039c71d880f165e209c3dd94431825019e04e805d00d6009400d80670e32006c0358025013a017403380af0c820d440be801b0dbe02bc388874d06a2009404e834700d60174033864113d604444f98c1300d201040aa944120da044c3d98943018904461a8873d08e651040ac811080cf02bc32082450db21ac43818bc70c0227ac033860b0d32469438b8a531b7a0d7410881d90f660ecc22585dd0baa062c79784c910c9084639e81d9a0e650e2033c6b10db21c44033874c813b02bc035801b013a182c38c819f8e5e1ccc1078bc6813b02bc3978733004a03a4035864100361b7c1a8874d00ce02740becd352b4211cc0a88c12813b006c36f80af0e5e1ccc122809d191627cc46f8c1300d241b204ec6df0e5e1ccc122873d28820b5c00c801d073e0272033c6df048a51d40cf8e80804b009400d806702fa0cdc974417d80ce0094035801b02fa0762107c2450db21c0c300814683fb358c4db41d986fa017419783372c962c544db8c5908be2024661417d8706019e057801b004a019c9748343064a1af4aa2860b00d609141ea817c80cf019c0358d35004a006c0578719039318bc30582450db21c0c30081470e5e1c5c6ee832482fb0c94131800d28721c62033c46f00360d0c1928433004a019c36c871880cf02bc35e806b003609f40068264804b009419d801a804b006c03580af02fa0d1c19286bd0dbe1c44122835101ce009469a819f1d02019a0cfc57d26161804089861516c105f66af801a80d70e0403540fb9f0a0bbc7be40e393d238a2054ce7305ca396204dc0330911023e31788a480d705f4057801b00d602a491586e1048a182c3da91a507aa01743f0906929f24ba49b484630ca60d0c4d480e3011e0c940c5809b0bae171c16394f103b2075c0ac804901f6279c26c418b84663e92047c08f0035038e35e8b2f0d72038a0bec92100d505ae50b8cbc81cf1b7c122874b179d02a603580a901cd05263418c8a81cf006c36f80af0e22091413a874b068e0d4456980251c761ccc35c805d165e038e4c18d3f1bb102a600d806b06a206da04ed1fd117e0b6a035c06b1872038c054801b00d6027402e80af04f20524558871701cd02a600d8279013a01ac0718d3513d6182c12280a8829334d40a483250c5e24ba0a4c2450c1627ac8d286bd055a0aac34c81690e2a497c0b540e380d60524071847682d716d48e194968293006ca1d801b013a01ac02e808f193502a645f8cea80d7027400d8279048a02bc388835108de34d44f58ea7003609e405787110e9a091404e8351068e01ac192846f1a6a27ac02e88bf0d32232c054854701cf05647d240a98b8a175c4a1409d803609e413a8277048a02bc04e831b0152182c1ae94a701ce34d43978733255a467c45f841710424a0430c839d08a6038c10840e7813a02a4a7080e382b230e2054c09d003609e412280af0e220d443a6846f1a6a4b343998c8b01d202bc076939114061ccc18d80e3003609e413b8245294e22fc956919f082e46a4940882127ca50240c58233172611842b0409d803609e412280af013a0c9438b83470686182c2378d35117e1ccc95692810ff647f430c8219011a0acc94c823302c90276057801b00d6023e1568718811b22fc169406b855a1af413c82450e22344469a806791820b4a031c0a909a6073200dc06300d602bc047864100362b8c413829913ba0c84073401b815e023400d806b011e299c033819f25ee05aa033c14900d6018c057808f0c82006c5338299013a1f8404687110e961d1c03d88bf0ff6019c29185890391052600d8a671c7602341aa808d015e018c36986b1011e1904035871102fa044c0a489eb1d621a64123809d046e25fa0a4c0af011a01ac031808f02fa044c04780af0e6a023436986b100c61904066806b00361c44392874b029228ec4bf4149813a33ec20b80ad0c8605220bece810c820334392851b02aa) (q (ReplayFast.packedGroup 6 0x17440e8c33064233320c0d29905a62cbc8fe40998c0a1ecc0d8900b030206741de81d7035e134c19d80991f1a169218cc1f906ba047c1638657120507e61b5892106ba08042f08ec703f20174a4883190352107c2b9890486d724841b5435d8cae0d741b7837908622d4a1bcc36f06ba2ca416b436f8bd60d764908ec704020d7432b821105ae568c02e435d903a21bc1b581e10cae084416b8b4300ba0e244ed87890d4a1cd41ae8cd486d720741638bde86bb248c43942c7858e045405692f7057d0b1e08a82c686af02b455d435187920cb21a7c02708fa269a190c6330ade17b42f4411588722b3408a42159562337a0fcc65704223b1a0dcc7b125a1045632b8115015a06e411c8abb166a08541f18419195602b465188230ae633040fc9619197908560569567037351f419081b9042a045416b82db294208040cc818908f60d3cb0d881d19a90d3e21781eb0fce0fe41fb805d13d6034c1d180111bda46a483b833307950c8608a821503720b5c32b831906423b1c108805d070a0d0e21c846e864318cc40e92ef18650c6640e8ca8837310d40dc93d103d61f9caa3927a83730b6c21a81b90f660ef4aea94910e7a0ce44f591a907490b6e32b8b7885af207456442cb8c02217210ad47d103a2d0a08ac215015a045415fc8231981045610a80ad166a0b5c3f087af05964c8c6518cab2c3232f40fc855d197604542b68567196e46f465c41f9857e069405691db26864d741c78925078a1e2443c8c2524b607e43268a16842b085416bc9bf058f02b4ab342bf815a060c0c4896c82eb061c0ba41f9880607e209bc555026d029605d80a4854b04845e841e592a622d20bac1e502e906b605681ac815f0f0c0574299823e27ea0a1c14314c90a060168b5c84fb321c90f413d827a2d6a13dc52116bd09e63f18820812f29b404b427786e6130a13ad49105ad09963d8929484c31fc49cd4245993653343f542118806006a0fcc1e10c6607e494d821082eb0e440ba42379f76448c2d091328433107c1f242119da207846be40f78dda12fa073c0ad162203dc600853301cd04de1b680d70206139409b88ff10b61824863420f888e4fba0fec6fd257906ae0d58afd01022c0a0ecc07f07e907260568cbc835b2bfc1e08b7a835706fc03e8afc833f02b40c48b3482934c045c54145828a33040a48145815a20940a2419d8f6606c4448843f14c60ef20c5c7b30fb20ed44ae87a282ff077c081939523da10f20bec2250a81052640b8cc2828b207c5df41118abe230a085c0ad103e2e3207bcc03015a2daa073cbfd015a2d92062cad5015a2a2a057d509232902a633f93de813b0b1c15e84cb0db247a2046c12b02623862034c12f1d79019e033807d01022d5a033cae9010629fa031d56d1645009644c8c528037006c012833900c6006c012806706a60d141a78d1700d20c943a2813d16b6091451f8041254602340d889652015023609e8b5b12f65482034c067015e42ac031c01b004a0d4c1a780690e8a018c00d809d04f6019c057808d0c8201a401283532a8a27cc60986b10e0618043d98345048a1f543c994790e5e01741b580a912563762031c08d003600941a98062813b02bc033808d0c82006c012834f00d201bc1229521287219f43458c1324d627ca046c01b004a0d141a98325011a09ecaa280af0d7a006c122965d015e01a4033801b1a6a27cc35e8c17041e1cbca02408d815e009400d8345064a1af4122834f00ce5484345926b00de50e40348067182e27ca035ce4b0355019e012801b06a6019c159871880cf009400d8353069e01a43a2801b004a0d3c1a98aa700d2019c1a280af00d60b1c19286fd02220f1c7c6808d08b2348c74c8c2b22250236012801b068a0c94057862f00ce09e41a78245011a1a3c039408d84f2091420b88bf23fa067430c9281253249fa035c01b055a00941a9871880d3006c68b802480cf006c01283530e3209d41a98345205a0c94031c1431871009600d80670676091404682af0c1601a4085806b1a6a019c00d808d055e01ac19d860b00c60094057838d0e5e0312046c0af00ce0234190806b00360cec3058337004a4ba41c68d3504f21052046c06b0036019c19d833700c6009405792e91a6a0f1c5e9808d18920e3418f8dba811b0cec305824504f20de4046872d187901ae00d80670676182c19b8063004a0dec1bf809d00d6006c88293c10c0602bc12280f70a42146c26b86e302fe469493c8781077d0276057806706fe01ac32080631b7601ac490806706fe0dec00d833b00c600940578aa901ee146c627406b80ce0dec02e837f00360cec1978063015e50140fe406780c602bc03380e70c8201ac0a28827013a304a073c02500d605140d681cd00ce027600d80af1a6a027435e944d0e5e039c3a040678036019c155827900d6009412280af028a34d40be83250292182c91587b500e5052669a82450e22039c0a4868100e505f61a3834325d1051600d806308de0d4438c406780d6009400d8245015e019c69a81ad0d3a073428d858d0e96182c1ea8c3c818b0914317808d23fa462a035c06b00c61c62035c01b0dbe02bc38882450292006c36f80af0e22018c0354073a33e0f42033c063198e1c62031c067015e1ac400d86d9004a1b1c031833b0c1601cc1c6872f041d01ce00d80630676) (ReplayFast.packedGroup 6 0x3c424086910b32009c341801d01da0344a2f84351ff61cdc20b40d18016005434191ff0d221a0c005841501da1084ae8801500f61cdc38d80270b3212047fd811b0226153c23f854d0872008c078805d048a0dfc19d8a1f0b7203444bc44218016005401180f10d0610c2076c00b002a008c078868301da1084218c41b06fe10c2210c0ed0016005401180f100ba105423e86910d2a009c341873714060fdc3228201032e08c4210837f04c610f42168432887b01ec328847d2c9e1fccb178b1a886759843f386dc8843002c02e80150d0647fc4e940ed8016005401180f1082a01ec32884810d2216640138683003a2b94a2f80ed086a10cc39b87e70c8a11cc1fb8420886b002c00a868323fd10ce00a802301e2105a218c263082d106e005805d002a1a0c8ff8a268407080c58c4415882a2354b384415882a08ac23e8a03143e02644da441988ce006a20bc05d065603b43f54415936a104e0568a0a87ef01ec23e84812c190c6e18d92d887eb146c4ab43e59096406c7f589151ff10f1e21f895f19050f1623e8fe30ba90ece69480ad17550e260568ba886f7282405689b286eb43241428eb2868703942768528865b0dd475591f51cbd0a6617a8f7884fb09f418383051dc909f676a830b1fb509e604c81e484eb0b9c76485a11e29085e17f82f31f661684868420394d20b9c68441fd83fa0be4183900283fb3f441808fda8373212c6e8419d9db63b7c17c8ed482eb1fac3e98c96822b58bca138d9c81db0cd4199860a804b0094556400b8016523c1108175022a2f6c0ce82030016568c2e98201022a05d459f81b90712276c0fe80ec8373080ca48800b071211bc208948f0442568c0ce8175022a174c59f8201042e2f6a076c19d0406002cad185d304020e24237841102ea04544ed81b90f1203b20dcc1890372436a10bc217185e0f1465240ed81da1cd4afc92190659080e0ba834e837333246688537110506760ba8115171105d6005822d291d045600595a30cae05d404c8921022905d632b82d6822b174c59340d1822a2bfc5bd883716d9002e1bd83430015027614c8ae1167a2b9a010ca25103a286a005c09d001617f431f93e303720804490837b292209d423783b3082209e4068817525ea0624010807b12f2272c68692231421008697a809d033a1e243cc89db255200845ea83c5073a2f020cec2d30faa2cbc3d8802082eb2ccc53a8b3116862c3c53587df110614e453788f516761d4468694f516722cdc06a850281a30dec237841104ea0274a48892100164f8c0dc82010c7e4c142a78aff16fa2e345428b7b16c61f7ca2987ab110622144458539239623c49058961170a202c68694f50eae2e0c5c0807f248e2852010c27d00420f0a005c09d06f611dc237800b0f361a940ce87350041002e490827505ae080c04e949106f611dc118878304f2181410080990b2618dc673864b194a287c6588bdb1436287450c938d078e07843ef8883110a221c29c879914de23b443c817510c21ce43af875d0e76138c068800b07ca30bc1ce92ad233e540434c43e58f32286c50f827f010233241c7919f0fde1a6216bc92103c909f63228735295e0f0a101c2d7158907966f58b8c838f44243e4911482ef18fc978932d0b1502761bd82751242071c0bb846f08220d3c23b82250c7e4f8c04e878903ca52445ee90db13b6221c10088610be64b3c2a789ef19d2329c56387df0a7229bc66d875f29ea4fc48f08a2f19a507960e3834f27c62d020e3c09d069e05dc13a8477044a24844f78c6d292211dc11293e3124231dc97a878908de07842088ab30c7e436c27b8203110a080447d920b2cfe360c3cf88172b3217c4a638a2518661f2c0e383c30dce01e4ab941779242052207fc64327a902763528735069e4f8c747837b292211bc4b5841102920f8c04e820107ca2f746698b41034603fa04ec6a50e6a008431f87fb0fc6188432787330e4a17cc967967f292a4f9c91a8c9f078607940bb94f504fa02743ed84c087cb205c66a80d517be2d0ca638d7884fb18fc3fd87e30d4a1cd439985f3259e59fca4a83c304fa48bc0f2957287c72b241e8c817158d0d3e4908b26833b1a9439a928111960b4c1188605253206742eb801500f60d3c63d93cf03ad0b2e1698e1724a22cbc16543cb97be2d0c27b8b8c8793188430e8c7d25590086010801301e6141a1e3ca1b03390f0e95693ec87832a4c04c8af8877357dc52443b3874256344a5439f8eca44521cec6f318990e465bd842516c506ce1158476827304e42ec84ad03d104e68df854d0c4e06ca080cb25155a13dc5e640ff8312488a005c139145e040407f800a871f1ec43009570871b1cbc8cf91fd2af1080e0d1928d235a080a1c2c841279906e62cb85f70c861e6c501893d1b06359c3fd86a50b6654f4028919f0c3a1cd49c8817703710de6584881d16150dbe5ba881716ed0dae591881716490d765bb881d16e50c8625384ab0b150c666b08aaa85b7179c2d341f983f22efc40e8bba83f3208c6ed41b1a7d2493c2d941af9cca30c43768cca834f0c0c88940998132248416d4175834e05d200cc01914a9067694c92a50d4902660fc87e708620d741008319085a063c9ad846f06fe06744a680990f12060cb31419d93d61f9c36e833305be0cd430581810f3222fc8fe90a70de2)))) (q (q (ReplayFast.packedGroup 6 0x47c4922438da59e18ec2f9893d0f36280c6c185291d161a9402887e50a264e441c6848e87870f0c02e45299fc61e7ca4a445b9ca6235c22d44ff8e660e32078c4ff01e2099c05e83f885cb001c29482e705ca3712294cdf305da36fa1aed0b51d2a455c8ad963722b908661808f68838b308c5e18c32836706cc10c800b00ba248429483188367033409a8501001601743f58c9b0e2e18bc262846f15ca08640e2830505fe24842a981b306ba37940f98fac8aa71404005805d019a1fac3178135098a08640e2800b00ba0c1417f81991f5a07cc5b6449388ce2c9a10cc501043216fc005805d0a020334a1d8c9a8433002c02e8501019a326ca1d821887c7002c02e8af316420f0210cc219001601740e283050a020bfc81980cd0fd61ac46df8c9b0e2e515439b864508de415c216828f2be2395c3f984d3099e177a10cc00b00ba0714182850105fe40cc06687eb0d62326c38b87050e6e1914005805d038a0c1417f8501019a1fac64d8717026a11bc23b905709262b941478017001e23bca368e56838b002c02e8501019a071410c873d2212416414d829d050639f45c8942d21450d9e06983e284331cf410c8467003508669dc800b00ba14040668c9b048a030c3f58a370592515400d93e30c7e25aca1995f1039a1f7454d8a9504322a720e2c00b00ba0d9c005805d0a02006c4b5892108ce4f8c17d8dc30aa6034c06c8aad152a29cc55191b3063202ac550873d1a1a39642f78a9b14f612840e24553801601741b68a828a87150c29cc53905fe0b9c71145438aa60bfc17985428aa7418c1738f0f03823b2218cc36f01a60c622a1d0cd03823eca2a0cf2d05e6435229cc5391c4914f638291b3294914e61798e7080cf002c02e801b1bde100c0fc406380ce018a29bd14b0f8e45ba280c00b2c9508de280823705fe0c047b08f710b423b4a299c7e70016574c99842179922085c88d8c7f05d23ed42d090e6846f08dc18589d484eb46cc39b4217842e09d44ea452988b25682011c7e70045148e8bd90f305ea456a283c28f2791140688d8c7f06063f0c8b285a122ed0f1e5ed8ce7084a32921ded16b20fa0bf488941fd83fa406c7ea82fd1ff106ee3d981bb0779005600a83c6879300541e440ff802a03fa1e1c01507850ee600a83b8871b00541c64139802a04e2077c01501dd060600a818080e70054039408f802a023a0a3c015028d138600a84e08927005424944fd802a220204bc015012d0f5600a83d489db00547f944e3802a47f226ac01524d5134600a88e6899300542a944c7802a2732262c0150ba9130e00a9140837700540dd44c1802a27fa25fc0151d21099e00a8266894700549d34489802a4d3a240c015255911fe00a88be88fb005493341e9802a07a223dc015234911ce00a869880530054014446787061162230c7571d351166116847688a70c2c83a903f051e398a226c307089a3a4c1418e6e889b0a6c14290b28897112c1838e3105363d0a225ce1f1dd60a3c779443f8d7a3b5a21ece1f0506388221ac435212e0bb48804435860e0bd4827443385223baa218c29d050e3c12210c421053a4282210d037052241c21bdcd3d06f60c1c1858efa86e3054c1b8441b883641fc60a91148837106c17c83072255106e84b830120c1105e13f81ae882b44ac88a830b1e590e461c88b8c88270c1c1858ef288232ffc0568b66880346a493d905487fb37dc6fe8d9880c3271c03043f7a0a60c1478e437ba12a0c147b2427d84fa1002124c4bb105d089e0058f0c841f2bd4107855d0abe2bba107caf515da15cc6a241e3909640a2010c02106f507662b4805c826b091c12185071479008601089211449008609a88030042205c11688d5144104d6005805d12ea0db40c78a05041e27240f18135082210ec512881d143618fc9f18995255e14e440b8a13144253d46868a0d136607645074135831e28144ba800b00ba091c12182490269083e0c78a0512ea002c02e82470486092421c81359366416c09a840301a65074778413592ea002c02e82471366416c20180d31e21046e0818135297d044e00a879c81eb185c9e540ed802a091c9eb40d1844e560203dd2df00f60344ac0407ba5be01ea068c22700f732fc0568b88804f0c14827401d802a1a94317863f0bfa572a00ac6910d2a1a5c345868328f20054013801c802b59c401380150be618ec03d86511ace49b407687e1041e593a013c3fd0029007600e89c5015a292a011c42f1ae50056013807b002a1a4434a869700461a2c34194790c7e03d440b811b01a226641fb85770e6a03c40898664823718fc03d80150046002c96989bb01e20fdc53040f58c7e007403d801508fe297c4e2899907ee15dc8eb8735015a19949c1822d149503b640b8825149d034600e8a5f104a290a013c6830d16007434b86950d2251e403d863f29ea1bfc07a811b015a292c52088170dd2158c527802708ea1f8474796550ffa1e240688725265d009e00e847d002a009c0cb80ed08ea06242428fc6823700744e28825137103d603d863f09ea005434880230d06002c969873701ea1ff49a284170e3e098c1bf841a8227056409f8112803b59c400e807b0afe20ca076c99d015a264200ec6910d2a1a5c345868328f2007420989b9082a235411794a918e503464b480ad1301007600580150046) (ReplayFast.packedGroup 6 0x10c42ac856d19b110c6664855d198910867f7901705da3f5a148c42108620c1417988a5052240c2218c841086210ca430d14b052242f23e1cd8f1dcd19662f8862a80ef173c2e5859d00ed114e2298d9e85333dfc6a08307053116fe4cf85bf05ea0c1c82645bfa1fe0bb484a44139caa0bd4731429985323dfa1e6cf6505e643fa07dc0fb07990f261768da082ef144c34b410182023c64185910082030bd41798f68802f221400b800b0202104c56b410190c21f04005817708ce16fc0804177836e11b40bb40278cb2009c17983c882031f0c43080170016229444e81010eae0894448833f08e122968228f0f060a438a080c00b002e1f0c43093e3113a1d5c448861d0a520dfc0808200913b19641798f40912345341798f448f87002c43094d71242119c44087c106ce0522080c8170f821f0c375810090c3002c43088858016119c43648798d72187200bc00b002e21e422c886c90f3005c0058861826a21a419286970bbe1c5c23986b111091b56881917505da4272342cf6f22ea0c1484e437b8b1634e41bd401788ce005a0bbc33f06d1005e3e0800b002e05dc2dfc37f0b7d0f3675d8eb905da3afa0bbc00b002e21b41dc94d702ed0ee600583b90f9219621dcc00b077221821e4c2ed1df90ee6005830505e6521a0bbc00b02ee11b40db886d27c61f044408a79079a0dfc18c41f78e2a07da0bbc00b002e11c492c8177067e171419e854d2b5207de465817d8d7248ea00bc37f0f82002c436887906561a1438281f729b60cc419985fb08e205f4115863f150e2cbc3fe93450daa17c41e48017003e0ee40de410182020dba21ac4351a9922064408f6d0f8a3d02440c7c31e8d21e6440887891173d4c78082f91e61221e7878f2305ce3cf2442c6b9221921ce31f85c310e9071e0e3854190e60bfc17985410f9243320e3c1c712260ba4a0790ea90e721cc79182e71e1d21ce43987c911070b9c7964881a27e1f24209c4131e860c1483a4879a27e3c9c3e48ad090e71f2478c48618f923bf41768f1890833c3c1768ef2907f57748a487c3229d20e60858b7e906f23549a587048897112c7fa4027804e3c62254c7170951080e101883705fe0be41738fcf15623b6241bcfe705e60bb476d8ab11fa1114e22982f505da422a229d049060e43d20e9c51b10d90126020804903a511361828f7b0242395a225c44b089a114a413c7e72bea4cc2410c00b268a1a64434450392e24bec281481b823e21b2085c0ad10522e24085880b8fc200840568825171618fc74793690bfa1ff43888cfd08fd1fa6232801a8e4320fc13941bbabee06ea2fbc2830fd10f161e28a028aa3091c39040b58aa202d20a1c04b028512a62fb800a831712a40c5480585722e1a04bc381012d200e24087fc90030a1c73441ab823e1e8c05681aa8fe30ca434985ba8fb71f6c73f47ef9a4a02b45d247eb9c720bd471a47e38652178464d407780ee00a23ddd18f0d251e8e4c58b1280d346e400c854a801301a400487bb0f4638da12cc2591035023603480030f46023471b47438fc644a2034c74300d11f7e3f587ef0fbe395a3f7c2fd060239623f5ce851cc60be474e47e3860e417a3efc3071cf91f7617c908e8fb70be472e47d385f242320cec7d3033a0bfc58b47d3833a3fe41828fd08f973d941808f2a8f7f1c3c05b82d48f7702346eb80088f2b37e46fd862a8e431c843ca8568811b375c04647b98b3216e483143ff881a100c1ff8b7e8f6b18bc91d47ab8042131a3d1c12b024a38923a1c1290e8501a6760813300d11e764148b968f2b11f495547878a2e25623c2c47d27011e0e2b3855d0712159c2ae8d268e9302b41bb4489808a34c42a9442389124a4a20fc41f084632a23a2c031049d10365be80ad1955102620680ad08111d0e6eb8ec102423caa3a0c6b70c16182419441ad835a2dfa395c6a70e55123e35e826286c319142b7826301ea519a18ad6330a490b8e1af83610caa0c5202ec48f00b903c617180f084eb0b8c13a453d85c614f239ec2e31e650916171824481ff03fc02e473b85c639020bac2e302e903be077805c86a30d4402e400b8016017239bc2e326651cd61718a7c8e670b8c943472f85c6416a38fc2e313d5029617180a4840b0b8c102471b85c63ac22fcc2e30bf11c66171931289c30b8c270419385c6064a1eac3d500b9183e307805c8dc70b8ca9d46e185c641da36dc2e31ae91a661718f728d2f0b8c63c43f185c60fc22d7c2e30b5d1a561718dde8d270b8c596469185c6390a345c2e30e851a0e1718dec8cab0b8caf8464b85c6533231bc2e30f7d18ce17192148c630b8c887462585c6592a12bc2e304ad0efe17183be8c3b0b8c9a6461785c658fa305c2e32bbd182617193a88bef0b8c57245f185c61c7a2f6c2e32add17ae1718c8c8bd30b8ca5d45e185c6534a2efc2e31c65176617186928bab0b8ca5c45bf85c652922dcc2e3289d16ce17193768b5b0b8ca2d45a785c64e0a2d2c2e3280916661718c8e8b2b0b8c400456f85c648022b4c2e323f1156e17191f686470c8c02e431f863e017212cc25900b9154e17191fe862f0c5c02e431d863a0172188c31100b90c5618a805c86270c4c02e426385c6098a1bec37d00b903e617180f885c30b8c17040e981d2017227fc73500b9123e3f187f309fd069632587ab034a)) (q (ReplayFast.packedGroup 6 0x66c05e800701de080411c822081df20b417583fc81c300bc121861f0b36172c30985c10a5617a42d2804509ba1cb4251403d807a36041738d76807b0bcc1748df2805f187c309802f09fe14aa017c2430b3a173c077802f012209048e7402f862e001c191800b074216042c184f50962165c2ce82392a3a00f46da8dad1b26355c353802f090e23a449f872a807b08e46d684f50486165c2ce8045100a065c6d98d930d4200f424388e124260f1407083230a760c7451f8db5000e369c4d68d8c81c336b427a861f0c2614ac6b587f91b56001c0f980e0878b187c30982210bd214aa1d0c61f0b96184c2e085250a4e136426b85b906450e2e1008b51015a2c1a027c59704ba014c027838b0402083c2cb859b0b9a17043d087d9056e11da1c5c04f009609e2165c2b70fb10a460858b3484f335ac6c98dab03e620e2110c221156209e2110cda105220b2c6d5800705f208846d342cb879236aa148c8b904f314ec4258db4844321b428d8597231a13d431186210c3e184c05e8335065e1ccc6ab8daf1b5a36846db8be71b4507e642082f3114901860309049060a08820ddcde717bd06ce21d8a3680cf3b1c658406198b20bcc1104017836601840338017045a0a4400541b7836e0bbc1798fae836f3ed41828faa802f06cc00b846d036e09e4030800b00ce176400581bb03f220741e283e284f30e0c00b4067802e01841c180670015005e00b8061001609e4148ce13150909e6005801700c2019e06980d9157d005e03080170366019c00580d1045a09e406c83250d7a154c022800b0fc6006c2a18b3884f306cc00b8067045a034400583250fc61af42a980450036150c57f41efa0820ba417f90e6837710145d580d7151d05f602285e8813b41041738f14812b3c644418f4e80c30184280837f00161a5c0be80610a02027430e8243078a0804240963304fe48ec00b81b300ce11bc44381bb03de16e415686fd1e163cc48208e251e0609e43ae850700b6121479588a110b20a441158e8b012a2ce2148c5910b12047c0a6852f1d7a02dc083417d80c2027400586970a02187491d80170366019c0be846d2c6606ec13f82ad29e212c413cc88703de410413c8c910f8a1e443f18eca84f307bc6bb85b91456221c3fa8599012a09e491483e90ab507be3af81ef1e3909e68208ecb1e42389478180330906016cb1141ef8ebe0b9c7a940958b7216643dc8543012906ee13c81ba82fb002c04e80610a02187400b806702fa09e41bf81ee84f309e41738f4f0eb63d4a13ccf1d0eb63c620f7c00b00ce05f404e861d03773cb43ab8f3082fb002c34b80610e0211ba030c17d06fe018209bc1ef03750186005809d02fa06cc236861d25d2019c00b82270eae176434b80270d8e0f14030865704f10186005809d02fa06cc236861d25d2005c03382270eba50d40b186970eae009c36387c11cd6176424081f72476177c110880910821154415896311a604dc1d482cb0f66109c3fa83d9036a0ce4224864f00c23bc41ed83e11e2104de236800b026e0eac77886dd074104de0058455159e33e46838429262a04dc67f422198b23c4c1768ef682fb019c00b8324813b1ae435886bd0cfe19f400b81b300ce002c64a8325004e11b43178881036e1dbc3ab9435044e058c3a6833b0a7e0dfc14895a11556315c5ba822b0a5246dc1b582010a6a314200bc017087211bc0d9817d11961c5c490838b002e10e4110822500ce002c12b888105a6124c1998335013a112443f4493977e0b1c6aa438b8366005c110871700ce002c2498af1136248ec35886b90bc9005e38b81b300160e2c11680170aca1ed4578456589260e2c2b280179362005a2b2c38b0aca05f638b817d0015159631f81b30456002c8f9864b003e4f9c00781b30456019c0058201195a50ac63f8b8b080632ca21dcd7705f235b21c5c1b3071608c438b824700ce002c4d8923b0d621ae445f85651e3e10ec0c08af08877002c21d8b90917f1c5c005923b0d721ac44d88067066607dc31785e515e20cd4224809d1ece1d5c7b145e5907e220418285e50f8a1f2484d438b89260e2a2b2d10d001513162628947060a0bfc82b44c59e463cf417c8ef289271c5c317923b0015116622c82ff0ee61d6c8b64459889e1d6488c830520c9113e889830520bd0e2e4908492836711dc1bf800b07161c5c91d89b100ce11c4358800b06620d2c5c881b308771d5c44543f785f23be21f2d0e90aca444a113c227136d085e192800b089e014c027821704010e2e23b800b07ca1af430e850100ce0adc1c596211dce1d5caff43e58016019c08a422787ee0bcc1768f00811f001c1798d6a80cf2ac4005886d00ce51bc9244067801621b41138459011e11bc21d842d00cd023e005869710da1b6c31784c503ee1874047846700360f945dc815702821524005842103ca02642aaccd90aaa33421f2c00b08ee18c479a875d0eea0f923dec7bd2ac21b9218ac5e906290f9679f82ed20c9080e10183e4854f009c6dd82a7053a0bb445242a7917e0bcc42082a71c3d22fe45282a71ca922e66da8da1060e36aa420c8411e7922de8458f5b060a457245ac7650eb21a1244ec4bd096e3d7a448ceb31d360bd473c4885a0123fa41798edc8f87212c808443386161f0a107cdad1b2616846dc409d8a9e083c8dc809c8863) (q (ReplayFast.packedGroup 6 0x1e4c3cc80f10786068c3d887d90dce065c6228c1d1881065e0568cbd0312081c970405d828a065c41991b311aa18c431f85fd0042066c745805d0d49066e01087930f320e3c1e14197828a0fec0cb840f0336090c35286bd07f9066e31f85fd0822104c3d8819b2b59104e31f84110f321e4c12183c30df216d2208c7990f26090c37e86f10c660f0a207c63f25ca051420786f70dfa1bc401083fd09021e4c23f87fd07861c5c5a48324881f05141c7863f0bfa00843ec82d30f5a1e6423f83c309021ff438b87110809065e31f92e5236620cc9af95251fc6132c009804d081e1ff419588690fca120419a84e3065e065a207cfe32366549400983fd0f26013441984cb26be18fc1c783c308e6187438b8405844e1d5c01343fda36617f474586a509021a5c02e43fb828a00841c643e99d3a1d4474f413b8bde01fc3fb813a87c746cc9598577259e4dca1edd1e321e10f264d091c72c150ef62fa87a124763222030c06118b10a7e12182470b750a4e14f829283af176c2e387330e32075a1bcc3bd0e860c0417c909486eb113c79541efa36a203c388847c8357120423d87fc813b07bc04e40c5808a168a041c9ed06e901f60d587a301960314056808315f90096012837915d601f45ac43c59f3613e47ca43a38daa0b9c17a830720a50e863fe838b8fce17c21c3cdc908260c1c1768e7a86f3009444c808301950dd654480d7172d0d867cc8f830fd658dc7ca4323848e0b7c3c2429f853e43141428ea4853f0a7c4004287860e0c8c1978375053e0a1c7374323860e0bb41258435053e39ea149c29321110c5e199832a852740e41498e5a85cf3bb436a42ad916e0ab418583071ded0ab66a9907883f307e458a429180960d8213cc56f0a5909c66e788091b9509a604f8ade8483027c56f80ad152508de25d8935126e238c424955d01ae3272116c22d0c7a08dc28d94b283671d8c0d94237845a18f449089570cca171c2e485ff02ae08bc2288813101e0d04ad8422d83aa21b40ab92f0844321b4005420f80160cac229886d08da50da0f9c731002d07560ad886c83671d5c36a414382862d1a0cdd5930fb1065e19086e482871f8401085fd0f5e1f644a19367119a1c440a34113a22239f488a83d7214503de0d98a3705fe0c146df40e781ce1042078c38b163e2d345a580f7169d037e38e87110b75032e065809f12422a02065ca77015a29c2014c0650051027e04f881f1575027e5428817158e027c00b872d0e62002c06582750042191402785fd2ba20e3438f84e31a1a2b0c06f91f30f1229d4070c0211342243c4798abd02262b044318a9881bf013c55c8a750016100c71e8a9681972074562409f903a2a1440b8ac70d4a1e2402785d3158629d456289a12ba218fc4848a97268a47ac99d8ab8809f20749f18ac4805f08b400d40078b2e001c1008613102a03845d0952b005e0c7c35e80070486188c31085970b9e21342a9804f071628e41ff809f045e00542229576813f184c2e08268805f00bc69a831f0b9a17040ea402f8d7a090c2cd88c708c5001e22b80070c8200bc1bf809e805f0c7c35e802f0c3e172c28d815b02861874ae2409f800e115c320831f1126027c1c08220813f115c5d0819b2a56037a003c0cb08ae0c7c07880070c26170432f808f87fe006a003c0f1011e066c22b831f0d7a165c01792190b3617342e0816316920adc0cb87d9000e1e8404f40f18c26115c31087fb0d7a166c2cb85cd0b82140415b8386811f184c22b831f0b8203c4238866300360cc404740f1833609e2065c4571742066ca9580cb0d3e03c46b58d931aae36ac6d481f30382119458040f18196115c34f8ba1033654ac2e686130b8224c4331801b1ad6364c6ab8da903e607041bc40cb88ae0c7c12186210196083c0258157067e03c2107c0cb066a083a065c4570b961734065804b041e1ea44aa8d88841f066c22b831f0d7a165c01792190b3617342e08007013e1e840eac60b0fb1027e61482f31b0a027c6b440cb88ae2e840cd952b063e1af412186230c42172c2e685c104c60adc15486e50f520fe4236833d0196055c11c83f510d9066e07084568197188c30f80ca832f0aa415b85cb0b9a1ea419a86e481c30c7c2cc81d48197032c03b409f8b42362a049d20d081100be049802f0b2e4d7c310860e812758cc017403d855a16b2017c5970b9a170434f809304e200f4022802f0bd617a4244819a805f00f4ac9859b0b2e17342e0840f0d3e09c4005803d2b26011401785970b9a17043c694c50142027c3eb810b08ea20e465c819f12ce35a201ec03d001617042e584dd0d6e090c2cd85970c26065c13880e10b2e042c1078cbc81c300f400580e0807b17042e584dd0d6e09c4049869f005e166c2cb8633007a1bf400387a11362066e11b847481c317042e584dd0d6e090c2cd85970c2603840cbc7a10de20f0a070c83904e217042e584d90b9e473c07786210c261ffc13885cf239e066c3fc8007032e03820cdc597185228e41c541978c4618842cd859d07f20fec22083a281df08cc2c3822e81c302b42cd85970b3a0e941488cbd081a06241ef8d9a8127172c2e0809309ba182c18f8456812718843098ba1056a346c3ff402f8486165c2ce85cb0b820e842c18581005e03840258ab10d2a4bac30486b709ba024c83780a10052) (ReplayFast.packedGroup 6 0x2612004c015001206cc00596350aa6003c00e84a92739007631f83a0801306cc00580152c6a154c30496330c7e00746a880090fe60dfc10b40098366002c00a96350c120074b19863f2366154c022800f001a08942338e8b004a19742fe8527192613ac08e837f1242119c00581c700120f4457d40259d1606cc00580152c6a182400e96330c7e354439691b30aa60044007800d04560894010864f27e2255c284802503921e848ef862b0d121df40f884af0bba0fcc21581bc804b0e7423f401d8c7e06cc0058021002e1a9406583bd0bfa0e7200ac1f304560054233800b00421a94745801d002e46cc012805507160cbc1bf83270e0a06bc2f284e918610156005837f0e0a06bc0134025802a1a9400b91b3004207cc00e800b077e18fc8f9892108da119c34188d9074a0dfc38281af029227bc2018a44802b07cc236822b040208940d9892108ce002c3c4801510da18f48d98735004a1fcc5dc83f50a224c1443985c90f42324c052878107e60e6c1bf832f035e13a41b78c3118422f042218b1c804b07cc00a800b1242119c43691b326e608ac39a863d036600843fe934501961dfc3f280f50e7a1e8432e820f070e33f41ce802510120e8a00ac1b3004200548d9801700aa0e3c065c63f100500560f981b308ce002c0108015002e0cac02a837b0c7e20cc3fe848107160cd4190811880ab06cc005863f077900560f9822b1242119c005801519260dfc05581af004e0cbc27495a7186100560f9837f03e606cc005863d0bfa06ac42e930508da08ac0cc82251242119c010864f01561c0c34383e30a261fcc02a80cb01c2076cb018137002903860fc806107e63bc40c583ab17aa107c65040cb845606644908467015618f4982800b036607cc2fe81ab07820f8c28980550fe614243818687247e1f3442e854f1a1a1e2410082250042193c19981b500ee31f431581a103ba103c0bf80cb01c22a120bfc3cb07fa05fc5868e27087a2f020bfc4f702fe2cea207c2870796034c1fecb63170a181c5c042719532034c5b641b58fe6002c490846703e611b411581990402193c00f80c7036a41543c383fd04e20c146ad8d9102420a1a138cd9504e221ba1fecd6d1af635fc2fb8d7087c70cac3fe838b093a13ba0d5c0210fb21c7c3d881aa83e7002c32781f307c6005c31e83fd064a03dc3f993b90ca90ff61f18017236607cc00583f50a3617f4649881887c7119c00588690b7621b431e882083e71a941158199040206cc49084670016005c31e91b303e6144c28d832523e6192c0618327050e0db40e6844d13a907ce00b91b30c7a08ac233800b260a07cc19287a70e6a14f437f86d9057907ce00b800b23e62364477864a836710fc0f98b2f03650a1e04f8ac8836719fc490800b08ce103c436867d07fa0f8c3a681b3045646cc39a863d0d7e0a1c21a93450e790a1e00587710eae1d8c88389d12302427475a84bb050e0dfc61343fd80161b141fe846700160134436817523a614542df876f086906ce233800b03661b14207886d0a3e1454332440f87fa002a0d9c00b03660ff689f832b10d2002c19a87570ec61a120d9c67f0cfa2484233800b10da18f41f1874d268a1cf40d9843487e30cbc1f883b4836b0cbc16e81b487f718ec6c1852909021ff423d8016879b11ac1e6830b05ea3c5a1e0c6810d121c0a027c04f07810f0e3ce83b287771cf419a8868873f3f941808fde873315a432c43958f2e1e7c23942cb85fe38c213bc3010616389212ec25d0eda0e7a12ed1690ece444a04ac095206a414212dc25b04ba0bfc1798fe684bb58a47fc425bac4e3b6a12cd35f257e486200ac5090f0e209c2e78014846f1d9410ac773222d081e73a82f71c550606350818083b3001c3dd408980b612ec01980892c7a210a0e4c5970731069648583948347008427e40e981d209620cbc54f0aba157c4198ac4830312ec36582370ddd05ae35c84d4822311f4081c3bb101903c635c84d508fa48e2073c8f92ace01745cd40d98c0a0e7202ec0ad2ace01740568cbe80fb15c4081883d0ebe1d5c3fb811080bb0fec0a285fd015a18fc02e802100fa4a14a7682690392330c65b8bd701b202d43cc80e7197209dc0788c2481cf02b49f88a331976268c20640d9a50a02b45eb863f29da20cc2a785fd0c9e034c1b680d919724fc465d873f17dd036606980ad196e008427a8729090a116ca6f886d29123d846c292290f12060205ac021003901f60a288d500fa08bc056826907f6066c0cc805d106617f46618cb7166a32f42f7807f0b2602d465c93f119761cfc250883d034a03f46518c6924f64b549648cab03b2100c71f40b581aa14d43b5850280fb01f40a283fb0336017441988d50bfa02b43bb857f02c605644348725196e32f465c80b5197501f60a283fb0336066402e85fd015a486403e86e10096039c3bb816b01b232e20b5c0ad02d63b3a073c07d0c4a1b8412e804b028a0fec0cd81990042235431f85fd0c9e02b4134822f01a60db46b48ecd1d960ffc16587e703d627e4271407d87f6017490c81450336066446a8833015a039c1348197042a4b2403e8e1b01aa32e430784ff09dd066e0569012832f00840cb40e78042039c0cbc25b01e318fc2fe839d003a1e4c1e140e7906615fc2fe877711aa088c0738639004218fc056801d0f12))))) (q (q (q (ReplayFast.packedGroup 6 0x5d410782bb2bd1083e0c38e9d00323e6c84081c70c2e05d48b2827f055e00fc357940b2179061e00c8f9b210200bc01881c7041e2d24436827f09ea097c0c3861722de4594aae88e9112a56da12fcf9b0e7200bc8b59555025214c456c80ad1519083e18990ed016e499445488ad23f62164438916f041e094c8b2860d22d608ee2988be4830f09fc158860d217a37848b240199f3642047a888690656061c00c8e9d038e016409080b1005e0cbc85e8285249a22844248859138204140df81ff015708bc80d401990d208ac1959081005e134c15d832f01560064a6a83c1038e42f40df87c10b66017c3668dc1066221ec8ae83a722760ec4139889f1192452c14183d284571ce44e141878e72061caf4406980d22a920c3c22b1d3a00bc7cd8f5122d604944bb8531048e00dc058823b0e720aec19790bd00be041c42b885511ca20d4367825f22ca14b427d8aed12fa0374034818700863f0a12fc1f313f908ae7cd916b1ea20494058916b041e3e6c0e4832f2179083e14d914a81d312dc27d959d2b1100be0748275041e3e6c115802f065603a419790bd066a45d48408f510162047c14281c904bd076e02f8a308393017c51a402f81d2097c115820f0a9e076c74e8167005e153c0e4822b1ea203a41078f9b06fa0e042b791650a5a13ec25b8c41015a0a920edc1db01d1072607481c904eb076c74e41c9925245bc0e482719ade42f20e4c6b70486072212fc72722d508ae67880e981d245d4112c75f222d0856151914a83931b6411040e9853e03a485e86df0392085435b82218196006a10ad16f01d242f480d83470652056410a916a839303a485e83470b7503a680d820f1f36445c02f822102b2057c1948e9d051603a4421923104d60d2c8ae8195875e452a074c0e9039208840ac88690d6e3d440af8e9d005a445c145820f1f36017c08f8085229607042ca8fc281d308840ac8f5102be3a7401691170516083c7cd80b1065221a40e4805f023e089424c8085096206fc8c380e9229607047e1822b06ee22cc338816f0329089642288490d9e22ec3a482808393406c8b781c91d3a445c0af8224845711741a5915c8393445c1078f9b0ce6228442c8849051a017c08f8079203608ac7a8816910d202c4ac48249138204142589165037e07fc90f8585039108ae0ac82258ee645aa107c20f13b208866779116842f02b45cf420f829a406a101c2a1229504ee90f935f027613ca0fcc5b9001645ac27d914b051211a462041f3a59e006a0eec4b10976126c8b241db82ba406a0e7c28b17ed072656581c78012006a0e2ceb70c7e3a2c43c94b2837b0afc65f41b5a84a0dd417c82ff1df5067611a819c8367190c0e785c30e7636f20d7cdc51c0236447068f1b1ba506ae02a81c8834308d47d441558aea3e2a031c07904fe305c5a4945905a6006c41f82212cda46cc031408980962ac434a825f2632154cb19827f22e61a0434d808920de0aa48a48e9b02aa06842d38f988343458c0aa90bb00b600cc23c91d3217608f48b790eb0e1a02dc0d0833f22e22fe4926889b081620c433d87bf02de1dec1ec83a52271068687580b722de1c3411e8523075e450c44d840b10620b540b783d9074a29120aac1572031022698c963322c62ac48b7804b04be09fc88a815522d20684044813f02a23e640358e9b00661924835849883432ac498c916f222a0bac29d90ea82ab4c64558916f222a0bac875853b2632056480c4089a6322ac40448ff920321d9c80d408984062ac4b19931901123ff480090030342055472396371fbe0d1c3a7900483431d947ff40898096080c558825f04fe58cc98c8301204640ac044877320510226180811f02aa393c044875b073e0d1c817419381ce1f849b387990f260084463418b848e15142a584ad01d905fe1d3868f05c105e63a0832a82ef058c2c84029808202e4014417582a62d220a4c7b318d504ee2e3937e826f0c1c0188f97083a42e208dd5951589046628a804d0ba903860048014814b3fec11740558012050c00ac05d1071002600488d51242052400480a500aa00541b192f1002e15dc2a792f927c6066431f932d04022484233800b06ce03843db8b4081c324842338287102e2d0c6668cdd242e04ea052c6a500124be40d980210f421a240654055802e146c31e8664802b11dc004c015014a08ac004863b0be621d400b85130b62250402a800b03260c94254846e802b11b411581b30016008400483fb0d0e029413a892108ce18ec2f98875002e144c2d893210b2e193c00a87f30f0e07749f8854f00aa0e340c9822506fe14f408c8335065e1ef40708293035e0c647ac4119801607e401382a707720c641b5870718b6018c08d8aaa81c3002c052800900420e341bf853d06c6005c2f988750b2e193c00a87f30f0e18ec28985b102f208ac0d983fb0d0e09d4233932114ba064c11281bd29d2038420b84e881c3002411585f310ea029400b8225001600841c681b307f61a1c13a892108ce4fc42a7889715322c741388c27035e04ea052c02100120fec34380550016064c2f9863b045608944908467004a4d143fe832b08da0b8419783f1055a0dfca19844b03890156004822b08ce002c34183db10d900960ba93dd10d10056004800b08ce08ac9f38683246a2504a4a81930c76008496783fb02ee) (ReplayFast.packedGroup 6 0x8b415d915d2296117c1d7801900ba2e3a012c00122ea0cd4876831d000245d4012802d86823e6a012d0812486452a00cc14902890016000833b22e90006016916b00ae0004017825f005a45ac00282b7232d0006016916b0002001401d8f51008e006409891170622009419e90ed2296457438780b305a20ce445490bd12664eda00cc00500323a740058001005e089415a8280803300b48b58037217a015c0028311003243b201bc047006e0ce488b4037808e00ec1b18036808f00ec7a8802d22d600040028739005e3e6c0588531024a076c85e80471d3a0164adc90ed0622015e3b09116808f090c02282ab00d100ee002831d044900b60168224806f0d14194402d800a00bc0168311006e3a7415a825e806f0014016832f217a0c4401781c716920adc8b7803722ca046402986c31ea2011c0ee803a808f00140168311005e00dc8b281191ea2071c19790bd000213d41998f9b02420d5c428403b866620bc0908f9a806f00140168311005e071c5a482b722de0cbc85e803709ea0f5a01bc005005a0c4401781c716920adc8b7914b065e42f4000950d1ea21f240c0402d80020014876802d056a0adc154914b1d3a45bc85e8bf900b600649e488a11146212448b803722ca1a8425d86ef2c8214dc7e1859922ed00deb198004805b406c000802f0036196c01b8e9d005a027ca598aac806f00140e3802f16920c747a880b30e1e000401b90bd0d9a127c97f8f9b11520cf4499915d032a09b201bc0050e7200bc65a89c2805b00140e3802f16920c747a88019024242f419c8f9a80330004002831d125a02cc7a84001800a00ec13f802f005a011400c8f9b0486406c023800100ae017c05190bd03960cdc0f4400180323e6c002827f007600b401b8f51000204948b5901b005e071c5a4831121da499445688590162011c0ff81090a5e018c10f875705e245ba031c1c7008a090c01782390b1a163c0e58805012207a48b7833710c1011e01d80191f36001413f802d006e3d44000812522d6406c01781c7046a08bc2ff81cb008e53541154047800a090c7048e0b04ca3b5c1104001a03609fc017803b005a071c5a480191f36001418890ed24ca22b442c80371ea202c412187391c12382c000810503fe08d411785ff0396441c8b786b718fa0882000c0191f36001401d827f005e00b40e38b49062243b480d9265115a214c01b8f510162011439c8e091c16015c000805f0146036c85e81cb03a202b419b94e9297a09a2016c03b000a018c016831121d900b6002803b04fe00647cd804700c6002c74e8f51005a048402c802f016e4994adc88a9115a14bc298884710a621648b59583020a13d40ff858b0962021c0df80aa80c709fc017825e808f00bc12f831c8077445c002803b1d3a452c151959322dd00ee10191168033001400c8e9d0076011c88b81cf0651011e00c8e9d067209c201dc02f0406445c4cd806306390066002827f003200dc88b821522de42940024037838e05d418e4019800a006401b83391ea2001400c803704fe00bc0e38b49062243b4059916b008a530c03280a70c0612c47048e0b25fe22a4472886122de133c8b2803909f6121c355901b22ee072c63e87cf034900de7a8802f04fe011403280a7222e0ca41a290bd051a45bc26791650a5a07e200cc02f04fe00140228065014e134c8b78019042a445a00cc339000a09fc0178065008a029c269886122dd00168408019000a00ec01b8e9d00ca011c18b8868808f09fc5d88a2922dd00de14b8285006d00ee0028019210200ec88b85bb10d2021485e86cd069245740238e9d0c6e26948b28253111a48c46d8914a808f021485e8019007621a488b8005210200bc018952d008e226c021888f04e9021601d8019068a16ea023c03b10d2445c00290812a5a48b410740258d9a009201dd08100763a740188005003200bc19c8333217a0cac9e4889b111e083c13a80438a2a013439b403b80320194002803b22de0aec5d8831680771ce48834005803242048a58005052a0a0c01bd117004b0ce485e40058032021474e914b00ca420401780371f8600ec00295eb008656ec0c3825522ee1abc8b284cf13fa011c05385ab0b520aec012404380320d1485e9081111a48c41284005a10200dc7e1803b010a3a7439c95e90b76071c0178005057622345a48186806f452c00c80851d3a0194840802f0086093c8b78287111a00dc2dd81c70576029c5a484cf17d100de0428e9d00860064032834501da42f40b7817b22760eb4334889b006e48243364287849e45bc0428e9d0032452c8409231000a0d1485e8251929e3022002d2132462006401790ed0b76071c19c82bb217a2d24002424f8eb245aa01bd08104a2095401b868b1ea1061e1279080810b006484080790062061c88b8085067242f48a58ff5049e420400c888d2462253c1f34281919e2a7a042c187222e45ac00c83330109097e0e38b48810b420400c8339217a0a14018832b0172097c9e488a11092016c0458571010909d68b286af04a9006600c822484bf452c01781c10e323f0a107c87104a645bc3069164830f1d848b5401980323e6c840802f030e3a74020820f062643b493288a923f624cc3ae916b04be42f45ec94ab22de13348a586a322ca0a7401f918884bf42c4926420f8e72061c74e81c70032)) (q (ReplayFast.packedGroup 6 0x40c004807d1a6a1f84466800b24fa1cb432287fb010a0e54326801b0046307c30580a308321fa4aa840a3801201f40de40858486091c011407d8012002c03e864d01cd01f6004800b0c8a006c38f80e700421f8471d93692c3252cc23d87fb1e76233436f83ff238a101c03e83eb0aa2170c67e407d80121f0401185e12c6616940be869504fe036411995ff010a0bcc4428ec5033606b2005c00901ce002c03e8601014501f616c807c81470084211407d80fa02bc00480e70042002c300842280fb208c055400b8146002c03e8823015f002466040ab801232fa051c00900fa32fa005c07d0016586405180090ac1028e00580090f5e064c94c407d905202b40058825014601f4b0c8bba814700241e18563174501f600480ab0146537c3f480ad07862ed4242807c8157002405194df0fd2106405683c322162ed2051c0ad174501f68a981772019002e0738009801600241c1807c80af0ebc1d590a8804b01ec19540178cfe34da005c009069e002c40380568017015c00580ab00ae002c216847127d6005c16e833304c214cc118930d08024a0200bc7e707f1002e051802500160cac01180168017009400580a300f7008c436402580ae002c03e842d0c0a087459480a310f60b7419780af0d0621b48e981d70e3212543ea87e720aa49f428d807b004a421c8a8913d0bee430a057c07d066a015c16f8333031e02bc02b80a300164d1427686150c8a0e3c679837a815f0cd402b82df10f6063c30280170c5e138c0a390a7071e1b5c9b0858f00ae19148f9879b00ae10b410e8b290146002c00d802500f6421c1828f56815711bc217823108ed028e0518500814f1fcc31540a3a73a10b40048056813343642d740919d663da48aa8bad1f99023e7ce87571f31021e3f681ee810b3b647f68fdd0302391203ed3b900ad01ee1c88099078d01a617f83030001019e13b8e8480cb01940d38f4c80cb0c2c3e54063a2520bfc7b2405780ae248403340578036002c20182d6809f45a487e82ed2125012605682c71a55011e0f5844507f100ee01d90fb05da424201dc30705ea412a011c02f0046005201bc6010de2481a01ac0011a9e0f5c4de4025804a065c66c956503f62b12012c5730ada2af4ab2811a804700bc0108025001200dc396873100761e2401a8023008e2c9c0dd94a109c611fc0ef820101320124068804f214e03641c780d30dce1b4c36b8c2f199215c42f1808106ca01f442d885f19b247ac47884eb0a9a56149764049967e06641e48189036d011e00481e4806b00ec0178035004900ee004802f004a19148f981e50422019a01bc02f004a49f43f386a5006b002459381e50f36084404c8cb0805f2484012802f064a16ec28d8731268200d401b801b0f560ffa01bc0550cce02bc6ec4035806a00bc2dd83250a36009410481a0806b009401782e50b76194c3f0832524364a0c1ff872d00421cc423e851b0c8a00d4332801a806b08346b2402f8076299c017807b02160afa017c025169200ec01a802f0fc200843229253022a1cb4398851b009211f421084c9006e4734218403b804a00bc01a93410036299c0578fe905da3f4a01ac02f004a00d4941808e806b00bc01a8234806f1d2caaa833d102500d60a5802502ae058ca1a802f046601ec085856d0aba558c65b402f80422d1c747872d01e100a63f081c506d10096005864d0029006600c8fcb0eea3ef200cc75f0eba3ee2002cf0705ee427a000c01b000200bc0e3800502860902002c1c7003618fca5981448003006c00c8005222e0a7c0009175005e009474e8127025a3e6c7a889a506a642f401a84f500521c8c36986b7019500a60029117004a3a740938f9b000200a48ba4035817203cc016c04b00530d342dd40258032001488b800122ea00bc0128041005215dc436835117c63382014c02500820064002829f000245d4017802d1f360194014904321be079c2c0835504264c92016c0250032001488b800122ea00b428a916506da0dcc3b8916f17c62f6484085bb217a094c1a5888d22ba48c4368914a805b00640029117005e162c2698ce0804b001488b800122ea3d441948123069a3e6a00cc01b000245d4002911722d604c47a8812b1f3604cc74e901b06aa0a7c0148041005e1a0c82184f506e608dc2b8916f0032082c1099325027a133c15c91650c5a420200cc0b9215a0d3495985bb099e2dc2002c1c7000245d4016802500323d4400290bd000245d4092812122d63a7401b8311056a2f8c8b7833f10c24574000917517c645bc36590ed008a02c402f823d0cde127c13788c5129219ac33b86751136228420582cd07b2438463394b71f8645dc01a883b22960ebc3e3878f030a0f4a01bc001006e45d2012c019000245d40178b49004a3a7415a8037866a0caa012c0191ea200048ba81210059006601780191d3a00945a4803b056e00da01dc02f00323a740128b49000a42f48a5828f000245d484082c300620cfc1a0915d1f360ebc094914322d6226c306888f22ca1abcada4025800a42f48a5828f00b600048ba833521da0c74840802522de00ec7cd833d22ba0ebc135889b111e1d1201dcb9502524594306916a806f21b400c8e9d000a42f4000917509ea0d047cd8723025214548b5402590e258f44464019800245d400290bd005e006c0128b49067e) (q (ReplayFast.packedGroup 6 0x400680c1025a05340f2825d0da601f407580e502561ad4ae4851f23d2049498c85bb01be0eec1a584e1097e06c2095c001018204b4076876b127101f609680ed01820004006807d0256487c3b68938829b0304333801a825b0304070412b8002444c1bc82eb12de43a2070d2e7003501f6076800d0fbe0de403e84bd2c86106a060c00d01820564000872901c2029c07c894102f603e405e87c281c3003402581fc81834b7c00d407d8fbe00040ed8938801b006c006806f968e0382006c06f064a01f40069469001a03b403780c1012a07a410084bb0259003603e811d0019030603e800d018204762c3801a818301f4037800d0182053412d40c180fa0594060865d00350306006806f00fa0c9435e811d0152030208ec06f064a55a435e811d247e0d6a08ec07d00de0c94ab481ed0d7a003409a86f309a20d6c388874d0af2187203ec06f001a05b408e812b00fa088c00d407d864a48642fc92cf00f904ae08e812b0a3a043c006411d801a04ac0378169023a03b20b4c3e51272080425b812d9c520ba4739412b825a1c6c03783e502d207e40768939025612dc100cf4b05d2439a0ffc6970e0507e6006810f03db18fc00d416980de58cc192412d80de0c94b19806a80df0034037812d00d605a41a29633027907366ad8e010976381a096c06f0e2e003400d85870b0a03b491d89b10d762e443b881e8823b1914087d2e5003501be3588717001a01bc0b480c1a476029e2c2801a80df01bc061864b0d620d34191801b00e320cc082406f801a1ac438b923b00db1614005400d813e07340fc801b001a1c5c061834d05c2548c070400d813e07340f6812d03f2043c1ac85170a12006c32785810aee0c9412d865d03fe1af405380c104160474038806d001a01bc13182c50f9a53920ffc01b016b3a3c05a810483f719141c587fe83f3027c0e68329069a00041b68bf0821f027c0e6810f0652030c00ec01d0035043e04f81cd03f20c9438b834512fe0344087923a825b37cc0968d8083f31af491d8713003658cc31f8e8b0b5e07be02a83bc83db0db473e4035823e01ac01a886d0a3600043ef82eb0a7639ca0eec0010fbe0baca868e72806b047c035801b006a02e440d851b2366000407682fd0d26077201ac01b024e047c7ca8f99097603b48d9886c805704f40ad81d509ea2ee40008617006a0cd48e9802b03da277474d90bb22e241fc9e486a928c100d621a8035070d07b63a78e9f217e58dc8b341eb9c92406425d901483d3341473e41e79f3212ec7ca41a3834610da0b2c16503da027a0f2c1e50eda1d4c88c41e5a2261d548b641df83be07944958e7c83cb0a8414a8e5883bf3a348388297221107763ef841b097641ea0edc37905fa12dc83d41d79c723e0c1428f7c83a33a7c8b384bb22e1048e73390b7097642ea035c4db00d603b2065c84f04b1024e049819b0ade032c0ad815302ae136c0768123039e12dc81041cf8126066c065815b02ae409a091c0930336032c0a981571c99032e049819b019638bc0ae8ee28197032c78c832f03a23c22065cf4f012615bc1648101174238bc0658f6309b6048a065c0930196066a049c37d0125032e0b18ee281270c7404980cb1e11048e44e80ec81970c7418f8f691e9e0c4478c81cf1156032c188831d1e320c7c7b481cf115224cc7a783d907ba0f7c7ac8f39070a0ea419e833f1d863dac02f86cd04e5024e0cd831d1e9e048c78c831f1ed20cdc7ac83dd01260b3c9cc8f6b06a63b0a0e8cf41051e03420e7c70d1e9e0e5c48f83dd1d860cf47ac4177897603b204fc177015a002c04f880b1525072e2fd80ec838f18745118256838b0d341a08324830306040568b6882f72c14056817a830f2ecc0568186838717ec26b41bf8b76054c195401580d60f3408084b5097a081c7544009801200520cec009033906f60048d3a814b0024052405d80120172077c00901dd020e00480828377002441c41b780120ffa0d6c0090f05069e004840c834b00241d9419f8012067a0d1c009142d06860048234833700245a44197801208e20cac009045d064e0048d26831f002465c4189801232ea0c3c0091a5906060048c0082f700245a6417780122aea0bac009194505ae0048b34829300245eb41478012330a0a2c009038504f648e82c101a104c629c84bb013904ae29c8e7d0ec23a7a092c6011869048e0048b490621046e8d980ec822b00240858cc082230414084ce8f02d62d1a082c009028903ce079800a82071f8459794fc81e73a3c5a386b9034501260048049173103b600481030fde03cc07680ad174e050c0054103904a03b2079c81f01db002465b40e7888e2d1c74786b9010d036e0048c6916910346068800a81b317ec2c3887481a303440048d4281a300245b780d116ea050c40f8b7681a300244128b6e8197234420440418082011443440af8c3207ac32a406590d21cf42dd406380ca018c00040ab8016055c0ad92f08147002468f85670ada085a03ec0090466096a005c009001601f469a87e11e7649f4396808508fa48ac0518d83118d028e004807d001634d43f0927d0e5a021432287fb01e2002403e800b0156008c69a80a30c9a006c16c80af0a82191460f40ab801201f469a800b0fc23cec93e872d010a0442051c00900fa34d400587e11e7649f4396808508fa) (ReplayFast.packedGroup 6 0xe40248005003a182c02f401b8c0221d400d405f8012003403580b30246017c0a781e680bf0024006809f010201fc06780d301ae02fc8b1805f1f3243ac1a0833d03a21c3c9e4889b08160b541ec8a450bc2156c7e0819122e502fe004800d09763e541a0875703a102ce059819b04fe027c06b80cf017e42dc7c190bb215e1a841a08333067a557485f909f216a238447486c90e1e484c49b82d50dde0f641f087c72152156c86040bf833609fc02d80bf1f3245241a091712792228442496410bc23f0205fc05b033609fc04f80d712360f5c4509145109259042f08fbe8167047c0a78f951f3209247c1401d80720124004800d0242027c00e80bf00d6058c0598fe1024220bcaff40b3801a027c00480b300d502fe01c8121013e001405f80cb801a1af415b811d014e07fa05fc005001a026615b808f803620cc29e401d800a00341c08646800b006c004801d00d6001400080490072003404780ed0b0e027c199809900be048406b8a00811f0074002800d007200240478f4b017e030604f812106663e5205fc00900d60034059c16303d5023e0248009003a048c0028039001a12ec7a7805f011e0a3c8a4408f801a01f61c080d080bf027c09083331f31007635b800d056e098c007801d000b006c0068005056e066c02f8163106d017e00480390002017c1e684b701c203b2002c0090002017c0248005007258dc728405f9e960bdc8734049801a0aa4197819b0092017c0b18b1880bf0034004806b0d6e038442e404980920032028c4b7274a08ea024c2a90b4900e602480e3007200240068e4902c6182c03540399c52012473980b301c644bc0048e97001a027c0cd80d704fe0adc1548e9b1cce3a3436580391c720d0419e8e9f1d2a1c3c1d7826d1136102c47182d507b2014455b4039801a0124071819b056e3a6c1548e670d96002474b86a11d1a09fc714809f01ae39cc059823f225e11e401c91ef00be226c44f920911c620c4464848b00fa3a7c19f8e95075e023c7448ab713be05cc75085991c7d023e2cf80091d2e178471f88bd030a3a841e987c123bd01f6471840b047e002474b84790e1e1efc33d83d907263a24028c5e10ab638fc45e8ea08093002474b8e29007200341998e39011e0cd41978e9f1cce01240cd827f056e378472c4049801a01441998e39011e1c5c1978e6700be356c6ae81ed066a3a7c36683311d2a095c27a86b11c5202c40048e970072047caab807d252e3a640b386550a620c8c083885710aa24cc367827301ba02b40c384250302088c024407d80fa0032047c00d066a118474f407d82c63922028c00d066a0fa2004c00d00120004028819b00fa023c714912f0612396415b8e9b066a1d3c74f408f80fa0034028819b0012000404780bf06560adc3b18f4e817f023c03e800d0012000404cc3350ea23d4a047c051013e0024000830902420264006805103360cd41998f7d056e023a04cc0510012000417b807d001a066c19582b70ec643aa03ec099001a014403e8515009a00248e9809f070e16fc09485a70531026603e801b2366026490c407d90da0146004800d00a201340ad81570036213c065807d0d6a526c05cc50f09cd01f600095e9066a16fc3b2843480a358cc004803580021da4006402f82c609f2004d6330d7600bc91d80b900fa00d40048051092224f407680a9022a1ba40134009801200bc0f6810f272100be28981f300f9002600680090fc202fc004800d14ce027c05c80350d7658cc01780e301f6187434b8073080a132c8f440bf86820cf440840b980fa00d435d800d06665034289848d01da02fc05c809e817f01f435d800d281a1234289800d065e0e042b780be80fb00d435d800d00fa03b490c84970a26008c199832f0172027c1c080bf81a202fc4ee40b98ae202e474c40bf8e0a20cc00d40b980e615c47cb4097a13e0bbc783407d806a1aec070851309964d7c006940d0c3a101203bc44903de1fea039c12902423d3201ac52104f61a5c2ef85d903da043c039402d89021b8a006c00d005a00d402685210d76463436d80f9063602ec05f8697090206ca01ac035003500f60d68554806b02e4035807d0c9e00d4016800d03da00f434686970da61b6407580e50a22008c4bf88d90716034403b813f069248cc04b85c280ef01dc314403d807a02e601a800d02b200a646a8029020901f63278035005a0034121804b0d7a01f40ac851b0b0e235434b923b01f203b40f68481015207348c7407d801a00b4320806b007a1bd437980438206041201ec06b005a21d42fd85fd29e100d600d800d006a21b401e8939023500f61b6809e806b00b40e9800c805b00d4016800d0182044c01e81e9017203b2016c02d00fa003428a886c806b00340608113007a00b403e809f006a010c28a811902aa049c0ee4113801a01f4436800d005a145403e809f018213d498c800d006a044a060c07d013e0db42dd80c1068e446400081250e9e106a092c1df005a003403e886d01821b643ef85bb017a1c6427a800120b20464888829f2a6a2254474897d22361acc11040c192fe0af406840b9801a00b403e886d0b02006a016c07d013e0004006869d0172030434985a70fe21f7c026802d0266444488c8649068a23844bf8eef2145037e30d83148183003403e809f0d3a02e4349837880fb)))) (q (q (ReplayFast.packedGroup 6 0x23e02f87fa806f13043f080370209022e972800a8113129402f91b90a8e30ec30e408186660cd48dc407f894a19440cd806b056a0adc09d85c918e901ce005854f25cd00e62af856b007202b40c9406983ee591a02bc05700e601a48884077882a01a410c8f4e80cf019c13b82ca80e7015c034830b224501ae0cd82b5056e136a01ec54f0c3a00f49bd806181da028c2b181a480bf18fc005405b82c20ad40cd405982ae078a02bcf291ec20c047a540519eba38b47b184db02ed0126114809e807f0bfc182905c807315ac2af8ba8806b1ba408a403382ba58aa018c9cf22f900ae01584bd096a39741838ea88057007418387532131007675984b722fd006e25e84b51d520bd473a400d89b600540764009a25a12ec8924005a23e12ec893400180120004006801b000a266c88e4009800a0034004801b133601ac0ad81d28003002400680050036266c03580010d7a146c30e4001801a0014004801b133601ac0ad833f06820cd40cd82a904fe00041b0801d1d2e39cc7338e9b08f21a9c11f870d016e1b2c86e889b0816238c33d82d50ef20f6455b855b29a23a8471f87291179007600d80050c1200340028335003600244cd806b02b6066c154834100020d8419f835d0d021b040448031006600740154033a28a58dc8574031a1ce58dc84f401d816e0072015c01b000a0034004899b00d6056c0cd80890d820aa444d891b0246430407687c712b6045200ec0010e1a022420588e305aa0f641f0801d0d2244da00ed637013642a4a688c988037003400d833b001a001400d8335003a00ac58c8157001a001400d833500f500ae3588072803b0014004802b00d5006e0028009003a01ac015800d065e006a00ec01b0012003400e819b04fe0ac40188e971cb23a7c733803f0d5e0ccca058e388063003400e819b056209fc00d800500120cc41998035177200cc84191671f3a46148a690bf22be00c402c83af28c209aa019c19b04fe0ac419980351772000419880bd059203341b1870b007241ec6e18dc7061a3df4838903720f211e401986a7115e016436693c9075e226c44f88a10e421c6443588c910923ebc0e09641096612e41e983cf0f4a02b44338171031900e60cd827f05620ccc01a8bb900021aa4018803900b206bca05819b04fe2ee40009535112a212405e871906620ac46ea8fb1215e42d4b2084b10662066c158886d040a146402483b500ae042c0ba40498d0602f41f784f102fe0e640f880db015100e60188f9500be3e0a01ac09f017a1c6401c80010e2e1ac491d84f5009204a47be80351f390126adf916120fa42e48b68de11f2d00e6392803920fa575c09b916c807304a47be8f9d078a00d67ca8be71f05007600280ab0019006e0028009001a006c00e80351d3e459c01c8157203900e63578031033621b413f84f50a3645b425b88eb090d00d601a800500f6001400681570eba405a01ac01d000a2ee4006401d803a0b9a00dd083003600763a8800080370014006875d177241f2002c0090072001401a801d009201447be81210162018402d806b286a1ac400d903700e6089c0e4827f011d006e002800900a241ec01c806100b650d425b80ed006a01ac006801b24d1016e028800500c2007401c80491efa048404f805b0019018600e8039009200140288f7d0242027c006803500c21c5c1c0832f01a22774053825680c3007401c8049000a01447be8121013e002483d907d096e07b408780ec80a30144068806107020032030c05100c2012400e8039001200144d5800d013e0304090832f06620cd43578f831f223e4c7ce9461129d014601a80610e2e012400e8039001200144d5800d04fe0a14126819b065e0cd44ee81d7216e42fc12b80b109ea029c02890b880c30074177803900c20a6c8714061803a00e4024800501f6048404f82ef0012439c35789ab001a03a4a1a805b82c658ba024c01d0072002400289ab001a0ccc19c81c5067a089c0308049029e027c0cd827f00b60bbc04b90e700bf4f24357946080b709fc06791d5135641ec823903708f21c3c02d86cd2792226c205883105aa05bc1ec83e120ce017c33d87790749017e3559203210901260028035001a0ccc00e8039001201aca1a812f0092027a00ec00d003a3afc19c8039000a3bd4783828500b6007475f80091e961abc4d581c51ea61b34a30826e803b00247a580051dea1abc01a80391356003400e811f033609fc02f80ed09763d3c358821b1e0e502c7a9833500e7008c30e405f801a007408f819b04fe00e40048f4b000a3bd43578035135612c402f82b11e0e23ac24384f50e36502c7a9405f801a007408f819b04fe00e40048f4b000a3bd435789ab04aa00d40068039001200147a58ef5003a047c7a7805f1eaa1ae403980fd111a225491888e91236557404d8f0709ea167c19d923b03da1fcc38a807680bf1ab479e401d801a027c00e809f001200d4006806b00930e040474035800a00d200ec1631dbd00160028009001a007402f809900d50076006836304960014392801d061e22c4488803900923c1c02d823d00123d2c01984790d7a066c13f82b71e9e3cf44a8891b09761b2c35084f511362284451923b11c6212448b87090136022cb2086ef0cf618d43c582da80bf001400e803900123d2c0658f4f09760474076401d801a) (q (ReplayFast.packedGroup 6 0x448200ac05f0115004e02f808b000e004c4348015001a03b490f8057002e01dc2dc8001036e017c9a24017896a12ec031815f00ce000200ac0132c8e001c434805f2c6614aa009c05f002a001c0068151000216ec02581b7000e16ec02f85eb2361004684982f9224d0036014800a800f003400b8013003a001c01181d50b7d001e00e800d0022001c0138e050002054c0124007801a005c009801b0022007c00e800701da385401281532c6600c2013c00d002e004c00d8011003e001c07682f51bd20094376807c804b004c008801d00be21b40ec963301e9007e87e918305ea45a2008c01d000e004c008815b00de163a00ec013002e00341e68007002201bc00f858e8037004c00b800d0dce006c00e832b056e00aa00ec99b00460752003c013002e009c0cd8007056e0092003c02700260044003801d00de163200ec0270336005c009801d06560ad40038581006a180c0de85990d4900d60cb962a803b001c00e81d4800f009c0cd8013002e003402f83cd0b7e01ac062872f10da3e0400382b50d86037c287918f017600da013c013002e003401380590799009e009801702b6007e0b1962a80370f344cd85be8027005c00d8023174200040038085001a182c55881b72c66007c07680130a123fec0138163034200ce02a802f81ce0412013c0170036008c5d0800d156258cc305801f01da004c03680ed002e00442c78055006a57fa00fc0170036008c30585e9018a00762c0800a8037005c02f86970bb2006c5d086bd000212042f4860b036e58cc2f6801d018a4ecc00f804701dd007e00e934b0015007600d86bd2c662e843058ab10c3a005c008800d01da004c2c4858b02c601541b481048037005c02f800d0bb21a5c00e801b03350076005838125ca03440768e6b0dda00cc013401b802e0044006805f070221b4a1a858d0b16015499681050212039c2288195014206dc00040178662091c00580550221005605e83a08027000400a805105e639da008c0110025005601d9168802300441c080d1002a003c00d800d02a6056c025801d065e020400b832c803b0054025801102b60e04068801b001a16fc34b801f1cd603b43768032802700441c080d10036004c00e8697003e39ac008838101a2004c00e800d0036007c07686ed002a009c0498045000200ec17981631fe1007e08b857d0111007600683cd0afa03b4376802a802700441c080d1022e0054007801b001a0cd419794ef01da1bb400b8013039e26c40228001061643248aa828f1d65004e00d8015001e00441c08117066a53bc00b80d101da1bb4197800d003a05840094017802e095c047401d803a45a2009c1631e6d0046005801b033600540088013001e003402a8115003e00bc1988110805f21b40cd80110026003c01784c30af61bec0e383cc805f21b40cd802f056e02a412b832a805f21b4013921f0b5e042c04181a31ebd007e37384c30dd203b200ac01b001a005400f80ed005e066c436803d079a0cac02d8591056e000402a8035020100f600d8015003e00bc436800d007a50d42c880550bb204143a581091d1e48ac19e8d4b01e100f600f803d0016013e0768055006900f600d8015003e00bc0cd82b500020adc436800d007616440cd8055022a21b415b82b50d7a1874154827f0a5e00f478c8e2f1e123dac36693c91146246440b8678807b2094041403b9ec60bcc87e402f81da00341c080d10dda00bc34b8e6b0066123c013403397721904027402f801a00ac066815b0b7e00ec049402b801a0f34195805b00760404000401f802a006c006801f022e15f4086808901f20f3200fc01500360034436802b003e50d2015c01b00fe007e2bd800a802b006c0348014803b424c1828f62802b0ccc198832f066a091c00d865100be15342e285d70b9612b400a94d7281a1ac400e87e10fa2041200ec01d0c55005600d801503aa0ccc19a801f005e006c0ea854d094a33cc35280ed00aa04549be86e9227d007e19a83330a9a129407684ab003600540ea8247066204e402d8c1b0002002c2bf8055022a1ba400f859910ca06542198090803f017c8d881b6803b099c171401b803615dc005401b801620cc00d8104801b01cc076800d0ae2027a00dc74b10ea2f2c1b44015866a0ccc2a4400d8036003403980ed0a9e017c00a80610d7220cc7478104802b48ec38a861d0a9e00f42b18559002a15242a2814b0cc1006e006807301da007c015921f003a00ec00d8153006500ee2d68178805703b419581bf00020e1c25b84bd086a590c01d401d856e0ad400dc0010036224400e84b705ea43e200fc335001a01cc04780ed0ab2158c2a7800f003e03240c580158712064a006c0730a9e021c1a18097001a07ec19a8015005622d489f402b81da153c0ab8153028203ac0009555005610c435f80b8802b153c0438343001a07ecb1986c10c1214b2006c0970a9e021c03980ed0046003415a801502ae58cc0dc4015804603b4b198014801b008c2b7829106e2003204bc54f010e0d0c0478023056e266c13c408f80be0e82043c00b010e1f842a789571d6e17140a591d7012d021e398808500e6153c02f808f0c4e002c4198eb714ae4b3c0ab936f11de301c008805303e2008c1f580870209023e2a7808f09d621cc005408f811e1cb404280f1012f01cc218854f00e1) (ReplayFast.packedGroup 5 0xe005805f00060044327800d000a001c02a81150026003c004871705c2031c2b486550f2a0bfc6c3401380be000c0088055022a193c006883f0d721fcc0d58654801f1f240038005001e1312008c005000e0c94007c17d0001000e000817d0fce003400380050006027c1928b910e2e003c0da800b002248ec35d86b9002a525425a80ed111200e2008c05f000a001c09a800b01ce003c41981b5001a2e443f380010006027c008809f022a15c437580ed01a24afc0508194802306d45c8832528ae03dc05785b70a1a15c43ac80ed038607d422c888a801f1f9c02f8005000e0c9438b800f00ea48ea007c00d000a001c5c880f7000614247fd819d0b02013a006c007000a04d4000800300be1ac42dc80f728ae0c9438b800f2476142400682dd07da3fec0ce80010006001c2bb80e7215a4a241af82b30db20154543400f800a001c3588135001a002c2638070801b001400380010b720c94a2b80f700be19543f980b5001500160008003000a02f43994005800200140be802280030034000800700be003c3fe85bb017a0e2a007c00d0002000c02f800f0d3201ea007c00b001a000c02f886d0a3614441fa8665028a57642e080a4801b002c003800110d20c9438b800d24761ae405a400d80160154003800110d20c94a2b80f700be00340048654801b001c0008869001a142407b813500063fec019819c801b002c4198007000221a41928003013e023439880c3048a0d3419181048003000c000853b0002017c00689b10ffa0e2c00786e0801b0004005824300be58cc37080551aa2003c017864a8003002c006805500010036003800d00161b8402985af06521af402f923b0fca1fec02a85f48003001c006800b000214e4194872d236603b40088017013a12ec02180948023002c001805f020a03cc0a2400d80961b82004c7e10209001643680038006017c00592e500aa010a001c013001a00240ac8151000609ec290804d0d76184426f85d1094e1b6c02f802c80070034004815102b2004c0038ab109b603b400080030022001425b8e8305f23982002c7dd2241000e26d80ed0002000c00d84bd0fa6001200dc7db0001000e25a84bb00050026004800a802f1aec289923a802b005401f83f71e5100567a5907b05f64442004c0150026001c00b8b9100be00340048833022a1f24262400981da2e44192815f0b0a197409e898d068e540c3b8875700123a1a00bc00b01b200740058013000e005c2c289b10036025200bc0ed000e20cc967811524321ba400b401d82fa004a00dc00101da487c4d88130802f000400d82ff224e005c741401b80a222747174017896e))) (q (ReplayFast.packedGroup 3 0x6a004c0ad031e00040048007800e0622004c00b0bfe02b400481490aae16f49c3818300f206a495c8174800f0174010800f00150006056800b001a045400085ff0092229c40b8146800302b421b818f001a04540008017001606640cf800710ea00640e586e90ac63f2459786d313e9001e00580ad000e00544c78188801b00340054005800a017200dc4e50a164d9428240038a52000a007c63f0e96003a00bc37d013d00562bf809e802700041ea40118002241a007c00107aa52ca006c14300b90026942800a800f03b42c3809e800b0004326400381fe000600080070006010402f87fd0d4a1f943f385eb00c9) (q (ReplayFast.packedGroup 1 0xc5a387470025000631c80ad086e063c000856b0012067c0b585e7000e03542c9800b0c7e02b42ab81490022069c0f089f7076e1e2443b887d11fa) (ReplayFast.packedGroup 0 0x1bb000a002c000802100ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35831 : (runProg 6 (evenMask 217) (s35831,get4 s35831 0) p35831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h87 h90 h92 h94 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7338 u16 16),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),(R (R Z4422 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1522,Z5270,Z1522,Z1522⟩,⟨(R u107 Z2276 107),(R Z6574 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z160,Z3460,(R Z7457 u94 94),Z160⟩,⟨Z990,Z4750,Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5453,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6823,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z305,Z3680,Z7623,Z305⟩,⟨Z1110,(R Z4911 u78 78),Z1110,Z1110⟩,⟨Z1964,Z5695,Z1964,Z1964⟩,⟨(R Z2676 u120 120),Z6943,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z455,Z4012,Z7827,Z455⟩,⟨(R u87 Z1233 87),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2086,(R Z6066 u94 94),Z2086,Z2086⟩,⟨(R u113 Z2928 113),Z7083,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3274 64),(R Z7378 u16 16),(R u65 Z29 65)⟩,⟨Z811,(R (R Z4458 u26 26) u90 90),Z811,Z811⟩,⟨Z1585,(R (R Z5340 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z6717,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z187,Z3505,(R Z7502 u92 92),Z187⟩,⟨Z1006,Z4790,Z1006,Z1006⟩,⟨(R u43 Z1789 43),(R (R Z5587 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z6854 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,Z3756,Z7668,Z354⟩,⟨Z1137,Z4946,Z1137,Z1137⟩,⟨Z1988,Z5754,Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z6971,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,⟨(R Z1302 u90 90),(R Z5159 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2175,(R Z6234 u16 16),Z2175,Z2175⟩,⟨(R Z2996 u90 90),(R (R Z7178 u16 16) u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z7411,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,Z5374,Z1610,Z1610⟩,⟨(R u109 Z2360 109),Z6758,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3557,(R Z7537 u94 94),(R u65 Z231 65)⟩,⟨Z1038,(R (R Z4831 u26 26) u90 90),Z1038,Z1038⟩,⟨Z1862,(R (R Z5614 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6895,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z382,Z3823,Z7708,Z382⟩,⟨(R u87 Z1184 87),(R (R Z4988 u26 26) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2038,Z5804,Z2038,Z2038⟩,⟨(R Z2813 u23 23),(R Z6996 u92 92),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z579,(R Z4168 u78 78),Z579,Z579⟩,⟨Z1419,(R (R Z5195 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u107 Z2226 107),Z6304,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,(R Z7260 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,Z7429,(R u1 Z102 1)⟩,⟨(R Z931 u90 90),Z4648,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u64 Z1634 64),Z5407,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2483,Z6788,Z2483,Z2483⟩⟩,⟨⟨Z272,Z3632,Z7584,Z272⟩,⟨Z1093,Z4868,Z1093,Z1093⟩,⟨Z1889,(R (R Z5640 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z6925 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z398,Z3886,(R Z7776 u94 94),Z398⟩,⟨(R u87 Z1200 87),Z5048,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,Z6006,Z2060,Z2060⟩,⟨(R u56 Z2850 56),Z7018,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u45 Z628 45),Z4274,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1477,Z5247,Z1477,Z1477⟩,⟨(R u43 Z2243 43),(R Z6416 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7311 u16 16) u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3220 64),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u1 Z11 1)⟩,⟨Z750,(R (R Z4430 u26 26) u90 90),Z750,Z750⟩,⟨(R (R Z1541 u26 26) u62 62),Z5279,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 Z2301 45),(R Z6586 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z164,Z3465,Z7463,Z164⟩,⟨Z994,(R Z4758 u78 78),Z994,Z994⟩,⟨Z1755,Z5478,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z6830 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3707,(R (R Z7643 u92 92) u94 94),(R Z326 u23 23)⟩,⟨Z1114,(R Z4916 u78 78),Z1114,Z1114⟩,⟨Z1972,Z5710,Z1972,Z1972⟩,⟨Z2681,Z6954,Z2681,Z2681⟩⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,⟨Z1241,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1241,Z1241⟩,⟨(R Z2096 u120 120),Z6088,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2946,Z7107,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u56 Z3284 56) 64),(R Z7384 u16 16),(R u65 Z34 65)⟩,⟨Z821,Z4472,Z821,Z821⟩,⟨(R Z1597 u23 23),(R (R Z5344 u26 26) u90 90),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2327 109),(R Z6722 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z191,Z3521,(R Z7513 u94 94),Z191⟩,⟨Z1016,Z4794,Z1016,Z1016⟩,⟨(R u107 Z1819 107),(R (R Z5597 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6865,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z360,Z3763,Z7674,Z360⟩,⟨(R Z1145 u94 94),Z4955,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1993,Z5763,Z1993,Z1993⟩,⟨(R u56 Z2750 56),Z6975,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4112,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,(R Z5165 u78 78),Z1360,Z1360⟩,⟨Z2195,(R (R Z6254 u16 16) u92 92),Z2195,Z2195⟩,⟨(R u43 Z3009 43),(R Z7185 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,Z7415,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z5379,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6770 u16 16) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3585,Z7557,(R u65 Z239 65)⟩,⟨Z1042,(R (R Z4837 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1873,(R (R Z5620 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z6904,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z386,Z3842,(R (R Z7736 u92 92) u94 94),Z386⟩,⟨(R u87 Z1188 87),Z5009,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2046,Z5831,Z2046,Z2046⟩,⟨(R u87 Z2832 87),(R Z7001 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z593,(R (R Z4202 u26 26) u90 90),Z593,Z593⟩,⟨Z1423,Z5203,Z1423,Z1423⟩,⟨(R u107 Z2230 107),(R Z6316 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3070 64),Z7278,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3412,Z7436,(R u65 Z117 65)⟩,⟨Z936,Z4684,Z936,Z936⟩,⟨(R u64 Z1643 64),(R (R Z5433 u26 26) u90 90),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2490 49),Z6798,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3639,(R Z7599 u94 94),Z285⟩,⟨Z1098,Z4873,Z1098,Z1098⟩,⟨Z1913,(R (R Z5651 u26 26) u90 90),Z1913,Z1913⟩,⟨(R u56 Z2645 56),(R Z6930 u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z402,(R Z3980 u78 78),(R Z7782 u94 94),Z402⟩,⟨Z1215,(R Z5066 u78 78),Z1215,Z1215⟩,⟨Z2064,Z6034,Z2064,Z2064⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7027,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4310,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1504,Z5252,Z1504,Z1504⟩,⟨(R u43 Z2247 43),Z6428,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),(R (R Z7322 u16 16) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u128 128),(R (R Z7358 u16 16) u92 92),(R u65 Z21 65)⟩,⟨Z772,(R (R Z4440 u26 26) u90 90),Z772,Z772⟩,⟨Z1572,Z5297,Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R Z6594 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z176,Z3491,Z7470,Z176⟩,⟨Z998,(R Z4765 u78 78),Z998,Z998⟩,⟨Z1772,Z5491,Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R Z6843 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z333,Z3713,(R Z7653 u94 94),Z333⟩,⟨Z1122,Z4927,Z1122,Z1122⟩,⟨Z1979,Z5729,Z1979,Z1979⟩,⟨(R u113 Z2708 113),(R Z6962 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4052 u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1266,(R Z5133 u78 78),Z1266,Z1266⟩,⟨(R Z2101 u120 120),(R Z6134 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7128 u92 92) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z7398,(R u1 Z38 1)⟩,⟨(R Z825 u78 78),Z4504,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1602,(R (R Z5349 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u45 Z2331 45),Z6727,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3533,(R Z7526 u92 92),(R u1 Z195 1)⟩,⟨Z1022,Z4801,Z1022,Z1022⟩,⟨Z1837,(R (R Z5603 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6872,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z369,Z3769,Z7682,Z369⟩,⟨(R u87 Z1176 87),(R (R Z4979 u26 26) u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2006,Z5778,Z2006,Z2006⟩,⟨(R u126 Z2777 126),Z6979,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4130 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1371,(R Z5172 u78 78),Z1371,Z1371⟩,⟨Z2203,(R Z6272 u16 16),Z2203,Z2203⟩,⟨(R u107 Z3033 107),(R Z7206 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,Z7419,(R u65 Z70 65)⟩,⟨(R Z905 u26 26),Z4600,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u87 Z1618 87),Z5387,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6776 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z258,Z3602,Z7571,Z258⟩,⟨(R Z1065 u23 23),Z4856,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,(R (R Z5627 u26 26) u90 90),Z1880,Z1880⟩,⟨(R u49 Z2591 49),Z6911,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z390,Z3854,(R Z7742 u92 92),Z390⟩,⟨(R u87 Z1192 87),Z5015,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7005 u94 94),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z609,Z4220,Z609,Z609⟩,⟨(R Z1435 u26 26),Z5210,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2235 107),Z6350,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3099 u128 128),(R Z7295 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,(R (R Z7444 u92 92) u94 94),(R u65 Z127 65)⟩,⟨Z960,(R Z4733 u78 78),Z960,Z960⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5440 u26 26) u90 90),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2496 49),Z6806,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3654,(R Z7603 u94 94),(R Z294 u78 78)⟩,⟨Z1102,Z4880,Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z5660,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,Z6935,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z408 1),Z3992,(R Z7788 u94 94),(R u1 Z408 1)⟩,⟨(R u56 Z1219 56),(R Z5079 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2068 56),Z6046,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7032,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4320 u26 26) u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1510,Z5259,Z1510,Z1510⟩,⟨(R u43 Z2252 43),Z6442,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3151 109),(R Z7327 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3270 64),(R (R Z7365 u16 16) u94 94),(R u65 Z25 65)⟩,⟨Z776,(R (R Z4449 u26 26) u90 90),Z776,Z776⟩,⟨Z1578,Z5304,Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z6713,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z182,Z3498,Z7480,Z182⟩,⟨Z1002,(R (R Z4786 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1779,Z5498,Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R Z6850 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3721,(R Z7657 u94 94),(R u87 Z342 87)⟩,⟨Z1128,Z4932,Z1128,Z1128⟩,⟨Z1984,Z5742,Z1984,Z1984⟩,⟨(R u113 Z2718 113),Z6966,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4076,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1292,(R Z5150 u78 78),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6186,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2983 126),(R Z7140 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,Z7403,(R u1 Z42 1)⟩,⟨(R Z829 u78 78),Z4524,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1606 87),Z5362,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2338 45),(R Z6739 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3548,(R Z7533 u94 94),(R u65 Z221 65)⟩,⟨Z1031,(R (R Z4827 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1852,(R (R Z5609 u26 26) u90 90),Z1852,Z1852⟩,⟨(R u113 Z2553 113),Z6886,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3800,(R Z7700 u94 94),(R Z378 u16 16)⟩,⟨(R u87 Z1180 87),(R (R Z4983 u26 26) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z5789,Z2021,Z2021⟩,⟨Z2787,Z6987,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),(R Z4152 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1409 u92 92),(R Z5182 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2216 43),(R Z6286 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),Z7232,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,(R Z7425 u94 94),(R u1 Z89 1)⟩,⟨Z921,Z4628,Z921,Z921⟩,⟨Z1627,Z5398,Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R Z6784 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z267,Z3610,Z7575,Z267⟩,⟨(R u87 Z1071 87),Z4861,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1885,(R (R Z5633 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z6919 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z394,Z3868,(R Z7770 u94 94),Z394⟩,⟨(R u87 Z1196 87),Z5028,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u56 Z2055 56),Z5978,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2846 56),Z7011,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z616 u92 92),Z4236,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1466,(R (R Z5241 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z6404,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7302 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3452,(R Z7453 u94 94),Z141⟩,⟨(R u87 Z969 87),Z4743,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5446,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2503 49),Z6813,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3671,Z7613,(R Z298 u78 78)⟩,⟨Z1106,Z4897,Z1106,Z1106⟩,⟨Z1955,Z5686,Z1955,Z1955⟩,⟨Z2669,Z6939,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4000 u26 26) u90 90),(R Z7794 u94 94),(R u65 Z437 65)⟩,⟨(R u87 Z1228 87),(R (R (R Z5089 u26 26) u78 78) u90 90),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2079,Z6056,Z2079,Z2079⟩,⟨Z2893,Z7069,Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),Z4350,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1516 u94 94),Z5265,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2272 107),Z6474,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R Z7334 u16 16) u94 94),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R Z7339 u16 16),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),(R (R Z4424 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1527,Z5271,Z1527,Z1527⟩,⟨(R u107 Z2277 107),(R Z6578 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z161,Z3462,(R Z7458 u94 94),Z161⟩,⟨Z991,(R Z4752 u78 78),Z991,Z991⟩,⟨Z1731,Z5454,Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6824,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3683,Z7627,Z309⟩,⟨Z1111,(R Z4912 u78 78),Z1111,Z1111⟩,⟨Z1966,Z5697,Z1966,Z1966⟩,⟨(R Z2677 u120 120),Z6947,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z459,Z4016,Z7833,Z459⟩,⟨(R u87 Z1235 87),(R (R (R Z5119 u26 26) u78 78) u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2088,(R Z6068 u94 94),Z2088,Z2088⟩,⟨(R u113 Z2934 113),(R Z7086 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R u56 Z3281 56) 64),(R Z7379 u16 16),(R u65 Z30 65)⟩,⟨Z812,(R (R Z4460 u26 26) u90 90),Z812,Z812⟩,⟨Z1588,(R (R Z5341 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u109 Z2324 109),Z6718,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z188,Z3506,(R Z7503 u94 94),Z188⟩,⟨Z1007,Z4791,Z1007,Z1007⟩,⟨Z1807,(R (R Z5588 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z356,Z3758,Z7669,Z356⟩,⟨Z1140,Z4949,Z1140,Z1140⟩,⟨Z1989,Z5756,Z1989,Z1989⟩,⟨Z2731,(R Z6972 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z519 43),Z4098,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1304 u90 90),(R Z5160 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,(R Z6238 u16 16),Z2176,Z2176⟩,⟨Z2999,(R (R Z7179 u16 16) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,Z7412,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4560,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,Z5375,Z1611,Z1611⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6761,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3559,Z7540,(R u65 Z232 65)⟩,⟨(R Z1039 u92 92),(R (R Z4832 u26 26) u90 90),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1863,(R (R Z5616 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6896,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z383,Z3825,Z7718,Z383⟩,⟨(R u87 Z1185 87),(R (R Z4990 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2041,Z5806,Z2041,Z2041⟩,⟨(R u87 Z2828 87),(R Z6997 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4172 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1420,Z5196,Z1420,Z1420⟩,⟨(R u107 Z2227 107),(R Z6313 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3063 64),(R Z7261 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,Z7430,(R u1 Z104 1)⟩,⟨Z932,Z4650,Z932,Z932⟩,⟨Z1636,Z5409,Z1636,Z1636⟩,⟨(R Z2484 u128 128),Z6789,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z276,Z3633,(R (R Z7588 u92 92) u94 94),Z276⟩,⟨Z1095,Z4869,Z1095,Z1095⟩,⟨Z1890,(R (R Z5642 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z6927 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z399,Z3887,(R Z7777 u94 94),Z399⟩,⟨Z1201,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1201,Z1201⟩,⟨(R u56 Z2061 56),Z6007,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7022,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4294,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1479,Z5249,Z1479,Z1479⟩,⟨(R u43 Z2244 43),Z6418,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7315 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3237,(R (R Z7354 u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z752,(R (R Z4432 u26 26) u90 90),Z752,Z752⟩,⟨(R (R Z1542 u26 26) u62 62),Z5282,(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u45 Z2306 45),(R Z6588 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z165,Z3467,Z7464,Z165⟩,⟨Z995,(R Z4759 u78 78),Z995,Z995⟩,⟨Z1756,Z5480,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6833,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3708,(R Z7645 u92 92),(R u87 Z329 87)⟩,⟨Z1115,(R Z4920 u78 78),Z1115,Z1115⟩,⟨Z1973,Z5714,Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z6959,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z477,Z4038,Z477,Z477⟩,⟨Z1244,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1244,Z1244⟩,⟨(R Z2098 u120 120),Z6094,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2949,(R Z7109 u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R Z3287 u62 62) 64),(R Z7388 u16 16),Z35⟩,⟨Z822,Z4476,Z822,Z822⟩,⟨Z1599,(R (R Z5345 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u109 Z2328 109),Z6724,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z192,Z3522,Z7516,Z192⟩,⟨Z1018,Z4796,Z1018,Z1018⟩,⟨(R u107 Z1827 107),(R (R Z5598 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6869,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z363,Z3764,Z7678,Z363⟩,⟨(R Z1146 u94 94),Z4960,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1994,Z5769,Z1994,Z1994⟩,⟨(R Z2759 u62 62),Z6976,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z542 107),Z4120,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1361,(R Z5167 u78 78),Z1361,Z1361⟩,⟨Z2198,(R (R Z6258 u16 16) u94 94),Z2198,Z2198⟩,⟨(R u43 Z3018 43),Z7189,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,Z7416,(R u65 Z67 65)⟩,⟨Z883,Z4580,Z883,Z883⟩,⟨(R u87 Z1615 87),Z5381,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z244,Z3591,Z7567,Z244⟩,⟨Z1062,Z4839,Z1062,Z1062⟩,⟨Z1875,(R (R Z5622 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u49 Z2579 49),Z6905,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z387,Z3843,(R (R Z7737 u92 92) u94 94),Z387⟩,⟨(R u87 Z1189 87),Z5012,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2047,Z5840,Z2047,Z2047⟩,⟨(R u87 Z2833 87),(R Z7002 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z596,(R (R Z4204 u26 26) u90 90),Z596,Z596⟩,⟨Z1432,Z5205,Z1432,Z1432⟩,⟨(R u107 Z2232 107),Z6318,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3076,Z7280,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,Z7438,(R u65 Z118 65)⟩,⟨(R Z957 u23 23),Z4692,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1646 u16 16),(R (R Z5435 u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2491 49),Z6800,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z286,Z3641,(R Z7600 u94 94),Z286⟩,⟨Z1099,Z4875,Z1099,Z1099⟩,⟨(R u109 Z1918 109),Z5653,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2646 56),Z6932,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z403,Z3984,(R Z7783 u94 94),Z403⟩,⟨(R u56 Z1216 56),(R Z5067 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2065 56),(R Z6038 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7028,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4312,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1506,Z5253,Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z6430,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),(R (R Z7323 u16 16) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3262 u128 128),(R (R Z7362 u16 16) u94 94),(R u65 Z22 65)⟩,⟨Z773,(R (R Z4442 u26 26) u90 90),Z773,Z773⟩,⟨Z1573,Z5298,Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z6638,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z177,Z3493,Z7474,Z177⟩,⟨Z999,(R Z4767 u78 78),Z999,Z999⟩,⟨Z1774,Z5493,Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R Z6844 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3715,(R Z7654 u94 94),(R u87 Z334 87)⟩,⟨Z1124,Z4928,Z1124,Z1124⟩,⟨Z1981,Z5731,Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z6963,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z500,Z4056,Z500,Z500⟩,⟨Z1273,(R Z5135 u78 78),Z1273,Z1273⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6170 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2973 126),(R Z7137 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z7399,(R u1 Z39 1)⟩,⟨(R Z826 u78 78),Z4512,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1603 87),(R (R Z5351 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2333 45),(R Z6732 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3545,(R Z7527 u92 92),(R u1 Z200 1)⟩,⟨Z1025,Z4810,Z1025,Z1025⟩,⟨Z1841,(R (R Z5605 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u113 Z2550 113),Z6874,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z372,Z3774,Z7683,Z372⟩,⟨(R u87 Z1177 87),(R (R Z4980 u26 26) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,Z5780,Z2017,Z2017⟩,⟨(R u126 Z2778 126),Z6980,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4138 u26 26) u78 78) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,(R Z5177 u78 78),Z1403,Z1403⟩,⟨Z2204,(R Z6274 u16 16),Z2204,Z2204⟩,⟨(R u107 Z3035 107),Z7215,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,Z7420,(R u65 Z71 65)⟩,⟨Z906,Z4612,Z906,Z906⟩,⟨Z1621,Z5389,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6779,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z261,Z3606,Z7572,Z261⟩,⟨Z1067,Z4858,Z1067,Z1067⟩,⟨Z1882,(R (R Z5629 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2602 113),Z6913,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z3860,(R Z7748 u92 92),Z391⟩,⟨(R u87 Z1193 87),Z5023,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2051,Z5861,Z2051,Z2051⟩,⟨(R u56 Z2843 56),(R Z7006 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z612 u92 92),Z4224,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1437 u26 26),Z5217,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2236 107),(R Z6366 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7297 u16 16) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,(R Z7448 u92 92),(R u65 Z128 65)⟩,⟨(R Z962 u23 23),Z4735,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5442 u26 26) u90 90),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2497 49),(R Z6809 u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3656,Z7607,(R Z295 u78 78)⟩,⟨Z1103,Z4882,Z1103,Z1103⟩,⟨Z1939,Z5662,Z1939,Z1939⟩,⟨Z2663,(R Z6936 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3997 u26 26) u90 90),(R Z7789 u94 94),(R u1 Z414 1)⟩,⟨(R u56 Z1220 56),(R Z5083 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2069 56),Z6050,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2859 56),Z7050,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z688,Z4326,Z688,Z688⟩,⟨(R Z1513 u94 94),Z5260,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2269 107),(R Z6458 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3189 126),(R Z7328 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3271 64),(R (R Z7366 u16 16) u94 94),(R u65 Z26 65)⟩,⟨Z808,(R (R Z4450 u26 26) u90 90),Z808,Z808⟩,⟨Z1579,(R (R Z5314 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u109 Z2319 109),Z6714,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z184,Z3500,Z7481,Z184⟩,⟨Z1003,Z4787,Z1003,Z1003⟩,⟨Z1780,Z5500,Z1780,Z1780⟩,⟨Z2522,(R Z6851 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z346 87),Z3733,(R Z7658 u94 94),(R u87 Z346 87)⟩,⟨Z1131,Z4936,Z1131,Z1131⟩,⟨Z1985,Z5744,Z1985,Z1985⟩,⟨(R u113 Z2719 113),Z6967,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4080,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1293,(R Z5152 u78 78),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6190,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2984 126),(R Z7141 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,Z7405,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4532,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1607 87),Z5368,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),Z6742,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3550,(R Z7534 u94 94),(R u65 Z225 65)⟩,⟨Z1034,(R (R Z4828 u26 26) u90 90),Z1034,Z1034⟩,⟨Z1853,(R (R Z5610 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6888,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3810,(R Z7701 u94 94),(R Z379 u16 16)⟩,⟨(R u87 Z1181 87),(R (R Z4984 u26 26) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2028,Z5791,Z2028,Z2028⟩,⟨(R u56 Z2789 56),Z6988,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4156 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1410 u92 92),(R Z5184 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2222 43),Z6298,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),Z7234,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,Z7426,(R u1 Z91 1)⟩,⟨Z922,Z4630,Z922,Z922⟩,⟨(R u64 Z1629 64),Z5400,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2476,Z6785,Z2476,Z2476⟩⟩,⟨⟨Z268,Z3613,Z7576,Z268⟩,⟨(R u87 Z1072 87),Z4863,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1886,(R (R Z5635 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R Z6920 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z395,Z3875,(R Z7771 u94 94),Z395⟩,⟨(R u87 Z1197 87),Z5036,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2056,(R Z5994 u94 94),Z2056,Z2056⟩,⟨(R u56 Z2847 56),Z7012,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z617 u92 92),Z4244,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1467,(R (R Z5242 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2240 107),Z6406,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7303 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3454,(R Z7454 u94 94),Z146⟩,⟨(R u87 Z980 87),Z4744,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5447,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z6814,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3672,Z7614,(R Z299 u78 78)⟩,⟨Z1107,Z4902,Z1107,Z1107⟩,⟨Z1956,Z5687,Z1956,Z1956⟩,⟨Z2670,Z6940,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),Z4004,Z7808,(R u65 Z440 65)⟩,⟨(R u87 Z1229 87),(R (R (R Z5115 u26 26) u78 78) u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2080,Z6058,Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z7070,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4352,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1517 u94 94),Z5267,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2273 107),Z6476,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z7335 u16 16),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3213 64),(R Z7340 u16 16),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),(R (R Z4426 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1533,Z5274,Z1533,Z1533⟩,⟨(R u107 Z2278 107),(R Z6580 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z162,Z3463,(R Z7459 u94 94),Z162⟩,⟨Z992,(R (R (R Z4755 u26 26) u78 78) u90 90),Z992,Z992⟩,⟨Z1742,Z5461,Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z6825,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3684,(R Z7634 u94 94),(R Z321 u23 23)⟩,⟨Z1112,(R Z4913 u78 78),Z1112,Z1112⟩,⟨Z1967,Z5699,Z1967,Z1967⟩,⟨(R Z2679 u120 120),(R Z6949 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z463,Z4020,Z463,Z463⟩,⟨Z1238,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1238,Z1238⟩,⟨Z2090,Z6074,Z2090,Z2090⟩,⟨(R u113 Z2937 113),(R Z7098 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u56 Z3282 56) 64),(R Z7380 u16 16),(R u65 Z31 65)⟩,⟨Z813,(R (R Z4466 u26 26) u90 90),Z813,Z813⟩,⟨Z1591,(R (R Z5342 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z6719,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z189,Z3517,Z7507,Z189⟩,⟨Z1008,Z4792,Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R (R Z5593 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z357,Z3759,Z7670,Z357⟩,⟨(R Z1142 u94 94),Z4951,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1990,Z5758,Z1990,Z1990⟩,⟨Z2734,(R Z6973 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),Z4100,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1305 u90 90),(R Z5162 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,(R Z6242 u16 16),Z2177,Z2177⟩,⟨(R u43 Z3002 43),(R Z7183 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R Z7413 u92 92),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1612 87),Z5376,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6766 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3581,Z7541,(R u65 Z233 65)⟩,⟨(R Z1040 u92 92),(R (R Z4833 u26 26) u90 90),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1869,(R (R Z5618 u26 26) u90 90),Z1869,Z1869⟩,⟨Z2574,(R Z6901 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z384,Z3830,(R (R Z7734 u92 92) u94 94),Z384⟩,⟨(R u87 Z1186 87),Z4997,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2043,Z5818,Z2043,Z2043⟩,⟨(R u87 Z2829 87),(R Z6998 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4180 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1421,Z5199,Z1421,Z1421⟩,⟨(R u107 Z2228 107),(R Z6314 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3065 64),(R Z7262 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3403,Z7431,(R u65 Z115 65)⟩,⟨(R Z933 u90 90),Z4674,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u64 Z1638 64),Z5411,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2485 u128 128),Z6794,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z277,Z3635,(R Z7597 u94 94),Z277⟩,⟨Z1096,Z4870,Z1096,Z1096⟩,⟨(R u45 Z1892 45),(R (R Z5644 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z6928 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z400,Z3890,(R Z7778 u94 94),Z400⟩,⟨Z1213,(R Z5064 u78 78),Z1213,Z1213⟩,⟨Z2062,Z6008,Z2062,Z2062⟩,⟨(R u56 Z2852 56),Z7023,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u45 Z637 45),Z4296,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1490,Z5250,Z1490,Z1490⟩,⟨(R u43 Z2245 43),Z6422,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7316 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3258 u128 128),(R (R Z7355 u16 16) u92 92),(R u65 Z19 65)⟩,⟨Z753,(R (R Z4434 u26 26) u90 90),Z753,Z753⟩,⟨(R (R Z1544 u26 26) u62 62),Z5284,(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u45 Z2308 45),(R Z6590 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z172,Z3488,Z7468,Z172⟩,⟨Z996,(R Z4761 u78 78),Z996,Z996⟩,⟨Z1768,Z5485,Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R (R Z6839 u92 92) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z330,Z3710,(R Z7647 u92 92),Z330⟩,⟨Z1116,Z4921,Z1116,Z1116⟩,⟨Z1975,Z5716,Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z6960,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z480 u26 26),Z4040,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1253 u120 120),(R (R (R Z5126 u26 26) u78 78) u90 90),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2099 u120 120),(R Z6106 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R Z2968 u26 26) u62 62),Z7110,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R Z7389 u16 16),(R u1 Z36 1)⟩,⟨Z823,Z4494,Z823,Z823⟩,⟨(R u87 Z1600 87),(R (R Z5346 u26 26) u90 90),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2329,Z6725,Z2329,Z2329⟩⟩,⟨⟨Z193,Z3524,Z7517,Z193⟩,⟨Z1019,Z4798,Z1019,Z1019⟩,⟨(R u107 Z1828 107),(R (R Z5600 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6870,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z365,Z3765,Z7679,Z365⟩,⟨(R Z1147 u94 94),Z4961,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1995,Z5773,Z1995,Z1995⟩,⟨(R u126 Z2768 126),Z6977,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4124 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1362,(R Z5169 u78 78),Z1362,Z1362⟩,⟨Z2201,(R Z6266 u16 16),Z2201,Z2201⟩,⟨(R u107 Z3028 107),Z7190,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,Z7417,(R u65 Z68 65)⟩,⟨Z896,Z4586,Z896,Z896⟩,⟨(R u87 Z1616 87),Z5384,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z247,Z3598,(R Z7568 u92 92),Z247⟩,⟨(R Z1063 u23 23),Z4841,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1876,(R (R Z5624 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R Z6908 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z388,Z3845,(R (R Z7738 u92 92) u94 94),Z388⟩,⟨(R u87 Z1190 87),Z5013,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,Z5842,Z2048,Z2048⟩,⟨(R Z2834 u120 120),(R Z7003 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z602,Z4212,Z602,Z602⟩,⟨Z1433,Z5207,Z1433,Z1433⟩,⟨(R u107 Z2233 107),Z6336,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3080,Z7283,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,Z7439,(R u65 Z125 65)⟩,⟨(R Z958 u23 23),Z4708,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1659,(R (R Z5437 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2492 49),Z6801,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z289,Z3645,(R Z7601 u94 94),Z289⟩,⟨Z1100,Z4876,Z1100,Z1100⟩,⟨(R u109 Z1925 109),Z5655,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2647 56),Z6933,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z405,Z3988,(R Z7784 u94 94),Z405⟩,⟨(R u56 Z1217 56),(R (R (R Z5075 u26 26) u78 78) u90 90),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2066 56),Z6042,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2856 56),Z7029,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4318 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1507,Z5255,Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z6434,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3147 109),(R Z7325 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3263,(R (R Z7363 u16 16) u94 94),(R u65 Z23 65)⟩,⟨Z774,(R (R Z4444 u26 26) u90 90),Z774,Z774⟩,⟨Z1575,Z5300,Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z6660,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z178,Z3495,Z7475,Z178⟩,⟨Z1000,Z4768,Z1000,Z1000⟩,⟨Z1775,Z5494,Z1775,Z1775⟩,⟨(R u113 Z2518 113),(R Z6848 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z335,Z3716,(R Z7655 u94 94),Z335⟩,⟨Z1125,Z4929,Z1125,Z1125⟩,⟨Z1982,Z5737,Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z6964,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4070 u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1276 u26 26),(R Z5145 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6174,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2975,(R Z7138 u94 94),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R Z7401 u92 92),(R u1 Z40 1)⟩,⟨(R Z827 u78 78),Z4516,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1604,Z5356,Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z6735,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3546,(R Z7531 u94 94),(R u1 Z201 1)⟩,⟨Z1027,Z4812,Z1027,Z1027⟩,⟨Z1849,(R (R Z5607 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6878,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3794,(R Z7689 u92 92),(R Z375 u16 16)⟩,⟨(R u87 Z1178 87),(R (R Z4981 u26 26) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,Z5782,Z2018,Z2018⟩,⟨(R u126 Z2780 126),(R Z6982 u92 92),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4140 u26 26) u78 78) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1407 u92 92),(R Z5178 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2206,(R Z6278 u16 16),Z2206,Z2206⟩,⟨(R u107 Z3037 107),(R Z7218 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z87,Z3384,Z7423,Z87⟩,⟨(R Z907 u26 26),Z4620,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1625,Z5392,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6780,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z262,Z3608,Z7573,Z262⟩,⟨(R Z1068 u23 23),Z4859,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1883,(R (R Z5631 u26 26) u90 90),Z1883,Z1883⟩,⟨(R u113 Z2603 113),(R Z6917 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z3861,(R Z7759 u92 92),Z392⟩,⟨(R u87 Z1194 87),Z5024,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2052 56),Z5867,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2844 56),(R Z7007 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z614 u92 92),Z4232,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1438,(R (R Z5235 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u107 Z2237 107),(R Z6368 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7298 u16 16) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,(R Z7449 u92 92),(R u65 Z130 65)⟩,⟨(R u87 Z967 87),(R (R Z4738 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5443,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),Z6811,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z296,Z3665,Z7608,Z296⟩,⟨Z1104,Z4884,Z1104,Z1104⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨Z2664,(R Z6937 u94 94),Z2664,Z2664⟩⟩,⟨⟨Z429,(R (R Z3998 u26 26) u90 90),(R Z7791 u94 94),Z429⟩,⟨(R u56 Z1221 56),(R Z5085 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2076,Z6052,Z2076,Z2076⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7056 u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4334,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1514 u94 94),Z5262,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6460 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3201 126),(R Z7332 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u56 Z3272 56) 64),(R (R Z7367 u16 16) u94 94),(R u65 Z27 65)⟩,⟨Z809,(R (R Z4451 u26 26) u90 90),Z809,Z809⟩,⟨Z1582,Z5316,Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z6715 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z185,Z3501,Z7483,Z185⟩,⟨Z1004,Z4788,Z1004,Z1004⟩,⟨Z1781,Z5502,Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6852 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z348,Z3735,Z7663,Z348⟩,⟨Z1133,(R (R Z4939 u26 26) u90 90),Z1133,Z1133⟩,⟨Z1986,Z5746,Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z6968,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4084,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1299,(R Z5156 u78 78),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6198 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2986,(R Z7142 u94 94),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,Z7406,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1608,Z5372,Z1608,Z1608⟩,⟨(R u109 Z2357 109),Z6745,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3553,(R Z7535 u94 94),(R u65 Z226 65)⟩,⟨(R Z1036 u92 92),(R (R Z4829 u26 26) u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1856,(R (R Z5611 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6889,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z380,Z3813,Z7706,Z380⟩,⟨(R u87 Z1182 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2029,Z5796,Z2029,Z2029⟩,⟨(R u56 Z2792 56),(R (R Z6992 u92 92) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z559,(R Z4160 u78 78),Z559,Z559⟩,⟨(R Z1411 u92 92),(R Z5186 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2223 43),Z6300,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),Z7235,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,Z7427,(R u1 Z92 1)⟩,⟨Z925,Z4632,Z925,Z925⟩,⟨Z1630,Z5402,Z1630,Z1630⟩,⟨Z2479,Z6786,Z2479,Z2479⟩⟩,⟨⟨Z269,Z3614,(R Z7579 u94 94),Z269⟩,⟨(R u87 Z1082 87),Z4865,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1887,(R (R Z5637 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z396,Z3881,(R Z7772 u94 94),Z396⟩,⟨(R u87 Z1198 87),Z5044,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u56 Z2057 56),(R Z5996 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7016,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨Z1468,(R (R Z5244 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u107 Z2241 107),(R Z6410 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,(R Z7307 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z158,Z3455,(R Z7455 u94 94),Z158⟩,⟨Z986,Z4745,Z986,Z986⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5449,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6820 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3675,Z7618,Z300⟩,⟨Z1108,(R Z4905 u78 78),Z1108,Z1108⟩,⟨Z1959,Z5688,Z1959,Z1959⟩,⟨Z2674,Z6941,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z446 65),Z4008,Z7819,(R u65 Z446 65)⟩,⟨(R u87 Z1230 87),(R (R (R Z5116 u26 26) u78 78) u90 90),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2082,(R Z6061 u92 92),Z2082,Z2082⟩,⟨(R u113 Z2921 113),(R Z7073 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z697 u16 16),Z4358,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1518,Z5268,Z1518,Z1518⟩,⟨(R u107 Z2274 107),Z6486,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R Z7336 u16 16),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3215 64),(R Z7349 u16 16),(R u1 Z9 1)⟩,⟨(R Z749 u16 16),(R (R Z4428 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1540 u26 26),Z5276,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 Z2299 45),(R Z6582 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z163,Z3464,Z7462,Z163⟩,⟨Z993,(R Z4756 u78 78),Z993,Z993⟩,⟨Z1754,Z5463,Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6826,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3688,Z7638,(R Z323 u23 23)⟩,⟨Z1113,(R Z4915 u78 78),Z1113,Z1113⟩,⟨Z1969,Z5701,Z1969,Z1969⟩,⟨(R Z2680 u120 120),(R Z6950 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z466,Z4030,Z466,Z466⟩,⟨Z1239,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1239,Z1239⟩,⟨Z2093,Z6082,Z2093,Z2093⟩,⟨Z2942,Z7103,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3283 64),(R Z7383 u16 16),(R u65 Z32 65)⟩,⟨Z820,(R (R Z4468 u26 26) u90 90),Z820,Z820⟩,⟨(R Z1594 u23 23),(R (R Z5343 u26 26) u90 90),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2326 109),(R Z6721 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z190,Z3519,(R Z7512 u92 92),Z190⟩,⟨Z1009,Z4793,Z1009,Z1009⟩,⟨(R u107 Z1818 107),(R (R Z5595 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6863,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z359,Z3760,Z7673,Z359⟩,⟨(R Z1143 u94 94),(R (R Z4953 u26 26) u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1991,Z5761,Z1991,Z1991⟩,⟨(R u56 Z2747 56),Z6974,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u43 Z528 43),Z4104,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1306,(R Z5164 u78 78),Z1306,Z1306⟩,⟨Z2178,(R Z6246 u16 16),Z2178,Z2178⟩,⟨(R u43 Z3005 43),(R Z7184 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R Z7414 u94 94),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4570,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1613 87),Z5377,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3582,Z7552,(R u65 Z237 65)⟩,⟨(R Z1041 u92 92),(R (R Z4835 u26 26) u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1870,(R (R Z5619 u26 26) u90 90),Z1870,Z1870⟩,⟨Z2575,Z6902,Z2575,Z2575⟩⟩,⟨⟨Z385,Z3832,(R (R Z7735 u92 92) u94 94),Z385⟩,⟨(R u87 Z1187 87),Z5006,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2044,Z5825,Z2044,Z2044⟩,⟨(R u87 Z2831 87),(R Z6999 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4188 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1422,Z5201,Z1422,Z1422⟩,⟨(R u107 Z2229 107),(R Z6315 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3067,Z7273,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3405,(R Z7435 u94 94),(R u65 Z116 65)⟩,⟨(R Z934 u90 90),Z4676,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u64 Z1640 64),Z5416,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2486 u128 128),(R Z6797 u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z283,Z3637,(R Z7598 u94 94),Z283⟩,⟨Z1097,Z4871,Z1097,Z1097⟩,⟨(R u45 Z1905 45),(R (R Z5646 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2628,(R Z6929 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z401,Z3976,(R Z7779 u94 94),Z401⟩,⟨(R u56 Z1214 56),(R Z5065 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2063 56),Z6009,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2853 56),Z7024,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u109 Z657 109),Z4302,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1503,Z5251,Z1503,Z1503⟩,⟨(R u43 Z2246 43),Z6426,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7320 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3260 u128 128),(R (R Z7357 u16 16) u92 92),(R u65 Z20 65)⟩,⟨Z756,(R (R Z4438 u26 26) u90 90),Z756,Z756⟩,⟨(R (R Z1545 u26 26) u62 62),Z5291,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 Z2310 45),(R Z6592 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z173,Z3489,Z7469,Z173⟩,⟨Z997,(R Z4763 u78 78),Z997,Z997⟩,⟨Z1771,Z5487,Z1771,Z1771⟩,⟨(R u113 Z2515 113),(R Z6842 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3712,(R Z7650 u92 92),(R u87 Z332 87)⟩,⟨Z1121,(R (R Z4924 u26 26) u90 90),Z1121,Z1121⟩,⟨Z1976,Z5719,Z1976,Z1976⟩,⟨(R u49 Z2694 49),(R Z6961 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4048,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1254,(R Z5128 u78 78),Z1254,Z1254⟩,⟨(R Z2100 u120 120),Z6118,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2970 u26 26),Z7112,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R Z7392 u16 16),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z4502,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1601,(R (R Z5347 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u45 Z2330 45),Z6726,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3530,(R (R Z7522 u92 92) u94 94),Z194⟩,⟨Z1021,(R (R Z4800 u26 26) u90 90),Z1021,Z1021⟩,⟨Z1833,(R (R Z5602 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6871,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z366,Z3767,Z7680,Z366⟩,⟨(R u87 Z1175 87),Z4963,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,Z5776,Z1996,Z1996⟩,⟨(R u126 Z2769 126),Z6978,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4126 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1365,(R Z5171 u78 78),Z1365,Z1365⟩,⟨Z2202,(R Z6270 u16 16),Z2202,Z2202⟩,⟨(R u107 Z3031 107),(R Z7193 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,Z7418,(R u65 Z69 65)⟩,⟨(R Z904 u26 26),Z4588,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1617,Z5385,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z250,Z3601,(R Z7569 u94 94),Z250⟩,⟨(R Z1064 u23 23),Z4848,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,(R (R Z5626 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u49 Z2590 49),Z6910,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z389,Z3847,(R (R Z7739 u92 92) u94 94),Z389⟩,⟨(R u87 Z1191 87),Z5014,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2049,Z5854,Z2049,Z2049⟩,⟨(R u56 Z2841 56),(R Z7004 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z606,Z4216,Z606,Z606⟩,⟨(R Z1434 u26 26),(R (R Z5209 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2234 107),Z6338,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3092,(R Z7294 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7440,(R u65 Z126 65)⟩,⟨(R Z959 u23 23),Z4728,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z5438 u26 26) u90 90),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2495 49),Z6802,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z292,Z3653,(R Z7602 u94 94),Z292⟩,⟨Z1101,Z4878,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z5658,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2652,Z6934,Z2652,Z2652⟩⟩,⟨⟨Z406,Z3990,(R Z7787 u94 94),Z406⟩,⟨Z1218,(R Z5078 u78 78),Z1218,Z1218⟩,⟨Z2067,Z6044,Z2067,Z2067⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7031,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4319 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1509,Z5257,Z1509,Z1509⟩,⟨(R u43 Z2251 43),Z6438,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3150 109),(R Z7326 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u56 Z3269 56) 64),(R (R Z7364 u16 16) u94 94),(R u65 Z24 65)⟩,⟨Z775,(R (R Z4446 u26 26) u90 90),Z775,Z775⟩,⟨Z1576,Z5302,Z1576,Z1576⟩,⟨(R u109 Z2316 109),Z6694,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z179,Z3496,Z7479,Z179⟩,⟨Z1001,(R (R Z4771 u26 26) u90 90),Z1001,Z1001⟩,⟨Z1778,Z5496,Z1778,Z1778⟩,⟨(R u113 Z2520 113),(R Z6849 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3719,(R Z7656 u94 94),(R u87 Z336 87)⟩,⟨Z1127,Z4931,Z1127,Z1127⟩,⟨Z1983,Z5740,Z1983,Z1983⟩,⟨(R u113 Z2714 113),Z6965,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4072 u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1278 u26 26),(R Z5149 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6182,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2978 126),(R Z7139 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,(R Z7402 u94 94),(R u1 Z41 1)⟩,⟨Z828,Z4520,Z828,Z828⟩,⟨Z1605,Z5358,Z1605,Z1605⟩,⟨(R u45 Z2336 45),Z6736,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3547,(R Z7532 u94 94),(R u1 Z206 1)⟩,⟨Z1028,(R (R Z4826 u26 26) u90 90),Z1028,Z1028⟩,⟨Z1850,(R (R Z5608 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z6885 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3799,(R Z7698 u94 94),(R Z377 u16 16)⟩,⟨(R u87 Z1179 87),(R (R Z4982 u26 26) u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,Z5787,Z2020,Z2020⟩,⟨(R Z2783 u120 120),(R Z6983 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4148 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1408 u92 92),(R Z5180 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2214 43),(R Z6282 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R Z7229 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R Z7424 u92 92),Z88⟩,⟨(R Z908 u26 26),Z4626,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1626,Z5394,Z1626,Z1626⟩,⟨Z2435,Z6781,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3609,Z7574,Z263⟩,⟨(R u87 Z1070 87),Z4860,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1884,(R (R Z5632 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R Z6918 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z393,Z3866,(R Z7769 u94 94),Z393⟩,⟨(R u87 Z1195 87),Z5026,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2053,(R Z5966 u16 16),Z2053,Z2053⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7010,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4234,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1439 u26 26),(R (R Z5237 u26 26) u90 90),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2238 107),Z6402,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3102 u92 92),(R Z7301 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z139,Z3451,(R Z7451 u92 92),Z139⟩,⟨(R u87 Z968 87),Z4741,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5445,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2500 49),Z6812,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3670,Z7612,(R Z297 u78 78)⟩,⟨Z1105,Z4895,Z1105,Z1105⟩,⟨Z1950,Z5675,Z1950,Z1950⟩,⟨Z2668,Z6938,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3999 u26 26) u90 90),(R Z7792 u94 94),(R u65 Z434 65)⟩,⟨(R Z1222 u23 23),(R Z5087 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2077,Z6054,Z2077,Z2077⟩,⟨(R u56 Z2863 56),(R (R Z7059 u16 16) u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z693 u16 16),Z4338,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1515 u94 94),Z5263,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2271 107),Z6466,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R Z7333 u16 16) u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u56 Z3273 56) 64),(R (R Z7368 u16 16) u94 94),(R u65 Z28 65)⟩,⟨Z810,(R (R Z4452 u26 26) u90 90),Z810,Z810⟩,⟨Z1584,Z5317,Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z6716,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z186,Z3503,(R Z7492 u94 94),Z186⟩,⟨Z1005,Z4789,Z1005,Z1005⟩,⟨Z1782,Z5507,Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R Z6853 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z353,Z3741,Z7667,Z353⟩,⟨Z1134,Z4942,Z1134,Z1134⟩,⟨Z1987,Z5753,Z1987,Z1987⟩,⟨(R u113 Z2725 113),Z6969,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4088,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1301 u90 90),(R Z5157 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2155,Z6218,Z2155,Z2155⟩,⟨(R u126 Z2989 126),(R Z7175 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,Z7407,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4552,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1609 87),Z5373,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6755 u94 94),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3555,(R Z7536 u94 94),(R u65 Z227 65)⟩,⟨(R Z1037 u92 92),(R (R Z4830 u26 26) u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1858,(R (R Z5612 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R Z6892 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z381,Z3816,Z7707,Z381⟩,⟨(R u87 Z1183 87),(R (R Z4986 u26 26) u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2032,Z5802,Z2032,Z2032⟩,⟨(R u56 Z2795 56),(R Z6993 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z565,(R Z4166 u78 78),Z565,Z565⟩,⟨Z1418,(R Z5191 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2225 43),Z6302,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3047,(R Z7258 u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3394,Z7428,(R u1 Z100 1)⟩,⟨(R Z930 u90 90),Z4640,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u64 Z1632 64),Z5405,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2482 u128 128),Z6787,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z270,Z3620,Z7583,Z270⟩,⟨(R u87 Z1083 87),Z4867,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1888,(R (R Z5638 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z397,Z3885,(R Z7773 u94 94),Z397⟩,⟨(R u87 Z1199 87),Z5046,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2059 56),Z6005,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7017,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4270,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1471,(R (R Z5246 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2242,(R Z6414 u94 94),Z2242,Z2242⟩,⟨(R u45 Z3121 45),(R Z7308 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z159,Z3458,(R Z7456 u94 94),Z159⟩,⟨Z989,Z4748,Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5451,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6822,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z302,Z3679,Z7619,Z302⟩,⟨Z1109,(R (R (R Z4908 u26 26) u78 78) u90 90),Z1109,Z1109⟩,⟨Z1962,Z5692,Z1962,Z1962⟩,⟨(R Z2675 u120 120),Z6942,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4010,Z7823,(R u65 Z449 65)⟩,⟨(R u87 Z1232 87),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2084,(R Z6062 u92 92),Z2084,Z2084⟩,⟨(R u113 Z2924 113),Z7078,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,Z4360,Z724,Z724⟩,⟨Z1521,Z5269,Z1521,Z1521⟩,⟨(R u107 Z2275 107),(R (R Z6534 u92 92) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7337 u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35831 ok35831)
