import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s16136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791188308705334) (lf 57349) (lf 57349)) (node (lf 66524816023577) (lf 1153014971685634090) (lf 66524816023577) (lf 66524816023577)) (lf 8657952817) (lf 123158389522528)) (node (node (lf 114361021636744) (lf 8707610875103090622472) (lf 114361021636744) (lf 114361021636744)) (node (lf 125357748953282) (lf 1062977062656868412) (lf 125357748953282) (lf 125357748953282)) (lf 70927023841377) (lf 123154966773818)) (node (node (lf 101716168335525) (lf 1062942977795899404) (lf 101716168335525) (lf 101716168335525)) (lf 2023641) (lf 3309873) (lf 8321974296)) (node (node (lf 26941189316623) (lf 6789194542823244169252) (lf 26941189316623) (lf 26941189316623)) (lf 16443580645) (lf 3506557) (lf 8264916056523206393896))) (node (node (node (lf 10134560903) (lf 1144024264971190330) (lf 10134560903) (lf 10134560903)) (node (lf 68723839311931) (lf 8707691961886615994416) (lf 68723839311931) (lf 68723839311931)) (lf 13577380158383141290032) (lf 92368640737310)) (node (node (lf 352291) (lf 8781478916191355863048) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 9445795942803289505896) (lf 114912455598217) (lf 114912455598217)) (lf 17249059040) (lf 113259362353230)) (node (node (lf 128104984289417) (lf 107756703416332) (lf 128104984289417) (lf 128104984289417)) (lf 15101272265) (lf 3195205) (lf 1144037459110920216)) (node (node (lf 3288719401) (lf 9445804912619148918820) (lf 3288719401) (lf 3288719401)) (lf 16040911047) (lf 13087408248) (lf 864783493069537320))) (node (node (node (lf 92918464454791) (lf 105561438748736) (lf 92918464454791) (lf 92918464454791)) (node (lf 34638576082975) (lf 8707718984583891894322) (lf 34638576082975) (lf 34638576082975)) (lf 70926621122665) (lf 900812294115098664)) (node (node (lf 88859811120685952419553314) (lf 738668406630367244) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1695823) (lf 3326217) (lf 774711497837576216)) (node (node (lf 26941055131661) (lf 1099005860212703244) (lf 26941055131661) (lf 26941055131661)) (lf 140752589619408) (lf 3424599) (lf 3892690974)) (node (node (lf 16308953267) (lf 936839987327369254) (lf 16308953267) (lf 16308953267)) (lf 128108541313192) (lf 107213926793246) (lf 8265006130714777223212))) (node (node (node (lf 1171471) (lf 828737101985054728) (lf 1171471) (lf 1171471)) (node (lf 4362543153) (lf 9445804923614265196600) (lf 4362543153) (lf 4362543153)) (lf 114852675792889672121417788) (lf 9664151598)) (node (node (lf 26940786663433) (lf 828753594659684364) (lf 26940786663433) (lf 26940786663433)) (lf 14027448465) (lf 3178789) (lf 3892690968)) (node (node (lf 59926403915789) (lf 1071934784022216718) (lf 59926403915789) (lf 59926403915789)) (lf 1892515) (lf 3482023) (lf 105558753935390)) (node (node (lf 105015642742935) (lf 828755793951522858) (lf 105015642742935) (lf 105015642742935)) (lf 8523735087) (lf 1008913531129298998) (lf 139646432919598)))) (node (node (node (node (lf 13020446854) (lf 8265042165009354391606) (lf 13020446854) (lf 13020446854)) (node (lf 11511308769138242289688) (lf 8781505956480817807402) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 7315726385) (lf 92368640737304)) (node (node (lf 12282159239) (lf 765686707470549000) (lf 12282159239) (lf 12282159239)) (node (lf 13893165191) (lf 1071986461069115452) (lf 13893165191) (lf 13893165191)) (lf 8658083905) (lf 900825488254632000)) (node (node (lf 97318121824393) (lf 96761050169356) (lf 97318121824393) (lf 97318121824393)) (lf 135254427353238) (lf 3522871) (lf 105561169854488)) (node (node (lf 25841409253391) (lf 9445525689442251440164) (lf 25841409253391) (lf 25841409253391)) (lf 15906676933) (lf 3441023) (lf 819747494782418984))) (node (node (node (lf 11208351879) (lf 1144037459110920250) (lf 11208351879) (lf 11208351879)) (node (lf 35738356244535) (lf 1044931877553012784) (lf 35738356244535) (lf 35738356244535)) (lf 68727329415253) (lf 9664151582)) (node (node (lf 1466531) (lf 1044909887320457224) (lf 1466531) (lf 1466531)) (lf 128107668971721) (lf 17248813248) (lf 139647641436244)) (node (node (lf 8560118009301034123400) (lf 130849266171916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1007691) (lf 3424585) (lf 92362064068638)) (node (node (lf 11215908654132681343016) (lf 7674611237864660615206) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9076870068535266164902) (lf 94568939094040) (lf 1008898681950863400))) (node (node (node (lf 109960827576454) (lf 1144027563506171982) (lf 109960827576454) (lf 109960827576454)) (node (lf 69823216672815) (lf 936849882932019256) (lf 69823216672815) (lf 69823216672815)) (lf 113643749955258445950943320) (lf 92368641392680)) (node (node (lf 100616656707719) (lf 765702099425329164) (lf 100616656707719) (lf 100616656707719)) (lf 131405666967695) (lf 3293453) (lf 900812289282998296)) (node (node (lf 59926403964965) (lf 1153055653616320524) (lf 59926403964965) (lf 59926403964965)) (lf 140752589619408) (lf 3440993) (lf 100059450884126)) (node (node (lf 16443138213) (lf 1153012772662378534) (lf 16443138213) (lf 16443138213)) (lf 7449960491) (lf 113262784528414) (lf 8265042159511796252716))) (node (node (node (lf 113809185431687) (lf 1044909887320064008) (lf 113809185431687) (lf 113809185431687)) (node (lf 141300197744817) (lf 1062953972912341052) (lf 141300197744817) (lf 141300197744817)) (lf 115457138711704186634616894) (lf 9664364590)) (node (node (lf 57727112241161) (lf 936839987327189004) (lf 57727112241161) (lf 57727112241161)) (lf 14027399313) (lf 3162407) (lf 100059450884120)) (node (node (lf 130304007577771) (lf 6789149506826970382372) (lf 130304007577771) (lf 130304007577771)) (lf 1990851) (lf 3408249) (lf 109956800512030)) (node (node (lf 9076653869361651925142) (lf 8560118005998136262698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 139654017663206) (lf 1008911880586788928) (lf 105561438289966)))) (node (node (node (node (lf 2483134469) (lf 100063880609846) (lf 2483134469) (lf 2483134469)) (node (lf 105565532897448) (lf 8707908131370195288106) (lf 105565532897448) (lf 105565532897448)) (lf 8657903697) (lf 9664151576)) (node (node (lf 4228112399) (lf 9002776794681489833992) (lf 4228112399) (lf 4228112399)) (node (lf 57729796874309) (lf 1153055653616320572) (lf 57729796874309) (lf 57729796874309)) (lf 8658067553) (lf 105562780926016)) (node (node (lf 101716705222821) (lf 1153018270220419084) (lf 101716705222821) (lf 101716705222821)) (lf 8120901717) (lf 3391803) (lf 109959484866584)) (node (node (lf 61026049810447) (lf 882795691481989156) (lf 61026049810447) (lf 61026049810447)) (lf 1892455) (lf 13087408152) (lf 1144006672784932904))) (node (node (node (lf 7305658333200028598407) (lf 8265042170506912530496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35738356211759) (lf 1153018270220517424) (lf 35738356211759) (lf 35738356211759)) (lf 2023543) (lf 123154966773790)) (node (node (lf 88255274378863047984037892) (lf 1152996279987961864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8560226109437932765320) (lf 3482023) (lf 9664692344)) (node (node (lf 90068884478223274941366282) (lf 936853181466918924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 794719) (lf 3457359) (lf 92367030124574)) (node (node (lf 106114751733905) (lf 9445498668943998795814) (lf 106114751733905) (lf 106114751733905)) (lf 8121032745) (lf 10939432984) (lf 864785690750468140))) (node (node (node (lf 1006739467) (lf 8322482260) (lf 1006739467) (lf 1006739467)) (node (lf 12886466742) (lf 1153022668267028536) (lf 12886466742) (lf 12886466742)) (lf 113643749955257345633878072) (lf 864785696119324716)) (node (node (lf 1035920284480454790) (lf 855774093314916364) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 130855776862350) (lf 3244303) (lf 92367298560024)) (node (node (lf 33538393350181) (lf 747675607495917582) (lf 33538393350181) (lf 33538393350181)) (lf 1892581) (lf 3162467) (lf 109955995090974)) (node (node (lf 134152768077988) (lf 792726996932493354) (lf 134152768077988) (lf 134152768077988)) (lf 1941613) (lf 10939760670) (lf 1008900880974118956))) (node (node (node (lf 13825597574) (lf 6789041405042750504968) (lf 13825597574) (lf 13825597574)) (node (lf 140750441922736) (lf 936856480001851452) (lf 140750441922736) (lf 140750441922736)) (lf 140754603131118) (lf 864791193677463606)) (node (node (lf 31338833158153) (lf 1153012772662198284) (lf 31338833158153) (lf 31338833158153)) (lf 102762974726248130400632900) (lf 3309863) (lf 100063611633688)) (node (node (lf 1062946280693907620) (lf 6789167521225479897124) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 7047258181) (lf 3506553) (lf 123151745450014)) (node (node (lf 35737953558569) (lf 9445561721537805353002) (lf 35737953558569) (lf 35737953558569)) (lf 7449976937) (lf 109964249694280) (lf 123151745450030)))) (node (node (node (node (lf 1006706695) (lf 1008911876090232890) (lf 1006706695) (lf 1006706695)) (node (lf 34638576115755) (lf 9445795908718429044778) (lf 34638576115755) (lf 34638576115755)) (lf 13577380159482921549904) (lf 123154966773784)) (node (node (lf 6510092319) (lf 828737102253850632) (lf 6510092319) (lf 6510092319)) (node (lf 99135754527527676485877828) (lf 8781713136357328388164) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8658034753) (lf 109960827437128)) (node (node (lf 128105521160357) (lf 1062950674377408524) (lf 128105521160357) (lf 128105521160357)) (lf 6510288921) (lf 3408193) (lf 8053751832)) (node (node (lf 61027123585039) (lf 1071946878650122276) (lf 61027123585039) (lf 61027123585039)) (lf 16040927463) (lf 113262785069134) (lf 819747499211669544))) (node (node (node (lf 9740205152082650513412) (lf 927847084676726848) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 69823350956063) (lf 1062947375842558002) (lf 69823350956063) (lf 69823350956063)) (lf 17114783987) (lf 774711504548495400)) (node (node (lf 15369314469) (lf 8707908112678497615880) (lf 15369314469) (lf 15369314469)) (lf 1704132) (lf 3211529) (lf 3892559896)) (node (node (lf 15704875170) (lf 1153025966801928204) (lf 15704875170) (lf 15704875170)) (lf 1843297) (lf 3424597) (lf 94563637493790)) (node (node (lf 105564995911824) (lf 828753594928267302) (lf 105564995911824) (lf 105564995911824)) (lf 128108541542600) (lf 13087211544) (lf 1008900880973905964))) (node (node (node (lf 147335430619140) (lf 139646433460344) (lf 147335430619140) (lf 147335430619140)) (node (lf 4362592313) (lf 8707908139066776682552) (lf 4362592313) (lf 4362592313)) (lf 70926889492541) (lf 1008900884195442732)) (node (node (lf 31338833174565) (lf 1062939679260966924) (lf 31338833174565) (lf 31338833174565)) (lf 6510223439) (lf 3490073) (lf 94563637493784)) (node (node (lf 59927477755949) (lf 855761998687207438) (lf 59927477755949) (lf 59927477755949)) (lf 1876131) (lf 3375473) (lf 8053538846)) (node (node (lf 93696104730989123407757334) (lf 9445525692740786323498) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15906676909) (lf 864785697394393132) (lf 100059450884142))) (node (node (node (lf 114910844559497) (lf 6272640657369000624136) (lf 114910844559497) (lf 114910844559497)) (node (lf 1614019) (lf 1044949469739221052) (lf 1614019) (lf 1614019)) (lf 140204243271870) (lf 100065222819894)) (node (node (lf 57728186064937) (lf 855777391849848844) (lf 57728186064937) (lf 57728186064937)) (lf 581655) (lf 3309867) (lf 113254932627480)) (node (node (lf 26941189349415) (lf 8560054952304818077732) (lf 26941189349415) (lf 26941189349415)) (lf 7852564549) (lf 3391869) (lf 139646433460254)) (node (node (lf 66524279136297) (lf 1044928579018129450) (lf 66524279136297) (lf 66524279136297)) (lf 8657952873) (lf 123156241842260) (lf 1144037459110920238))))) (node (node (node (node (node (lf 90117) (lf 1008906378532044854) (lf 90117) (lf 90117)) (node (lf 66524279021593) (lf 7231979454286396899370) (lf 66524279021593) (lf 66524279021593)) (lf 7449747505) (lf 123158389555296)) (node (node (lf 2080579607) (lf 9445480638052814864392) (lf 2080579607) (lf 2080579607)) (node (lf 5302198343) (lf 1071984262045827132) (lf 5302198343) (lf 5302198343)) (lf 8658083961) (lf 9664659514)) (node (node (lf 92919941079177) (lf 1071950177184858124) (lf 92919941079177) (lf 92919941079177)) (lf 1777815) (lf 3162419) (lf 139646432919576)) (node (node (lf 61026184060967) (lf 792723698397610020) (lf 61026184060967) (lf 61026184060967)) (lf 15638241477) (lf 3359103) (lf 774711502937882664))) (node (node (node (lf 11208302727) (lf 123151745450042) (lf 11208302727) (lf 11208302727)) (node (lf 68723570860077) (lf 8781478938181588418608) (lf 68723570860077) (lf 68723570860077)) (lf 7852679219) (lf 94567664025630)) (node (node (lf 1351843) (lf 855758700152324104) (lf 1351843) (lf 1351843)) (node (lf 128107668906181) (lf 9003083092232709718120) (lf 128107668906181) (lf 128107668906181)) (lf 17249059008) (lf 123154966773844)) (node (node (lf 6789194545579406164104) (lf 114354578489356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15034163400) (lf 3227973) (lf 8322482200)) (node (node (lf 4362477615) (lf 6789167522324991524902) (lf 4362477615) (lf 4362477615)) (lf 16040911015) (lf 13087408252) (lf 8265006128515753967656))) (node (node (node (lf 110510650499207) (lf 1008916274136907848) (lf 110510650499207) (lf 110510650499207)) (node (lf 69823216705583) (lf 9445588747533616136242) (lf 69823216705583) (lf 69823216705583)) (lf 70926621122617) (lf 927833891879370792)) (node (node (lf 88859811084653856798556166) (lf 765690004797243404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 61028331806735) (lf 3178765) (lf 819747494782369816)) (node (node (lf 59926672416811) (lf 1153049056546455564) (lf 59926672416811) (lf 59926672416811)) (lf 15101264080) (lf 3473751) (lf 105557411610654)) (node (node (lf 133053122240674) (lf 1044926379994873894) (lf 133053122240674) (lf 133053122240674)) (lf 128108407095464) (lf 13086703646) (lf 864785694508711980))) (node (node (node (lf 43433863667727) (lf 74770817318920) (lf 43433863667727) (lf 43433863667727)) (node (lf 96718788228421268288241712) (lf 9445831945212029468728) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 114852675792886373586534460) (lf 105562780467246)) (node (node (lf 57727649128487) (lf 91263491948556) (lf 57727649128487) (lf 57727649128487)) (lf 114912858284177) (lf 3195173) (lf 5637521432)) (node (node (lf 59927477723149) (lf 1152999578522845198) (lf 59927477723149) (lf 59927477723149)) (lf 1990891) (lf 3506545) (lf 105561169854494)) (node (node (lf 135802505322663) (lf 7010591503803715354666) (lf 135802505322663) (lf 135802505322663)) (lf 7449731119) (lf 107215269134394) (lf 105558753935406)))) (node (node (node (node (lf 872488965) (lf 1008906378532257846) (lf 872488965) (lf 872488965)) (node (lf 12953526455) (lf 9002866885365735079978) (lf 12953526455) (lf 12953526455)) (lf 8657936465) (lf 94567664025624)) (node (node (lf 12215050374) (lf 7010528434717234380808) (lf 12215050374) (lf 12215050374)) (node (lf 15503777927) (lf 1099008059235991612) (lf 15503777927) (lf 15503777927)) (lf 8658067577) (lf 927847086018904128)) (node (node (lf 128104984289447) (lf 1044931877552914444) (lf 128104984289447) (lf 128104984289447)) (lf 1777753) (lf 3178809) (lf 105561438289944)) (node (node (lf 61026049810471) (lf 828752495416639524) (lf 61026049810471) (lf 61026049810471)) (lf 15906676901) (lf 3473791) (lf 864783491727212584))) (node (node (node (lf 13355835527) (lf 8322482234) (lf 13355835527) (lf 13355835527)) (node (lf 35738356244527) (lf 1062946276330930224) (lf 35738356244527) (lf 35738356244527)) (lf 68727597867093) (lf 105562780467230)) (node (node (lf 1351717) (lf 1062924286098374664) (lf 1351717) (lf 1351717)) (lf 128107132035209) (lf 3187075) (lf 123154966970464)) (node (node (lf 8560118009301034107016) (lf 134148203708428) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6510321749) (lf 3457353) (lf 819747494782369822)) (node (node (lf 106114751766697) (lf 8560054953404329705510) (lf 106114751766697) (lf 106114751766697)) (lf 1908841) (lf 10939219992) (lf 1008898683561574440))) (node (node (node (lf 900812294115631238) (lf 1144027563506499662) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 69823216672799) (lf 1044936275599523896) (lf 69823216672799) (lf 69823216672799)) (lf 113643749955258445950943288) (lf 92368641425448)) (node (node (lf 127005875298439) (lf 792723697592205324) (lf 127005875298439) (lf 127005875298439)) (lf 130855844044998) (lf 3326221) (lf 92364614205464)) (node (node (lf 33538124898317) (lf 6272631653468280750094) (lf 33538124898317) (lf 33538124898317)) (lf 876645) (lf 3473761) (lf 864791188308672542)) (node (node (lf 2007219) (lf 8707908129171172032550) (lf 2007219) (lf 2007219)) (lf 16040960235) (lf 13086916638) (lf 900814491527741484))) (node (node (node (lf 9664848006) (lf 1062924286097981448) (lf 9664848006) (lf 9664848006)) (node (lf 141300197695665) (lf 1071961172301299772) (lf 141300197695665) (lf 141300197695665)) (lf 115457138711701987074490430) (lf 9664659502)) (node (node (lf 31339370061861) (lf 1044926379994693644) (lf 31339370061861) (lf 31339370061861)) (lf 15101206673) (lf 3211559) (lf 864791188308672536)) (node (node (lf 130303739125925) (lf 747687702123823140) (lf 130303739125925) (lf 130303739125925)) (lf 1597603) (lf 3424633) (lf 1008916274136809502)) (node (node (lf 9076626847213796245654) (lf 8707691958588081111082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407344877774) (lf 1008913531800387648) (lf 1144019866924613678)))) (node (node (node (node (lf 4630618117) (lf 900825483422728250) (lf 4630618117) (lf 4630618117)) (node (lf 34638710399027) (lf 8781695107665167712298) (lf 34638710399027) (lf 34638710399027)) (lf 8657903665) (lf 105562780467224)) (node (node (lf 10551960982613777367054) (lf 9445498652451324379144) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 8707908142365311565886) (lf 44535120437257) (lf 44535120437257)) (lf 8658067521) (lf 105562780958784)) (node (node (lf 97318121808009) (lf 101159096745996) (lf 97318121808009) (lf 97318121808009)) (lf 5973385241) (lf 3473723) (lf 113255335444504)) (node (node (lf 34637770711055) (lf 936838887815741476) (lf 34637770711055) (lf 34637770711055)) (lf 7449944167) (lf 13087408158) (lf 7084369471799921393704))) (node (node (node (lf 1122313) (lf 900825486644019264) (lf 1122313) (lf 1122313)) (node (lf 35738356211743) (lf 8560226095687728234544) (lf 35738356211743) (lf 35738356211743)) (lf 8523817079) (lf 9664659486)) (node (node (lf 10773348921001831055364) (lf 8560145008904202862600) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8560262142083443769480) (lf 3514795) (lf 139647641436280)) (node (node (lf 90068884532267569981440010) (lf 1044939574134423564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 778319) (lf 3490127) (lf 1144006672784883742)) (node (node (lf 105564995944616) (lf 6789194543922755797030) (lf 105564995944616) (lf 105564995944616)) (lf 7047028777) (lf 13086916632) (lf 7084369473998944649260))) (node (node (node (lf 2885787659) (lf 123153624793184) (lf 2885787659) (lf 2885787659)) (node (lf 17047224511) (lf 7231979461982978293816) (lf 17047224511) (lf 17047224511)) (lf 8523849851) (lf 900814493138354220)) (node (node (lf 1035927981061849222) (lf 882795691481792524) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1712209) (lf 3293455) (lf 94561087356952)) (node (node (lf 26941055082509) (lf 6494019603950962294798) (lf 26941055082509) (lf 26941055082509)) (lf 1925349) (lf 3195235) (lf 113254932627486)) (node (node (lf 1499191) (lf 8560081977201117233194) (lf 1499191) (lf 1499191)) (lf 8389501035) (lf 13087244318) (lf 1008900882584829996))) (node (node (node (lf 97316511015049) (lf 639585917903945736) (lf 97316511015049) (lf 97316511015049)) (node (lf 140750441873584) (lf 1044942872669356092) (lf 140750441873584) (lf 140750441873584)) (lf 140754603131070) (lf 100065222492214)) (node (node (lf 57728185999397) (lf 792726996127137804) (lf 57728185999397) (lf 57728185999397)) (lf 12544308438262711230546) (lf 3162411) (lf 100063880069144)) (node (node (lf 129754184655018) (lf 765702100633337892) (lf 129754184655018) (lf 129754184655018)) (lf 7047258149) (lf 3187075) (lf 139646433132574)) (node (node (lf 35737953558553) (lf 855777391849996330) (lf 35737953558553) (lf 35737953558553)) (lf 8657952877) (lf 1008916280780783688) (lf 139646433132590)))) (node (node (node (node (lf 2617319431) (lf 1144019866924613690) (lf 2617319431) (lf 2617319431)) (node (lf 11584834534455804051498) (lf 9445831937515448074282) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 13577380159482921549872) (lf 9664659480)) (node (node (lf 6510092313) (lf 7010591485112017682440) (lf 6510092313) (lf 6510092313)) (node (lf 99135754527527676485877768) (lf 9445795923012080205892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 70926620958785) (lf 109960827469896)) (node (node (lf 128104447385737) (lf 1098979471933243404) (lf 128104447385737) (lf 128104447385737)) (lf 8120901705) (lf 3440961) (lf 139646433132568)) (node (node (lf 91277957943850287122169870) (lf 1153011673150750756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16577798375) (lf 10939924564) (lf 9371765736944066543656))) (node (node (node (lf 79791760605869319544422404) (lf 1008911876090396736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638576148527) (lf 1153019369732145202) (lf 34638576148527) (lf 34638576148527)) (lf 16577880247) (lf 92368640786472)) (node (node (lf 1026915284316102818) (lf 9445777875628221857800) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1933520) (lf 3227913) (lf 5637390360)) (node (node (lf 1417261) (lf 1153029265336860684) (lf 1417261) (lf 1417261)) (lf 8657838161) (lf 3473749) (lf 94566053412894)) (node (node (lf 864788446778294416) (lf 8560118003799113007142) (lf 864788446778294416) (lf 864788446778294416)) (lf 128108541542568) (lf 13087244312) (lf 7379562415175108132908))) (node (node (node (lf 147337511018506) (lf 1071984262045827155) (lf 147337511018506) (lf 147337511018506)) (node (lf 4362592305) (lf 9445777902016500924472) (lf 4362592305) (lf 4362592305)) (lf 114852675792889672658419804) (lf 94567664648236)) (node (node (lf 22542605918217) (lf 1071946878649925644) (lf 22542605918217) (lf 22542605918217)) (lf 6510223433) (lf 3522841) (lf 1008900880973791256)) (node (node (lf 59926672416781) (lf 882783596854083598) (lf 59926672416781) (lf 59926672416781)) (lf 1925351) (lf 3408241) (lf 8321974302)) (node (node (lf 105015777091751) (lf 7010564482205951082538) (lf 105015777091751) (lf 105015777091751)) (lf 130307833233580) (lf 878307491996762156) (lf 864791188308672558))) (node (node (node (lf 96766755192968) (lf 6789149491433807593480) (lf 96766755192968) (lf 96766755192968)) (node (lf 1630403) (lf 1062963868517138492) (lf 1630403) (lf 1630403)) (lf 2105473) (lf 1144014370574942262)) (node (node (lf 57727649128457) (lf 882798990016725004) (lf 57727649128457) (lf 57727649128457)) (lf 974871) (lf 3391789) (lf 5637619736)) (node (node (lf 26941189349391) (lf 8707628904894762926116) (lf 26941189349391) (lf 26941189349391)) (lf 7852564517) (lf 3416479) (lf 7084324435803647606824)) (node (node (lf 66524279136281) (lf 1062942977796046890) (lf 66524279136281) (lf 66524279136281)) (lf 7449944145) (lf 123158389325908) (lf 8322482222))))) (node (node (node (node (node (lf 90119) (lf 8265006136212335362102) (lf 90119) (lf 90119)) (node (lf 11511056563710617518104) (lf 8560145027595900534826) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 8657936489) (lf 13087244408)) (node (node (lf 3691192343) (lf 6567806576947399835656) (lf 3691192343) (lf 3691192343)) (node (lf 13893181639) (lf 1099005860212703292) (lf 13893181639) (lf 13893181639)) (lf 70927023808609) (lf 9664692282)) (node (node (lf 128104447402149) (lf 1098971775351734284) (lf 128104447402149) (lf 128104447402149)) (lf 2023623) (lf 3195187) (lf 105558753935384)) (node (node (lf 61026184060943) (lf 8560081973902582349860) (lf 61026184060943) (lf 61026184060943)) (lf 15638241445) (lf 3383707) (lf 774711503206318120))) (node (node (node (lf 13355786375) (lf 123153356161082) (lf 13355786375) (lf 13355786375)) (node (lf 68723839311917) (lf 9445561724836340236336) (lf 68723839311917) (lf 68723839311917)) (lf 16577896691) (lf 9664053278)) (node (node (lf 1368227) (lf 882780298319200264) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 9445831971600308535400) (lf 119310502109321) (lf 119310502109321)) (lf 141304291655872) (lf 9664659540)) (node (node (lf 8560118009301034123428) (lf 127550328635404) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 761931) (lf 3342661) (lf 139646433460248)) (node (node (lf 4362477613) (lf 765703200144965670) (lf 4362477613) (lf 4362477613)) (lf 16577781927) (lf 139651064135806) (lf 864783495485456424))) (node (node (node (lf 110512261177481) (lf 1008916275747618888) (lf 110512261177481) (lf 110512261177481)) (node (lf 69823216705567) (lf 855785088431390776) (lf 69823216705567) (lf 69823216705567)) (lf 66528306077753) (lf 92368641097768)) (node (node (lf 88859811120682653817520134) (lf 792711602964119564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 100949364644900102929465414) (lf 3195149) (lf 92362869375000)) (node (node (lf 33538124898341) (lf 1071986461069115404) (lf 33538124898341) (lf 33538124898341)) (lf 17181712600) (lf 3318163) (lf 123151745138718)) (node (node (lf 12416606373) (lf 1062940778772791334) (lf 12416606373) (lf 12416606373)) (lf 1925227) (lf 107215269134366) (lf 864785694777147436))) (node (node (node (lf 9961448981879698046982) (lf 855758700151930888) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106115691389105) (lf 882809985133166652) (lf 106115691389105) (lf 106115691389105)) (lf 2089087) (lf 109960827043886)) (node (node (lf 31338833174537) (lf 855775192826560524) (lf 31338833174537) (lf 31338833174537)) (lf 123709085573265) (lf 3227941) (lf 8053440536)) (node (node (lf 90673421238059478307602444) (lf 9445588727742406836238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1925315) (lf 3252619) (lf 105561438289950)) (node (node (lf 7010591510958326464662) (lf 7231952432688632627242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140203773452495) (lf 123158389325882) (lf 1008911876090232878)))) (node (node (node (node (lf 2483101701) (lf 1008906380142968886) (lf 2483101701) (lf 2483101701)) (node (lf 12416639145) (lf 9445588743135569625130) (lf 12416639145) (lf 12416639145)) (lf 8657936433) (lf 9664053272)) (node (node (lf 3825410057) (lf 8560054936911655288840) (lf 3825410057) (lf 3825410057)) (node (lf 8486430125394151096454) (lf 1153051255569743932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 70926889590881) (lf 105562780631104)) (node (node (lf 101716168335497) (lf 1062946276330831884) (lf 101716168335497) (lf 101716168335497)) (lf 6510288981) (lf 3277113) (lf 109956800512024)) (node (node (lf 34637770743823) (lf 8560118002699601379364) (lf 34637770743823) (lf 34637770743823)) (lf 16443547845) (lf 3539327) (lf 1008898681950552104))) (node (node (node (lf 11208417415) (lf 139646433427514) (lf 11208417415) (lf 11208417415)) (node (lf 35738356244511) (lf 1071953475719888944) (lf 35738356244511) (lf 35738356244511)) (lf 68727329300565) (lf 109960827043870)) (node (node (lf 10773096719422698307588) (lf 1071931485487333384) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8560262142083443769540) (lf 3219847) (lf 123154967003232)) (node (node (lf 32438747504683) (lf 140746078781452) (lf 32438747504683) (lf 32438747504683)) (lf 8389402717) (lf 3359055) (lf 864783491727163422)) (node (node (lf 97318390276241) (lf 8707628905994274553894) (lf 97318390276241) (lf 97318390276241)) (lf 7047274569) (lf 13086703640) (lf 1008898683830009896))) (node (node (node (lf 109962438189190) (lf 123153356161108) (lf 109962438189190) (lf 109962438189190)) (node (lf 69823216607263) (lf 1062950674377441336) (lf 69823216607263) (lf 69823216607263)) (lf 113643749955258445950812216) (lf 1144006673993547816)) (node (node (lf 819747502366670982) (lf 828752495148040204) (lf 819747502366670982) (lf 819747502366670982)) (lf 114363102445710) (lf 3162383) (lf 1008898681950502936)) (node (node (lf 59927477723179) (lf 738668408241160206) (lf 59927477723179) (lf 59927477723179)) (lf 876647) (lf 3490145) (lf 1008906378532012062)) (node (node (lf 1515685) (lf 8781713119864653971494) (lf 1515685) (lf 1515685)) (lf 15906726059) (lf 123158389325854) (lf 900814491796176940))) (node (node (node (lf 113259362508934) (lf 1098953083653816328) (lf 113259362508934) (lf 113259362508934)) (node (lf 106115624272048) (lf 1098982770468175932) (lf 106115624272048) (lf 106115624272048)) (lf 141304358953151) (lf 9664692270)) (node (node (lf 26940786647049) (lf 1062940778772611084) (lf 26940786647049) (lf 26940786647049)) (lf 123709085524113) (lf 3227943) (lf 100061195714584)) (node (node (lf 130304007577765) (lf 8560036937906308562980) (lf 130304007577765) (lf 130304007577765)) (lf 8929278100447367282850) (lf 3449251) (lf 109959216431134)) (node (node (lf 9076653869361651826838) (lf 8781478934883053535274) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 139654017663182) (lf 107215269593152) (lf 113255335444526)))) (node (node (node (node (lf 4630814725) (lf 927847081589604410) (lf 4630814725) (lf 4630814725)) (node (lf 34638710399019) (lf 9003056036550084984874) (lf 34638710399019) (lf 34638710399019)) (lf 7047094321) (lf 109960827043864)) (node (node (lf 4362330137) (lf 801715504489578504) (lf 4362330137) (lf 4362330137)) (node (lf 57729259970569) (lf 9445777905315035807806) (lf 57729259970569) (lf 57729259970569)) (lf 70926889394241) (lf 1144019868133081152)) (node (node (lf 128104984289445) (lf 855785088431357964) (lf 128104984289445) (lf 128104984289445)) (lf 6510288969) (lf 3350935) (lf 113258019799064)) (node (node (lf 61027123585063) (lf 1044925280483246116) (lf 61027123585063) (lf 61027123585063)) (lf 7047274535) (lf 107215269789760) (lf 819747496795750440))) (node (node (node (lf 40134926082057) (lf 900825486912454720) (lf 40134926082057) (lf 40134926082057)) (node (lf 35738356146207) (lf 9445795912016963928112) (lf 35738356146207) (lf 35738356146207)) (lf 8121147447) (lf 9664692254)) (node (node (lf 10773348923200854310916) (lf 9445588724443871952904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8560262142083443753096) (lf 3547567) (lf 139647641436284)) (node (node (lf 11544125602) (lf 1062953972912341004) (lf 11544125602) (lf 11544125602)) (lf 1040479) (lf 3375445) (lf 864785690750451742)) (node (node (lf 97318323159184) (lf 792724797909237798) (lf 97318323159184) (lf 97318323159184)) (lf 66527500509225) (lf 123156241842200) (lf 819749698234925100))) (node (node (node (lf 2885804043) (lf 1144037459111116896) (lf 2885804043) (lf 2885804043)) (node (lf 17047216310) (lf 8560145035292481929272) (lf 17047216310) (lf 17047216310)) (lf 8389615675) (lf 927836090902626348)) (node (node (lf 1384489) (lf 936838887815544844) (lf 1384489) (lf 1384489)) (lf 53331750412361) (lf 3375385) (lf 94561892663320)) (node (node (lf 59926672416805) (lf 765690006005432334) (lf 59926672416805) (lf 59926672416805)) (lf 1990885) (lf 3309929) (lf 5637619742)) (node (node (lf 31339772796967) (lf 8707655929791062081578) (lf 31339772796967) (lf 31339772796967)) (lf 8389500973) (lf 139651063988254) (lf 1008900882853265452))) (node (node (node (lf 114908697059465) (lf 738665109706276872) (lf 114908697059465) (lf 114908697059465)) (node (lf 1597507) (lf 1062957271447273532) (lf 1597507) (lf 1597507)) (lf 140754603065534) (lf 1008906381753581622)) (node (node (lf 57727112224777) (lf 828755793682972684) (lf 57727112224777) (lf 57727112224777)) (lf 974937) (lf 3195179) (lf 105557411708952)) (node (node (lf 129753983303844) (lf 7010528450110397169700) (lf 129753983303844) (lf 129753983303844)) (lf 7315693637) (lf 3219847) (lf 123153356161054)) (node (node (lf 66524816023607) (lf 882798990016872490) (lf 66524816023607) (lf 66524816023607)) (lf 7449976913) (lf 109964249989192) (lf 123153356161070)))) (node (node (node (node (lf 2617368583) (lf 1008916274136809530) (lf 2617368583) (lf 2617368583)) (node (lf 11585104751533025091626) (lf 828759092486406192) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 13577380159482921353264) (lf 9664692248)) (node (node (lf 303139) (lf 8560117987306438590472) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 9445777915210640457808) (lf 128106595147973) (lf 128106595147973)) (lf 8657838145) (lf 113259362025550)) (node (node (lf 101716705222793) (lf 1153022668266995724) (lf 101716705222793) (lf 101716705222793)) (lf 5973286937) (lf 3547567) (lf 123153356161048)) (node (node (lf 1450033) (lf 9445588739837034741796) (lf 1450033) (lf 1450033)) (lf 15638257863) (lf 13087408212) (lf 864783491727310888))) (node (node (node (lf 9740205152083657170950) (lf 1008911877701107776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34638576148511) (lf 7231979458684443410482) (lf 34638576148511) (lf 34638576148511)) (lf 17114783975) (lf 819747500822282280)) (node (node (lf 30239724216359) (lf 8781713103371979554824) (lf 30239724216359) (lf 30239724216359)) (lf 1933508) (lf 3260681) (lf 8053309464)) (node (node (lf 26941055131685) (lf 1062977062656868364) (lf 26941055131685) (lf 26941055131685)) (lf 106390194929471084095537232) (lf 3490133) (lf 94566321848350)) (node (node (lf 1466419) (lf 855775192826740774) (lf 1466419) (lf 1466419)) (lf 1049465172316979368) (lf 107213658325022) (lf 7600923344060025405484))) (node (node (node (lf 1206988890263601156) (lf 747672307484426248) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362575929) (lf 9003074058645175894072) (lf 4362575929) (lf 4362575929)) (lf 114852675792889672658419772) (lf 94567664681004)) (node (node (lf 57727112241189) (lf 1153011673150554124) (lf 57727112241189) (lf 57727112241189)) (lf 14027448521) (lf 3359007) (lf 94566053412888)) (node (node (lf 33538124849165) (lf 1044913185855340558) (lf 33538124849165) (lf 33538124849165)) (lf 1990887) (lf 3441009) (lf 139646432919582)) (node (node (lf 101717107859607) (lf 8707664936990316838954) (lf 101717107859607) (lf 101717107859607)) (lf 1957999) (lf 107213927415852) (lf 1008906378532012078))) (node (node (node (lf 114358941237384) (lf 747672308961034248) (lf 114358941237384) (lf 114358941237384)) (node (lf 1613893) (lf 1071971067906097212) (lf 1613893) (lf 1613893)) (lf 70927023841401) (lf 105562780467258)) (node (node (lf 57728185999369) (lf 936842186350477324) (lf 57728185999369) (lf 57728185999369)) (lf 103367511432038938879508502) (lf 3408175) (lf 123151745237016)) (node (node (lf 61026184060971) (lf 8781415881189735350308) (lf 61026184060971) (lf 61026184060971)) (lf 6778560549) (lf 3441021) (lf 7379472340983537303592)) (node (node (lf 35737953443865) (lf 1071950177185005610) (lf 35737953443865) (lf 35737953443865)) (lf 7449944113) (lf 13087211604) (lf 139646433427502))))) (node (node (node (node (node (lf 1597575) (lf 864791192066850870) (lf 1597575) (lf 1597575)) (node (lf 11511308769138242404392) (lf 8707718980185845383210) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 7315726417) (lf 9663922200)) (node (node (lf 3691241495) (lf 6789167505832317108232) (lf 3691241495) (lf 3691241495)) (node (lf 13490512007) (lf 1153049056546455612) (lf 13490512007) (lf 13490512007)) (lf 8658083937) (lf 139647641436218)) (node (node (lf 101716705222823) (lf 1153014971685486604) (lf 101716705222823) (lf 101716705222823)) (lf 2023575) (lf 3424567) (lf 1008911876090232856)) (node (node (lf 34637770743847) (lf 8707655926492527198244) (lf 34637770743847) (lf 34637770743847)) (lf 16443613413) (lf 3408255) (lf 9371720700947792756776))) (node (node (node (lf 10134610055) (lf 123153624596538) (lf 10134610055) (lf 10134610055)) (node (lf 1564735) (lf 936845484885508144) (lf 1564735) (lf 1564735)) (lf 135256306770098) (lf 100065222246430)) (node (node (lf 1400995) (lf 936823494652952584) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 9445831973799331790956) (lf 128106595131529) (lf 128106595131529)) (lf 141304291655872) (lf 9664692308)) (node (node (lf 8560118005452542083208) (lf 129749620326412) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1007709) (lf 3408201) (lf 774711497837576222)) (node (node (lf 4362477609) (lf 7231889380094826070054) (lf 4362477609) (lf 4362477609)) (lf 15503777959) (lf 13086474264) (lf 8265042157312772997160))) (node (node (node (lf 92368641532038) (lf 1008919572671791182) (lf 92368641532038) (lf 92368641532038)) (node (lf 34638307647519) (lf 882806686598266936) (lf 34638307647519) (lf 34638307647519)) (lf 70926621024313) (lf 1008898685172187176)) (node (node (lf 88859811120685952352403462) (lf 78069352218636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 100949364644900102929432590) (lf 3244301) (lf 864783491727163416)) (node (node (lf 24741897609229) (lf 1153051255569743884) (lf 24741897609229) (lf 24741897609229)) (lf 17181712592) (lf 3408225) (lf 139646432821278)) (node (node (lf 1466533) (lf 1071947978161750054) (lf 1466533) (lf 1466533)) (lf 7315742763) (lf 109964249595934) (lf 900814489111822380))) (node (node (node (lf 9961593105863866925062) (lf 882780298318807048) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 141300197744825) (lf 1044939574134423612) (lf 141300197744825) (lf 141300197744825)) (lf 115457138711704186634747998) (lf 113259361976366)) (node (node (lf 57728185999399) (lf 882796790993436684) (lf 57728185999399) (lf 57728185999399)) (lf 15101206729) (lf 3309861) (lf 8321875992)) (node (node (lf 97318390292645) (lf 6494001601647080685604) (lf 97318390292645) (lf 97318390292645)) (lf 1925283) (lf 3375481) (lf 1144019866924613662)) (node (node (lf 9076653869361651925158) (lf 7674674290458467172394) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1144045712696983758) (lf 927848738507571264) (lf 105561169854510)))) (node (node (node (node (lf 4630585349) (lf 1008906380411404342) (lf 4630585349) (lf 4630585349)) (node (lf 12953526441) (lf 9445615764733333897258) (lf 12953526441) (lf 12953526441)) (lf 7315529777) (lf 100065222246424)) (node (node (lf 10330573028832560988168) (lf 8707628889501600137224) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1646665) (lf 1153052355081388092) (lf 1646665) (lf 1646665)) (lf 70926889590849) (lf 1008911879311720512)) (node (node (lf 128104447402121) (lf 1098975073886666764) (lf 128104447402121) (lf 128104447402121)) (lf 5973385289) (lf 3359035) (lf 109959216431128)) (node (node (lf 61027123585067) (lf 855774093315112996) (lf 61027123585067) (lf 61027123585067)) (lf 15369543845) (lf 13087211555) (lf 92367298609192))) (node (node (node (lf 13356032135) (lf 900825484228100160) (lf 13356032135) (lf 13356032135)) (node (lf 69823350956091) (lf 1098975073886765104) (lf 69823350956091) (lf 69823350956091)) (lf 16443654372) (lf 9664364574)) (node (node (lf 10773348923201055662114) (lf 1098953083654209544) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 7969930299079227113608) (lf 3252619) (lf 1144037460319125600)) (node (node (lf 58827831877675) (lf 882809985133166604) (lf 58827831877675) (lf 58827831877675)) (lf 8389369941) (lf 3440975) (lf 900812289282998302)) (node (node (lf 106114751766673) (lf 9002776811174164250662) (lf 106114751766673) (lf 106114751766673)) (lf 8121032777) (lf 113262784528408) (lf 92367299215400))) (node (node (node (lf 109962438246537) (lf 1144037459110920276) (lf 109962438246537) (lf 109962438246537)) (node (lf 140200686117047) (lf 1098979471933276216) (lf 140200686117047) (lf 140200686117047)) (lf 113643749955258445145505848) (lf 819749699845537836)) (node (node (lf 1035927981128999074) (lf 90163980304396) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 130855844044942) (lf 3211535) (lf 92367030124568)) (node (node (lf 59926403964941) (lf 6272640660667535507470) (lf 59926403964941) (lf 59926403964941)) (lf 106994141370981130044981282) (lf 3514795) (lf 105557411708958)) (node (node (lf 2007205) (lf 9445795906519405789222) (lf 2007205) (lf 2007205)) (lf 16040943787) (lf 13087211550) (lf 9371846803936382615596))) (node (node (node (lf 13825605775) (lf 1152996279987568648) (lf 13825605775) (lf 13825605775)) (node (lf 140750441922744) (lf 1153025966801928252) (lf 140750441922744) (lf 140750441922744)) (lf 141304358887615) (lf 139647641436206)) (node (node (lf 57727649128485) (lf 1071947978161569804) (lf 57727649128485) (lf 57727649128485)) (lf 696403) (lf 3260711) (lf 1008906378532012056)) (node (node (lf 96768634470564) (lf 6494019616045590200356) (lf 96768634470564) (lf 96768634470564)) (lf 1876069) (lf 3473785) (lf 109959484866590)) (node (node (lf 1515577) (lf 9002839863767970807850) (lf 1515577) (lf 1515577)) (lf 139654017630414) (lf 107215269625920) (lf 113258019799086)))) (node (node (node (node (lf 1105927) (lf 105558753935418) (lf 1105927) (lf 1105927)) (node (lf 33539064487979) (lf 9445777894319919530026) (lf 33539064487979) (lf 33539064487979)) (lf 8657707057) (lf 9664364568)) (node (node (lf 6509813785) (lf 7010564463514253410312) (lf 6509813785) (lf 6509813785)) (node (lf 57729796874249) (lf 9445777908613570691140) (lf 57729796874249) (lf 57729796874249)) (lf 8658034785) (lf 109960827142216)) (node (node (lf 101716168319113) (lf 1044936275599491084) (lf 101716168319113) (lf 101716168319113)) (lf 8120967257) (lf 3375425) (lf 123151745450008)) (node (node (lf 61026049777679) (lf 1062939679261163556) (lf 61026049777679) (lf 61026049777679)) (lf 7449927719) (lf 109964250185800) (lf 8264961092519480180776))) (node (node (node (lf 9740061028098481635332) (lf 927847081992372288) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 69823350956079) (lf 8707691962986127622194) (lf 69823350956079) (lf 69823350956079)) (lf 8523800631) (lf 139647641436190)) (node (node (lf 11611218085) (lf 9002947931467330224136) (lf 11611218085) (lf 11611218085)) (lf 15906513093) (lf 3178761) (lf 94560953024536)) (node (node (lf 128654404575394) (lf 1071961172301299724) (lf 128654404575394) (lf 128654404575394)) (lf 778271) (lf 3391829) (lf 900814488306286622)) (node (node (lf 105564995944592) (lf 8560081975002093977638) (lf 105564995944592) (lf 105564995944592)) (lf 108807751456828358694338600) (lf 123158389325848) (lf 864785690750566444))) (node (node (node (lf 1206988890263601156) (lf 1144037459111149664) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1581121) (lf 9445588750832151019576) (lf 1581121) (lf 1581121)) (lf 8523833403) (lf 94567664353324)) (node (node (lf 26940786663461) (lf 1044925280483049484) (lf 26940786663461) (lf 26940786663461)) (lf 5436465225) (lf 3473689) (lf 864785690750451736)) (node (node (lf 33538393350157) (lf 792711603769704462) (lf 33538393350157) (lf 33538393350157)) (lf 1876163) (lf 3285391) (lf 123151745237022)) (node (node (lf 34638441930791) (lf 9002803834970951778346) (lf 34638441930791) (lf 34638441930791)) (lf 15906726061) (lf 107213658980392) (lf 94566322470956))) (node (node (node (lf 114910844559503) (lf 7231862342004387381256) (lf 114910844559503) (lf 114910844559503)) (node (lf 565315) (lf 1153029265336860732) (lf 565315) (lf 565315)) (lf 1153061708850118846) (lf 100065222787126)) (node (node (lf 31339370061833) (lf 93462515236876) (lf 31339370061833) (lf 31339370061833)) (lf 974919) (lf 3244331) (lf 109955995090968)) (node (node (lf 129754184655012) (lf 7674611236765148987428) (lf 129754184655012) (lf 129754184655012)) (lf 7315693605) (lf 3375485) (lf 123153624596510)) (node (node (lf 31339772715033) (lf 936842186350624810) (lf 31339772715033) (lf 31339772715033)) (lf 7449976881) (lf 109964250021960) (lf 123153624596526)))) (node (node (node (node (lf 9597689991) (lf 109959216431162) (lf 9597689991) (lf 9597689991)) (node (lf 35738222026797) (lf 8560118009296671146032) (lf 35738222026797) (lf 35738222026797)) (lf 13577380159482652917808) (lf 139647641436184)) (node (node (lf 319523) (lf 8707691939896383438856) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 9003074085033454960744) (lf 128107132035271) (lf 128107132035271)) (lf 141304358772929) (lf 113259362320462)) (node (node (lf 128105521225897) (lf 104457765879820) (lf 128105521225897) (lf 128105521225897)) (lf 8120901657) (lf 3178821) (lf 123153624596504)) (node (node (lf 3288719405) (lf 9445795905419894161444) (lf 3288719405) (lf 3288719405)) (lf 15638257831) (lf 123158389719136) (lf 1008898681950650408))) (node (node (node (lf 9740205152083657170948) (lf 1008911877969543232) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 69823216705591) (lf 8560145031993947045938) (lf 69823216705591) (lf 69823216705591)) (lf 17114783927) (lf 92368640884776)) (node (node (lf 88858040197222780681601030) (lf 9445795890026731372552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15839396036) (lf 3293449) (lf 8321744920)) (node (node (lf 33538393350187) (lf 1071984262045827084) (lf 33538393350187) (lf 33538393350187)) (lf 141302345441489) (lf 3539285) (lf 100059182383134)) (node (node (lf 11289920815357227327522) (lf 882796790993616934) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1049465172316979368) (lf 94568939094046) (lf 864785692092792876))) (node (node (node (lf 147337511018500) (lf 765686706262343688) (lf 147337511018500) (lf 147337511018500)) (node (lf 4362575921) (lf 9445795916415010439224) (lf 4362575921) (lf 4362575921)) (lf 114852675792889672658288700) (lf 1144008873016803372)) (node (node (lf 31339370061863) (lf 765703198936973324) (lf 31339370061863) (lf 31339370061863)) (lf 15101206735) (lf 3473695) (lf 94566321848344)) (node (node (lf 59927477723173) (lf 1062927584633257998) (lf 59927477723173) (lf 59927477723173)) (lf 1892547) (lf 3457393) (lf 900825483422728222)) (node (node (lf 135802102669479) (lf 9445534699940041080874) (lf 135802102669479) (lf 135802102669479)) (lf 8523735119) (lf 1008906383028650038) (lf 105557411708974))) (node (node (node (lf 114361021636750) (lf 8560036922513145774088) (lf 114361021636750) (lf 114361021636750)) (node (lf 11953940559313576148996) (lf 1153035862406725692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8658083965) (lf 9664364602)) (node (node (lf 97318121824421) (lf 1044928579017981964) (lf 97318121824421) (lf 97318121824421)) (lf 1777863) (lf 3178801) (lf 8053538840)) (node (node (lf 34637904994343) (lf 9445498667844487168036) (lf 34637904994343) (lf 34637904994343)) (lf 15906709733) (lf 3473789) (lf 774711500521963560)) (node (node (lf 66524816023593) (lf 1098971775351881770) (lf 66524816023593) (lf 66524816023593)) (lf 8657952849) (lf 13087244372) (lf 139646433460270))))))
set_option maxRecDepth 524288 in
private def p16136 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2be43df830b05fe2c5c3dd82d70f7a0a8c03087350f62020c3e187c50f0a14d426e809304821eda3c2c42b065e0bca2ecc5d905d62c9a316c2c5083214ce29985628bb7114c23445d98f0a1b5c55681ef0c5a02343e181fb0f661efc2ec85db06860c041818ae3116e010400448b7916e10ac3e24ae3839607ac3e0c0c9001118b63df86d70f820c6431687c29597018403e4aad8dae2c9c55687c2958f2c7c1784aad8f8a1efc189842b065e0bcc555856915620d1c3dd847b075e1142375c3e3058d1b061b988768c5b1f142c2c32b091a10ac1988aad05e515ee21f84728aeb0324563429988920bdc14c457387c20924235456d87a20aea2b5c4e70992017a012c0250611159624186c085f30c7417c41d9886e07620f3c48303cd0ad605482b481630df4058450b814a142a2abc0a71595154e04f8ae28aa3029c578454583fe1baa19ec0e90c5902fe04f80be8187027c06140c7813e031a060c09f018104c6050813082670284099427f84ee09fa057c09d015d0bce17782f285e30bbc178433186620cf2234c33508d1024e19b809288cf0cd423342c786660b1a162c333058902b604e80ac8977159425d45438aea150a290c5750a41138e2ba84e28a8315b42a045258ada15aa27dc57b09f5143e2c2850e8a2b145429244d38a8a134a25fc545097d14362ab850c869f15cc1a744cd8ae613321a7c551069d150e2a9834e85fb150c17e45418a820bf2599c395018b027c0624b1386622c4a235c33508d52bbe0528aee95d302845744acd814a2b32259c0a709652cc61d18aae87df029c1f7428184f20a0205dc0a30175034e05280d2826b029c09a40d1814a0342067c0a5019d033605280cc851b09ec1464139814e04e209bc0a7026d070e05481c2962f0c8458b44398872109a573c0a515cd2b0e0b38ac28f0b1e145934b2f86420d123c2c7850ca228ce17583468f0b19443e1852707622ac41e08af9067e28cc3c2852694672ac43dd85db14660b5c3de8b0d05760e241404a33836628ca596c28505c60aca226cb1b08992c9e36b8b270f812cae1c0842f16530d741dd4b27812e1cd257dc43d15f51df613e82d3057114a63be8528964b14f42c04b21870a0ef258bc2e7068512c625882628b07160c1314afd8ada14a23c3c457066a08fc21b84688a232bf4288478583421ec23c1c1f90f0310d4227477f85060a6a3bec56d0ab91dee05181d08a9f02ec0e8453d8a9e14f2296c5850a591b0619a84330d811c9e053850a83b309240ec46c187c2107c2358561960615622afc5610abd076605e81d88a3315e428c4307963e11320f3c32f0d8107960f2830703cd1b06229843305de0c442158b208c730bbc21582f28a6f0b2403745278f061b0418f877f05de1e14197842b0a4e15ec29b82f28a4f1e0c39386c1012e1e0431c8ab10efa02543bd83af0efe1e142158b17063e15a4293844908a20bdc219808d0f0e0a6c24f8b2385a60d1a590c2f30a6e14f42bd854f0ad2161c2c0844908ce0fc422d4b1f955615a258ec57b0a212c062298b0096372c0c2b34b19887210f41b64b178f06122c3c245318ac214c258ac31b075e113a589c31505b60cf2588c39f07792be617583428a0f15b4283458395f2160a587c19114592c3617082b896170dfc1ed454d8a9e1532584c28706112c1e1cc8b0586fe0ef228ec4550442117a284c51d0a112c0e2c2858296030cd421b824b08d115e62bd85788a7314e422f856d0af92bfe2b6853895fb15ec2c34afb873211c257cc5850a2d02c600a80b089d300e41d3c4e90ae612da1d2c3a7074a0c2257bc3cf07d113662a784d895eb0dfc1dd4af382760f6a059c09d01652bbe1cf8aee95e30f3c09b4aef8052034a576c37f15d70e7c08583ba95d30f240c8805502612b9e1cf810b15992b96013830895c701540c4813095c32b2427040b5813a02d256fc26503712b76143800895b7014c02e4ad980a2015a56bc3cb07b513162ba84c495ab0d8c1ed44f789ee12bc55a44ad895a131402b41bf813e07540df44ff89d215cc27f81a889b70e2c1ed44b5896a136a569c39f07752b460178308959f0e641de4acd80520342565c0cf06b604e2564c57309d113b61cc83ba895f12bc2764ac7811207b2562c4eb09eb15d427a4ac381fe028c05d8353026d142e1e681368a07081c28185730a152b0627984c2957f09e41c7828089e715cc27945058aea141255ec30303d913262a284c8895712ac2794ab7898e148e2b28522895712ac55b4abb80a6053c02e4ab981460e3c05d44e58aca139255bc4c300b92ad6050801d0312030a26ec58509b91cbe1cc83b88d8707fc0fa82010d851bae0fc82030dd518b600d83950185185630a8689012a18b22b7c78307661f2a295c20f04e512ce1e68138896315ac2b6851a87870f0c39783b10ed90be62b78571096212cc29584d905360be40474ab38ac214aa558c32105da0d0a1e1c3b3075e1cc21e0c3c306a20f02151c2df05990a76151829d06112abe1e783ea856b070c1b1813885630ad417f82b0955b151c555c57b0a6d14ce259853295530a1416e82cc87df0f3c09c43ed87de0d6c1f648d3887e094a3bac3fb07ea2a023b1c7750ec620f404b87088eeb234c3ba80950e39234e04d80990d7921de04e80b090cf21dc008800d10cd21de469800b10ed) (q (ReplayFast.packedGroup 6 0x114c41446cd8f2e1bbc0fc86cc8f2f07ec10187968db71b6c5dfc2230df92ef6188831b10852eee15486390e2d2ece111812d13c12ec61e88176957b143c10e412586022af2024c12b016e04940244b658c4e2cde04b860e964b042458dc02300952b1e096821c9483010c15946d3834606943694a37875e0ec43204a2f88561bb2512c1a70c11281e52689eb042e28da4eec9dd140e290410b8a6893bb28944fd821313b9289610c82151471112e13d8308814b0c44517403f815202940f5403d807a09741308a30807b289412f8a50800300f4000803e85eb112c17a8450945f2b1c228485b86222eea2e8c5d10ba600222b0c56108391cd617187348faf087c0d282628f032c9417846c985fe0d0a2f9c3b1075e1b222dcc607013218622d2c31f0fad04ae107812a8ae705045b2450b886e15ca09ec13d145d0c661548318847f2c6c232823e871b0c7c3c04335871a0a02058c39915e9027604e80b085b705a428541e7866a079a16acb1305b6152c2af8420858b0b5414182c48b47168c24a848d0bd9168e2f7849b0c0916660d781768b2f0d941ab83db1771150659b8580863b0c34197842b091a14e417942af863a2ee2156c3af0b2d011613c827b06be0d5c19082ed055a0abc02283ba884f10ac552433785d60ae218ec27905720c741758b1705be0cdc24f834506022ec219bc59106be0d941f3835707720cdc04185a30b4a16842cb859907be0c7c21983af084e0a0c42d8540863b09e415c83d10b72025c5d985e505d217cc18e860308aa0d941b5836906be0d5c29486010bf62eee215845c8b7309e415c82d30b7616e42db85850b652ee613c82bc976f0ba415c42d187d20b425dac11301752ece2cf80970b212ec65a8847090ff21fc4c648fd85b2235646a88fc8ca302ac5a9815f12f514a61b685290ca212443024baf822a153a095c0b7035604aa5d6c5eb0926180a328c36d0c0214a624b848b0c05118e16b877f0a52108222ec32f0ca20bca193c45d064e118a2c2c3170b092eae23d82729753025c3054b09863e2c243c047f984461a023b2c7f9090e120c3fa433d907e1d9404b870a813f027c19e4ba795c202ca5d2c0950d992e7e5cf80b29747025404c86da97430e1408d80ba973f12fc2734b9d842a1a025cdcac115d12e6602b80b4972f0f1c09847ef87be1fba3fec3a3019d1fe63fe84970ff12e5601480cc9037093440d4b93804603425c8c02301991e6e011839f01a11cce00c80368e571cac39982470f351cae12682490e552e3e27280ac971b2b845c04057967a015a5c5c01b16f92e261d180d0970f063402a8130970b006c0624b83879204c25c0c01d032e2df25bfc08d006d2df61cb80c296f70f5c1b641ed805207b25bcc01d072a030a323c6210c8e025c3044b7787462b32056c01101592dd6014807096e7004c13f8ab700b12dc6006887696df00bc01482cc96db0f340b4813696d70f2c1d182c907d52da6008887696cf14542604b6580a605e40984b63812e026438244678866120c233404d8042013218ac31516c30cb419849939212260c0b08a2a913b05dc09b41bf884606fa3d3c3b1075e1e9a43fc89d01b203c443f489d913a036c4dd4989851e0ee24bbc16f0a4d248e4c4815d122115be29383b10add235646a8993028e248a46ac14b028a235247ec9f711fa05744bb4b5396c22d4c47b8149119d2d4e0a78b5296c3249c4cb814713f525ee5b0814b02ba25ea5b0c901028a23625afc0dd01c6260a49acb5f16c2281c0a5893496c305340b188f896bf29a44f9814f123d2d7630083af0be52d6e4f98147123d2d66489844712592d5e496814714012d561d78a868d031a0430880970c512d4e0b0897296a30d7c1b283ea86530ca41624b4f86b60ee25a6c525089d2d2e174808096930a2403482cc8d5f120c3574b47835609c2424c2e5068d1fce42483e30fe52d160bb8b43896605ba199c48309161ad217ec33305060bf25a0c063087710ec0494b3f886a2c9a59ec4e5098d275e04b877892df25bc59e89d713a205744794b3d827a054c0a888f693af05140a3890892df275c4c188cb029625ba4ebc9d71192055c4b94b3b827a05540a889fa945f05140a48a2a93af050409f88ce921f28bc487814b13ad2c6e58d824d04861d2258dc73f048a1f6211fcb1b047e092c3a04b1b848e08ec124875c85530c5c154484d89ba01ec03080928e332c6c22746bd810e021435e42a986220c7c38b429f85520a7c184439d873a0e6c18443198e320c644264b398e76025c36e446985ba0ae2183c32b060d1136229844d08d12cde2a68330966b186c31980970d5516360d581768a1314242c64b27862210ac197830696132c6c3c3446b87c211aa578c3cd09b510ee21d82c688af115c121846895c70bc4556c27d05711f0e24b87c2916f2adc13f47d784060ec422847c589161f523e1c4910fad0a3614683088a8315042c44285850a0b2a3dfc06900111ef658687bb85020e2415d47b7876a1e0a2edc4370bb504960118124860f0c1c1794651964a116a2ecc5d90ca1137e00f8048884f122c2298433084d10ee29884de804f009c584442787be119a0e0c43b0382109a17ec2fd15660a6a3d9c4530866119a3d8c35d085d1e060fd87808e6b0a141664387870e0f6a36bc0890011176659385d90dae) (ReplayFast.packedGroup 6 0x1f4127843f03d901a6013808303f607bc034809702461e5c40585df0bc206c4571800904da14d402082271099048e10181f50256048c22a8bc70a4e1e345718223025a090455e853482571e7c091c1b1012501a610181fb0336025c40c88050bd217ac41d87a308aa0cbc215820d0bb2088c22f803f8b0214f4571402780d2066c0d280270e2e1bf422a85b7164e1b6c21a81f50ddd009e0cd803f00d20694154832d03fe0a9419685b30b621bb40048027041e06c402081bd00f604ac05b8aef0245009e2d886cb04361c34174827b00860aec159807d004e0e6c57a41bd841e06f210dc2f30ae2153458941ff865a066c03481a50552082c0fa8597037a10ac2c2830715c60b4c2188aff057615f41e8845b08aa16ac36b829a83eb06bc04941bd8dc61bec0de86d8834b1bd43838455062e1c1410d831d044617642da82d30b09024e1058bce80e312841374069863e00fc0cd8069012e06940ff845500e210ac5718b2708ba2aac21a83d10ad20aec17a82e9075e2022038c1ff0106202c11e80710ace15c426e84d901262f54030803300fa0b8442380630fe101c62fd85f90012202c1c683ab00e21ea40fa82e904f62902038c20f008204ac15140698336025c034820b05ee10ac571853f155612d42b48bd505ea00cc1d582fb165a0ba4159807d050e01c217dcae315fe15f4215832f05f6115422f8223179e06bc0d8856e85f70ebc40e42f7854606bc5e742a38fe2208c3e881bd826a2eca034c31f107606f4215883115c62aac2b48bea807f066c01f82a306460c2c1818301043601a438b8b3f0ddd01a61968069054b10ac183858515c610d41698aff0dd215f422a856d08b501a62d985b105d2002415d82b9008601a2151c03f06460c0c180819b034a025c0ff845505d20aec15c83d1053a0a9442d8b4b035e06c45b687f10fa21ea40968223076227e20ffc803167e208a0d2c097100a2cfc41d403f83fe0c8c185819b007e1c5c0d286fc807f0c0c180830b0646086c105803f0536115417482bb05720f4413c82a510b60024034cb4b00d206bc0d88b6d0e261b6455c88fc853700fc37d85ad0b0a002403482d90df1086e37a81a50e0907fe191830b06060c040cd81bd041600fc04b81ff08aa0ba415d82b907a209e414e82a510b600245a5807d035e06c401487a9157221fa0ffc03f1046179459382e9086600244148043049e07b403e41bd812e206441d81a585d21154215856d08b9066e04a81a70c3a12c40d3809515620bac2da87010dbe087c116871115f2069414d81ef03fe1b4437982ff0b761b9c09682a3037a13f45fe819a837b2c7410d81bd0f810a8e030806305461c5214dc3af09622be417f822d06360bac0d380950fae145c28d84dd0a4a2bf422782fb05ee024c030807d054600cc38a82d7053512c60d38327812a026438f42f386361eda0facbbd10161edc42141a7834e1b4c04a82570dee183c289843503ea08cc58b8615075e2c542b4857905e612c4110861085e7067412f81a5144a0c9c179860a8def1b4c04a8ab105d62be42da830b145e07d404a8ab115f20c2c17586f7075e2e8a517c6e9145e2ab437642f387a202dc0bb41a78da6025412b81a7162e184430a831b0a26185c197851d0b0214f417945138856185a0d3c6d3034e2ac404a82eb15f216d418586f7075e2e8c12c825d174a2fe422a86d907aa1b8c096821d0a26157c210841b17ea2eee1ee86c8974b0ebc37d86d5065e10ac1ea83270b0215fc29e855f05e2108413e82d7161a1be237bc6f717f21c325d1c2eb014a1bec36c822d044211543eb85170a1e087409686e28da7025404c86fd044211542dbcbbb065e1c5a0d3c095179a069c04a8ab105d61b4c2dac2bb05720f6414041a7812a026412b86190b6a16dc0d38ba5041a06945d1420d841a00225ffc00d01651eee3dd82b897fb0f741f186c90e292fee215851c8fb308d43ec4bf988562ab25fbc37d01692fd638682d70e252fce014806a979b068c3064ae3865e2f32556c32f0a3a160429e8ae2814b10ac1978aad0149107e16b841e896312c417a46c985be1b24165453385be0d0a163c41f0a660b1a3c1c11f07811bce0fa82010de50a661d7831b053114661d8878284c71464131453b895e131a14cc2f10a762aac559856905312fc61d882f48f031e041934add875e0e3213dc27b15b92fbe21f847097db0f8c3f14beb875e0bd2228c45b10b615f4228882e97a70dfc1dc420d841a02dc0d68bd297771c5c5dd842b0a712fa604f801b09d12f9e215845e97970f4442d406980d20a24184873506452d3614583a88c5b2f2c25b455d883218b42ae82f716992f9604a86fc97c70204164807a97c301040404ba5974a1e8a5efc35706be0ee21cec39d07710b461af827b06ca0b425eec01f00d52f161078bc497b70aac1e04bd98386074243fc3b110fd2f5e06680cf005a0e925eac31f0106023a5e9c0410192048a5e1c0a3014e05ba54ec3af15391e565e1820303f61e525e8c3b10c89163605b858c979f09cc136824f09410be601a82f8979b0c4431c4bcb959202fa58fcb1f0b492f2622a885a978f1c5c10187a888a30ebc2928450978b06ac1394bc38d9607e437647c186060c040f5803f0f81011e00f80468af7093c2bd436386a60d8c21745878866161c22b4bc188aa))) (q (q (ReplayFast.packedGroup 6 0x196a351c30108e10bde42483ea851b2b441464085810a0bda34ecbaf03a11a5e04b86d888972ea43114419801e1062045c0070116112a346c24f04dd19fe4508887032221c2339c9bb01de26ca334c2e9057516fe4da8957031227422d4c5a9012e16fa32bc1db0ff90bf601a82fc8c931f0c3e287d28c8b025439d438787960e1a31cc28900dd0c1614a800f060918be00d839501d2031230bc10b1621185628a84c1007511de23b803a8bf3002c20c45eb8932009a226c42b086611322f4c2df057117964e8826914011786326847f0c9510661b884188bbf2b242798ab5069a154a2dcc11f077916de4fc89c3031225722dac00f10cd16ce5478a0103162722240c6b309021aaa17fc49705fd168e5608130845328dc2d1419b833608a43a4822b0e7d08a611482310e8116c655b805c8b47145c2cec3b30d31066e116819a8b3701440b08377173106961a881a486c70d8c1c3437b86f62ffa1cdc7df0e8608f43ed429d87360a741e0457d8afa1dd453c83f114f515f653e8a83080e2a2209ec57d167604f44e8457d9306265c0a189728acb052c0a288d68a2314442238443150914465488445150d116624587f688af21d4444814710c5113e08a83bc87cb00345c28ae110ed0ed608e8073008d0a7e1bb816116d1067e14f86a9033e11fc353419f8d4a0f941da85890a4a0a7c3548433033e113c18f8616833f067c32282030c2d0f960cf8bd0876b0a7c35486a5086619fc22b8668833f067c05b857d0d1a06ac5a2430383f62c5214fc6690afa1a342d186a3093e067c1f28b470c8a18bc33f8241068a2cbc1a3830106061a9434b8565009e0a7c1da88b287cb15f4346824f0b461a8c24f83e5068a19cc353857d0d1a168c351849f033e0c041908471178a19143fe8565009e02f4440888308b221f21f2c57d0d1a168c351862f0cfe090424f861701061a9c0cf859d0b360f5c1ec8b1908e22c8c1ee857d0d1a127c59786970c5e144434e82df07ca1a945e9848b153914461418b40833f1a9c0cf848b0d49067e35286a70cae19fc317819f0d5210cc2888668833f168c3518b170d2e15f434683af093e0d1c16982df0d3a067c33445118486161c28884568b570e641f483530775168e30b80970c5d161e22a8223158d15fe01780d08afb185c04a862e82932a344cd8149140113de27b85528adf11bc1f6456d873e2b322b2c6170c8a00d434b455d878e2e1a14fc29f07810d6e1ad83bc8a7f168c5d643bf854e0efa29ec53d0a7e1fd424787e48a7f125424687e68a7b1fec3fb849b0fd102ce5c680b2834f123c0d3453982d62e82242c6af090a123435a453596a625ec0b1814d1191015602a8ae900ce134c27c451b86e602ca1dfc383077d0d0619083408087020402180088a2f192428b821d0f55145e36780970e61144e2dc861289fb22c414a8a7689bb12c43d184990f5513662598176896b122c40744b1892e12443d7448786e20a54000847796ce09fa231c0190893002c01c430586e2027c13f852109d50b2e224830485130b2c167828900d5117e0778b6888bb00740c080c288a326044c680e312d11126224845102a2054c4934451889224340ae89928893057c0b0815512110c1622483051196058c4c9430582b20c12224c98711b2055c4cb428d874a0a3221dc23708d5108621f8478819b076c0664419852a09fa066c101019907a624f826e811302240f4438d865a1244015431b862e2ef210dc21b05710c1e08581b8860b056c46742ff8922210217dc4910d610bde0fb81d885eb1244243885885e70cb4195885085e3090440042c782962762159c3af083100ae22a83d500550a965288a5f029a27c2151c0630d410a6e1828030850f0f640bb838f05790a16215844884f70b741424233887e093c23b42278782296a0fac1a10ac9067e0cf81f4843b2ac417587ba833708cc3ec40a581c22e2a013c027033602943854027814a066c10e802705d62c5c2da86f50bb211541ea885a843b02940cd8704814b066c04b80a5107e2c5c1758835075e16d42ec87e9033e1ef441c820d85ae07d6141806307c60b1a091c2d70506018c09140a5841a009c1758b17063e066c0528203011a07d422a856d10b507d61758b1710261e741d785b503ea17643ef819f0f7a118c40a40a588560cbc05283af102611542b68450841b009c0cd821d041a205a10ecb17105e0ebc175831f040602343d085b503ea17643f1819f0f7a118c41b420d88aa066c0138b17105e0ebc175831f010616d42ec822307aa1ef441b82d7041a11841928bed0ab9086e1c483da841b16042bf84d90abe023c2108033033a02020ffc5390c7107d61e883d50bb202dc0d6817683db09043f541a586b60f6a095c54d0a7a0cc43be82f0824709041f1843a80d30a0c375402b84461182013c069004e066c0d2802b0dfa11542db87170db6216c0fa83d10b1a1b32015c19b004e01a40d28123025611540de85b303de16c43ca8009036201041368273169601ec12a846d064600ac572412b8b561bec2d686e90b0a07e416986c5001206c45f041238336009c03481a503de048c22a81f5026a04ac0dec58510b60b4c2b6412b88aa1b8c36c8241044604b44f9821d049e2c742c3871a824716ac37d85ad0b0a0b4c00482b905761b5c1e8838910b60a0422980430e06) (ReplayFast.packedGroup 6 0x163e50080530b1d02d64cd837d002602d2204c409150d18161cc811b1641180e1b88b728c03014c5b68a008bfb22c44cd85cd01b60dfc30b89c88bf72a3c03689628bef075c59945f585922aba0ddc13b037517c60a3892c8bdf10b44e4441f883e186a1aac35515a917b648985899316051c4f04507933224a40a389fc83b3162428381d884cf099c1348a1c8bcf068c3124583846e08bc3a0436b83460dac11b858287cb036c1f241f184ae07c22f1c26b0951178619785e08b8700342e140cd805203321d6c373075914de03b853682570cac0954049841e0122142c48b050917862478bfa883f18740d3860687c70f8c20f45dd913a04f22bfc5350c910e960f58309074a15fa173c175057a0aec1738abe8baf0dfc30b42d787b22dea034c2d700d117560a98a308ba7255c58789d087bf270c20289c486cf01e415f42c587c60b120fac3b103e90d863f983df07c21fb2146c36106ce0faa0f1c3af161101a6031806883c307840f1828c87b70f6c42583e30ffd0f6e1f087ee86b30d9c1ac83da8b9f25bc4bb45cd9162266c07a8a868b9724b4546814f140111865ca8b9100f506164fe818512a9054e0a98a0102ae241a0a9c141027e24b20a8c153124605440ab88dc82a724b44cd81531461117e487845f125605044ff445f82ae04fc482414388be050c2e5814108c1172e0a189fb02ae24020a1c15902b6050c47b45c983022692285c3510f611136125826c886f092c29343038d462f5a044c1e507460222125c24b0606113421b81e9849e07a221bc1ab0a2e06bc326819f03ce192a181c1af035618ec31e83030c8e1884043849f0c7e2c5c1a3864105be048c3214303835606bc31d85e10c9a142c21b85890a4a113458b86410a2e0c0c304444d835e06ac3234089819e034421f8088849707bc0d781ab041617242e5824b0a2e1934304819f063e1134325424b8e56092c3c445cb835606bc323826b04ca0d1418084728b9306ac0d785170916192a1cdc20f009d0bc62518346848f0234370423b85be0d1a0cdc19b07360bc411d82470e9d0bc6178874a83e307cc36181f08b8f27bc4f8844113d107c60fe81f10de1144e28985c70136025431845c78d1e025c315406d803e0b2403a806c83e707cc36386c30d9d07ce0f9879303f61e920f9c1f30d861e621d3c037074e2e2a2e2c5290971170e1b980f510ed17061e4818b0261113e0058be886330e14227430d870a04541dd42a9820a2dda0b8c31905520c34189871c827b05c409e86488b7b08ec3a2421994de28ec10c8a008b7705bc2dac96f0c9116be0c48191138d092e3c8824b0e5108460e982108af3038c2bc45ad8202195a2d3c0e30a7615e22cdc50d09dd1656164856e8b27076c5ca459182062e4a2c7c17d170512ae0be83c9095604c22bcc39508b902960c180a48a37138c28d454987960faa2a3c08d07a514be00d8b7e8a53131402c451d8586121e5c0847d89e2134c0334461827e249a22fc45f08c223cc0a6890888c3058c0a789d088bf24344ea814b1455001e003806a88b709445f7825288a3234c128443b8792062c5c58ac5026110b608482ae85470a8c3364429805609e45864055832201521cdc19b0735109e008859a87cf003c24343d380161cca1d6c15308bd0dae244843a869f05ac578433781e20dea18dc3cb16150c5601985b485e711f43d942d185a200aa095c30d025501260d58048805b034c0168ad0855f008c5c4427586ee21da075c18b032a278a057c0eb015e114406f80e7130903ae13a867301d603cc4db427592d2259c07c896c815f035c06e865c805700ac1578275015e178a157c2af04e90a0e29785890505011602285f084eb00ac2e140af812a16b2015c02b015e0abc2e7402b80560abc0574045885617da015c0af005616bc1b2836906be0d5c2e585d3085e122c21580450b8e2f7c1d78aa5093e0f9c2ea83df154500ae2d785cd062e125c16c802b0b7a169c13a85c9066109d624b85490a4a169413a85d2805716bc2e682d9092e0c5c05785d308aa0cb419885470af200ac2e081ab016e2ec422d82758856172a057c0af04ea0bca022c0450b250bce58b85d10b3d09d62ca82750136164213ac5d1015f0cdc5ef85950b5e09d41b2836906d60d7c1ab84a90a520c6c300858f0bea0bcc30285fd05b20c5422a82210a8e15e428e8461005610b421483d30bba17141d983ad07e2175c1a780b709c202bc5a889a086370da41b58357066e0d941af84a90a5210bc5ef831b16ba180c21385fa863716542dd85af0b2a0cdc25482d906360da41b5835706ca0d7c2948bdf04420cb419885470af214742158b550be117161108a86866f16542e28279066d17162c880950b2516ee04d85ba8b2b16542f685c50bce009c2f645e7891617ba2e8c279176d172619685c88a6b194429a45c9800e17422d7c5c90b5e1b1404a85e68d8b0abc2e446a79236111c4a04001852e00022a7c16717690c3e1e583db06a20e2458683ea850b0c3c1d7828486531dec2a7428385060b5c1ef832908cd197606c8a1e8ca71cf436f80970faa087432e45eb962e194c58b86a70bb21f2c2f587368d5f069c35b46a7962e1f2c3298a33093e1f1c3e681e70f9d1926324847b0d4e1aa6519865a8d4f1a9c324847b14651a9e245865c8d4b1ed40fb85270362)) (q (ReplayFast.packedGroup 6 0x272400d80b5140224b40a3815102aa131c54384bb06fe0e64224828f0a5e16e452840b580b22db4036405d933600cc052805900da0e8c2a4805d16de03440858a8705b628042f8815480bb01b402c80a5074615245b582dd125a258c2eb81da80b32a3402e8a87053e02940368319116210b44e480b500b20354546892d00f214dc1548963140201440c4814f04ea2e5a18cc05901aa02d403680a5151a0174543892d001603a407e89c914a22ddc56185ad12c62804537814f15762b042ae4059816a01b40528a8d00ba2a1c4968059116210b44e48395053e10b44e4811300f214dc4b182a914020f1c0a784f68553059c0da4059951a01745438059053f101c53f405980ba2a1c14f89c9072a01b4052892d001602d4154896300a2016426384af156a18c450042a980da14dc052429f80da029402e8a87125a02d407f8b7712c606a41d78516816b017454380a500da266c14f85cd01ba17ba02ec05d00da02941cc830c80bb0c6406a806d016a27244968a8d1336058406d88b100ba28040ba83c702a2130c279855312c601cc0da405d816a272418c899b01b622c403680a5125a0044546816101aa0e64557834b12c62aa402883bd00ba0e0c26382a914ed0d2e0398bdc863301b405280b5139224b41cc8a8d053e266c18c863114020d2c45883ad054e0afa1a5c01b00160d2c2638aba86970a3c25d8448853f24b45468161002215ac14f42a9802a0d2a0b4c11f086e06e205ac0a5073201b408580d107760d4c1c283eb16de0fbc1708175036902960368a8f014a05a431f88b105522a1c1bb89c901d224b4300800b16da16cc05a8b8a86ef0aa4543806d014a05a431f816d01fe2ae44968a7709fa180430142a980da02940b4838b02da0dda0b4c99b02d20fd45ab41db950e22c42e681a9052e13f415b8a7e82d3266c1548a8706e60fd45008169139203744968151167a2da20b4c0a502aa22c454783c902d201b4084852701e62944496860102a2130c2798ae90262258c0c781db172905562e1815509cd0fd64cd81690e4e0292154c99b014a2a3c03682a914020f241fa85b3125a18042d1815087eb01b45478ae712c62ba427c8155899205521a5c4e517ed0aa6052899b02d20f345854169814a2a3c036813b02d224b450086010792054426384c309ca13cc0988ae90b66063c4b18a6f15ce2a1c1b985c316d222c406a80f300e62b7c52840a5814a04ec547834b151a0aa4036838506ef045405d434b814a2a344cd82af82c224b2052ca8f151a0294154c3f1150d0556496815180222b6a052ca8d151e01b40528385022a24b40a888b10a9e280402981551392170413ac4f90992016a0aaca8f081e0fd453f415180da24b4547800b02a204541c2816701750546500805300ba130c2798ae9172e258c57385b2814b01b45478a8d014a22c409083f514fe01e4155804e821f04843cd40a593360ddc496810f014a2722087c00d01b615ac5b840a5933601b4573842712c501b6518806d14fe0aa408782af02aa02945188ba1023604ec583892d051e0a9c3108a76821f05444cd8a31021e09d4543410f9336054451880a5055e043c4e480d707ee2804496801100be131c26184e509e621dc1a5857287ef0fbc157410f8732043c5c942af80da29fc5188403151d05ae5c080b58a760162036c15500da04ec2808a3080db055405a80a5125a0adc53b801314620fdc54783ad150e0dc40368a0100a601742d884c7051e12bc15789c90af2258c03a84de80db029405a83f7151e0eb45438155071624b415b8a77002628c40b5806d0176258c0818ad90b4e27221fbc155016a029449682b714ee004c51883bf140214e41fe8a86877f014c25540b582aa054449682b714ee004c2b580b482ab28c4546840902aa029408d83f707320eb41df82be87ef2a3c54683f71461012e00f804a881f0aac58843ad8556181213ac92d002215ac1d64155951a28c42078a8d1462266c4968155139217ec2044155802228c40aa80a501ae09d427384c90b1d17ee0528023073e043c068458f95b20fdc2fd45018e4e054a0d4c00b00a2171423140a59462195c052813b02a606a42a88a8e83530f341fe8b0b150d029632b8651116228c40528a7f03520aa620a8a868353194432b8a31116224b4005805f098e12bc26184f3035214045008617069a0aa44e4801b01c205e406142a987320f2c1548105160e148e55483ea8a03195c1a78650835324b45188a8f069e163a052c2b714ee24b4007805f098e130c26484af0a4612ec279850108322a1c32e89c9003603840528a8f0352280430b8179069a030a32ec39f020a2bd232bc651116228c4546892d0016056c02f84c70986132425d84f30a0219745008657081f103c53f465d82b60f1c30b84088caf056c1fb8a8f081206a6266800b073217d44b1801900a2195c4e480e1030200dc0d4809500c9195e1cc83851662041455483bc8ca322c4518899b001a03b4496815100be2e3c2634609801a1822184cb9f0071076e0ed8a6e83bf077c184464182ce04d2157c103055d1886009862100be0d2c1b884c3150e13cc29c8617140118fe1c5816d176918c60b385508c43004c45b805e8b63004c2d8827e8c2f014c2b98131139205ec1cf8105159a258a304c0570b8511f60288579003a11f2025c0750095) (ReplayFast.packedGroup 6 0x67c14f82ef068e2cbc16982df0d360bf4350444f89160be2213c48b0c390be617c8679041e07bc0cf842b15c618f4555856917e10be619c820f03de109c18f819f167e1ab43258b17076214643dd869b05a60be2213c1ef033e2cfc30e4339884e112419c8b34884f07bc2138449835e07345a18598884f125c5b28427086f103430e4427967e067a20bc4170e9a09043ee4417847a16f2208ca43042e2832207c48b10490b46168880c83b3187c30e860f08fe0762206c0970c69092604b862683b318340ec8606810b021412485090bb5076604381d916010b461fb84b4800f001c168440b957e0cd40e8440981521dea200c497092220aa1fbc491092e20421faca370b390fae1ae850b17b10ca65ec838b06510f7e48e844512910f262888a50878f1acc34187870ced0efe082837686d705041df423389120daa0fec1fd04650ef60058ad8877703a422743a192de1c9c165405b80b628c2187c47b00b50b8e04c82e2845f143425e41dd845e0772171c09b0d710a9e24882a685b7026c35f42cd8856067a153c32d071a0b642a0429d8482161a148c61d0916186a122c2390b0508ce2a281f7100d077e3d280270e59077612282430e8506361a98b4e830b1bfc0d386b882fb1abc36e413d8a8a07ca08cc32f17cd040630d80950c65034e34c80350c35005602d801480e7166c102405d89fe030a02dc1eb00b601cc02e8b77172a08cc17a405d80b601cc080802900ba06ac17a81a50af6034a080c05b00e604040f582730b2609c2080c10100ba12cc2dd410180b6040408c40e382fa038a039c073053d04360ee81de80e70434039805b05ea0b8c0f5410d80b6017403981eb07460f2c16d83e880e701cc02d810d023309cc0f5410d821a01ea06bc0510c11016e02d81ea814b12b425c405b853e017402d80a5035e0c3a052c05d00b6035c29580b10149035e02e805b023214ac0c280d707de173a08cc3cb07322f4c1f582c91551038e53c88a7052a29c2052c0a5082e104451440a5944e104c53c406d93f2051c4ca405b80ba12cc02d404d854e0ef4026829c80b704f402d806d145a0fe4514406d8802104c541405b827a01b4052811903d6016c1e082e901c5046609e818d052102960f5806d014a046409e8272814b01b40528290827b0174036838b02da0a7c0f581b1017501b603685ba81c7038c1ff84171459038e2008a7c80db01b414f8073836207aa036c5bb01c601cc09e81af0c920b340368077074104f603980e3027906464ca8925028e27e2077cb5b131d038e2dd8073032203bc13280e308ea1d920c8c05d15ea2bec17a418d936a27440c58a2c81af035c4da8b5f145101ce039816f0b6a01ce1dd81b90a7a01dc039819109ba0ffc0c643bb80da14f21d0c8d507fe141a1cfc955129a051c4634377870a2b4a04ec09d0ba50d2e08282ab16350c665ac8924826f0d4c09b430d970213c417fc4bf0a8d00961cc85f480430084012417982f216fa17dc01b089104f612581b4814b0e1427683c100da09ec037405d802a01740f5813d014a03fc18682f505b60bea09ec01503d6017418c81b1035e029414880bb070a04d409e807705fd029600a805d03d60c640d7813501490c6614f8014861b0e7c1864303911222ac0a7886285ff0bfc1ef42f586060bd442a847f10a50c0e24184970916215a17dc2fb15020fcc54142ff8b6e10144fd818912bd0bee1fc840515110b8e119830285b715ec3fe42cd8f1a12443c7429f853e125c24586ac853f0bec355429185221fd424887fa8523125c22c427f87420b320f5c29f03d620f4249885283d7126413f4191938227dc0c58a7c831b271c4cc80db115904f609e8a7b080a29e209ec40b08222a02077c0ef027a292c06c899482fb06345398297114905ee0be817a831b0a4414988a882fb05f44a8818712a905f60c9818d134905ee4ac89bd031227ca09ec0ef01ce03744c540e3827a038c4e3818713f904f64f98a6b031626f2077c9c312d603cc4dc40e3832a063c4d240a582ea15fa036c06d138e26940c8895080db01b42d7818b12c101b64fe819712a901760bd801500ba04f4515806d03d60292036c52b00d902962028a2880db28ac202840b1452289c1cc806d070a0ee40be8aaf05c6029206bc0ef01ae038c4ca40ef92d603bc4e1417b80ba05ec00a42758d22122c349417b80da05f40bd827507320e1455782dd07710aa609d8136853f127417f427f891620fa09ec13d079e177213ac40d082e29ea0f5c38509d905ee20680b588262a02052c0b5014905e60bd895502f225420bdc17b0b91017602e8a2b002a0fcc516405f8dae07aa02dc11904e5000e02d800300bd076e55f82bc830b0734139417d82e6050c324405d80ba00520aac48509021ac20a8cb2f009d02d605a86b109361ab205ac48f092a1aaa052c6930d221234347409d830a05f40bd896080db0b2c0bb864880bb103402cc4011511005603680a500b20f2c00a816d09b50056052806d00b2266c02e80d5013a22c421689c901ba2a1c583828f054e29dc05a801506fa09fc5008515099624b40a38150813b266c1e5803301b617342fe89c907322b9c291405d93360164052806d00ba22c405a8a01125a00440a38151098e139443b809d06e629dc5438121054e2c1a02ec99b014a01b402c800d00ba)))) (q (q (q (ReplayFast.packedGroup 6 0x228c532830514cd089e37f82230e45083642982231049082e4588893029621ba101c86f127623c4182894283ff29342228a8083eb2a4c502814d14cd06f61878a8c80bf0f3c0de40138026017a0f7c01305ad07b600987be83d3004c36b41e380262c620dec01306d900260098008828706f410e82f5028505d60ba8a01120e05744bf4143800e022409a81430416073411f825512de09ac0ba8a0c8287001c09a821d011201c40a1817d03622ae405d838b0579050e2508142837b08740de885713ae1c920dec21d037a1c8418f8bc1000e02244148223061e213c215832f03fd06f60038089037a1c0c22a8223063a1c6a0dec097091a1d743b98455037907862f9870f07661b3a0eec3b3076221120ecc551017906be0ee81ed0ecd06ae5df871e82fb09a4003817d011106864be815d120505f60be817582ea05142f841759336052c46e415f82be266c46e8163133d057e0af82af1519057e0af817482fb09a40ce80070112241c4bf815d0bc905d60ae894682e700dc117820482931004207882681a7274c47f815713f1011605380a3178625bc044402b82ba25e2009c0d317720f440158279161a05243dd80130b420da41ab842f06be0ee40ba84a90a7e0ab4552401385a60d5c1af83b902ea12a40be81a10a7e09e41b285a1062e05cc0228a971286004c19882d50a96157c159836b0272285a0d0c32b065a17fa0bec4290b3d05d6003859682e70ebc0224143828617520a9c15304be09845264153945609745104149805609e4234414382a60b1c488412b828605cc04440d3805609e42f440bd82ea14d404440b181621d043f082390fbd02c60588235103502c63ae82370e9d022e116822b0e8d0226058808b0112176404d80990d6d0226329808b0c92022405e80d30856161409582d30ae20aec3dd83d10086216c0d884550a4e169436a40d39672022a05ec5a9011502c6225808b811617ac0588653043a197c32d843308a6022414285670a4a2c0c141846717761952058c08b01621764329817d0c8a194c0d3821d0c4502c6045849f016228cc30540b18116127c2bd80b103de09cc35281fb0406149c0d8864e8163022c24f86a90116127c2bd80b11466193a058c6530112192459f408b8cb21f4c3dc80890ca6192422a832f0856216c1e882bb057a19a4169827d05321f22044c08b0112067a045c6970e71022610e87d0810f0524043899f029a25fa043c14502be2862042c163146901a61c2872e800f001c10e8007035e021c13682730942093c237846d00d20c8c0458bc300120a1c14082bd096605bc05b81c7039e11841e08439169a0b5a034cbc30087174402140358cde09043434007810e00d404281e90452001c31a8007010e00d404281e90d6219b435a8433049a11ac58b858b0d3614c403486a100930b7c3dd4007810e00d404281e9045200d4042808703d2012430380070112092a024c0850092001c0d5824b162e1eec16f819f034210ac58f8ae28093021401a808703d2001c1258b170f760b4c0fa861e800f0214043827304da00d40f48007162e2f0c00486d7050e0a043dd82bd067e0b7c259839d00de07840b78049038e013c14d83a481130bcc31b4085966a021417a8085010e00d423d868c810b021c0428089094209cc17e81ab0c3a080c20682f88113021401a8087087e093c13680bd08f206ac1d8808907de071c0ba80b10c3a080c52a8a4b173a27a2042c087010a128413982fd03560ec4069820314b62cac1668a6281a702140ec861e810b00d4043843f049e09b405e8479033a06ac1d883dd01120fbc0e3817507a2106c2ad8aab15c6067a01ac035010a0a7c33b4085806a19dc01a8679049200d404280d30cf607660f3819e81a7021c24f8b2f05fa2f1410183b1044d02163078035810e092404280d308f62cbc17e861d0d3600d433640d3810a1ac4069808504922c5c0ec869b0d0a078c35a40d38c3a0216124808701a607641148291162e083412a823f0356092c1e081f705de0212148c30b0d6507661248087093e08341a3834505be0c0423883ef05ce05b41f5854881a709240698087041a076412540d3893e186c148819f01a60bf205ec087089900d606a81f7006a02f4027887b0aae1ff45ca867e85fb021c125827284932cd417e86ad0916092217ec49704932cd4124867504921ab4185861904932cd421b82fd04920c2e0cf81fb167d0bf63038b37033e0bf4069824a85fb2cfc0fc8647016e2d0c2c642d187ee0b420ecc1d90c1d0be63fb885709420ec41f08a5b0b5629820fac6110c1a07d430d42f38c6618942198203063e0bca0fac24303e90bce1d883e105e508a619982290d6507660ec81f90c350bce38c82f285df0ec452a420d84da09cc24f8254834319ac34c869f07ea0684106422988fe1ac2069c1f9167d021635980850cd5021e1058086811f187420686ac810f1124043404385d2010a043c0870cee021c19c86bd0d5608a423d820f068e0d141858b2f03de186c28b80d305a60b7c04784d715661a641fa877f0d3d08a610780870a2e021c0f7820f06721aac30d86bd162e0e6c069819f07820c4c04784d5160608a41e3849f1175021e22482f9010e0a7e2458678810f0be4043848b0c69021e17c820f084e113c0e68087049613642e74087863e021c21a83b108f6) (ReplayFast.packedGroup 6 0xf440da819d026a00ac0648127024a00245ee83430a6615d41698549086200d433283af0cd500d60bd803502e604cc1f0856108d505ce111812d07b62822099c82d075e208201ac133006a1de4111875c8267090c12687590eaa079c3ad40c9800e0a6c0da80c9001103ae01d8007050e000413581c304960742060c0eb0076001c0008269026a04cc0d284a10d020bf407784170842152416e80c08267001c047868105fa115459a831d033d03ae23d80eb0266001c0478681166a0e3418b85810a9a2d82099c2690076001c1958001010a00ac17e8681166a03bc1d7866504821daa075c2d300760ae41c4828081830f2c10d40bf8596244a039c2a30c6900ee000800585e6001a000c26b000e0cac1968113000200ec00282c711310016003832b065a044c1358269000200ec002888f1112058c42f4005800a001c08980ff00e60e5406a80c1000e05340a5886a80e7220443e814d10f100ee135826906560cb400080ff01aa001c039803b029a052c07588ed000e24d412b80be81d7052c16a403b80e609ac00080070076027e526814f122500ee0008007065601cc1358269065a001407f80d5007627140a788e28077023401d800680e709ac134832b065a000400280ff01aa095c04f89e1134a27cc0468072813f001c000832b04d6027c4f5816311e9027e0038001065609ac134832d000a0354046809f007700ec49a40c5852a10640078614813f001c000832b065a03fc4d6816311bd001607f8113022a035400381f5000a027c0c889f8813f095c04f8a4b017e270a04fc00704ae053452c80bf1395001645c88a9029a2232000c32d0226045419580070002001418588a8800b0014000832d022a0354195826904d6001c00d809f001603140a58a4b14ce02340eb81870c5a00da062c00b0036095c50289e9011a075c0b9409f80020cb408a832b013e23fa05fc187017d027e000832d022a09a4499832d000a000408a826b030e027a05fc01b011a075c102859b017d027e48b8925042a091a002c001065a03fc08a832b000e270c4d5814b11d5000619680ff02260cac0038001000a21f443c814b10b900160028001065a044c06a832b04d2027c44581d71112095c0e781c71122221422282130a0606fa04fc395000a0004196811301aa09a4003809f0296030645181d7030e0304277850d04ae081c22281cf115d027e0028001065a044c06a8269072a095c43281d7030e0304277850d040e11140e7886c800b00041968113065609ac00383311131000619680d5065609a413580070002001404f80c501d6279414a841916ce0bea075c007056e279c14b83bb01d607644f640c5829629140c383050776291c14b82b71491027e0028001065a06c4134826b018a027c48940c580020cac13588f4813f245410a81870cc10016000832d01fe0cac13580071372268c0a588e080030cb407f81b101aa0cac046800500160f9c04f80c5137e269415b80531382171400040c5811a0f9c00382570296269c15b89a900020a5c25e81a90a1a253c10484450c72097c4d7409f865a0354046800500160454195826904d6001c12b8395003600dc25b84bd159214340fe80c5013e075410484450266052c0c5825504be29aa099ca0b0392276a002c00703b2001201dc01b04ae00ea002c08d065a03fc06a832b04d2001447c890311be065404f830509de13c447d850d097e0adc0008338800b023419680ff01aa09a412b8133000a238c039891e800b0cb407f80d504d20012099c25711de24dc039c01b007707f40eb8072800b001c15683c5011a0ccc4728215031e001447382b707f623a2002c2950832003c28f851509e61304099800500750cce04682570316027c18284ef09e2143425f800106720adc199892e8673095c498833383ae081212aca6d04aa2912198c88702962182196c007046e0c4c15e432b826a001a194c3cd15e50c960d28b048637064454040e7949a039c4e240fd950222ac07e8a4c86270e2c05d430b911a052c43442fd8ff2023a0c8c19111fe058c5084191829a052c49e402b8322159401542f992e223d40ae89e085e704d405e42ef918623040a288c685cf0b9c4a089170886250a173c3df08821a9a16bc13f12150b560a68918859723d40a288cc858b0f242888a4b0882293a042c1a517a500ae01588fe80b7016c0428910855315642b1852d0a9a0b141928b1284ab111453341fd81ce17da053c18108f9017e053805e83e70aa4003416f92de05ba038c21d00e107c6204825482ef0b2c0bb40638d3e18cc031866a827b04f40f881f303fa1c22166c425085d0b1e44f814d110d017e1cc805e856713141de404d8706013202bc05710ed026e35d809b0ee10abe1718756855b0e2c57941d987160a7a09dc13b03b10a7e09d8ad6853704ec1ac429982760e82044cb4501110a4609d8328800f001c04441a58276069209bc13b026d0a1e09d835484f30b9c04441ef83de0222130c13b1615097e09d8386843704ec10d425d82760c6a12ac13b0d39092e09d8362849304ec393423f82762e8211cc13b0aa108de09d8ab8846b0f5c044416d82da02220b3c167011102de05b8088817704ec05d41b3827606ca0dac13b036904d609d8134836f04ec0db417782ee0222117c3d9011105be0b78088835b06b4044422d937a)) (q (ReplayFast.packedGroup 6 0x6425c803907a60a3c0468783149902d602f838306ce016202fc03300b22bac4e2805f01aa06b4090811f1156293405a813b151102d6012895f061a249a02fc02512be016457589c5003a00cc05e8997124e014405a88ab00f229ec07380d9149a017c5448397032e0b0c03383ff09a22a3425780010422031a02fcb2900bd039e02c80b5115601e453d8aeb138a00cc05e802512be249c02880e115120e645678735155d02d6012895f00b22bac4e2801d0066265c493805101b613b45448197170213c425f84d307a60194048808d012a29a452682650f150296271837a812700740cb8486806700cc1c283bf01262712019c927016a22ac005802512be00640198059150203ec04989c501fe02ec0828a75014a039c01c40a580a20292082c00b00a20a54052846281f700944af80b5115600cc493838f14ea0a5423184b90a4217e2049c0b5115600cc4938059004a257c07d8167012627ea07dc927016a22ac005803300b202ec0e78111022a2a2c0e38a4d03fe2a0451c80ef03aa29d40ad80e7851e2afa05ac0b501ce00cc02c807914f6044c16c821d0f1902d6012895f124e0144019805900f229ec05a89c501c22a240c4863113f5039e012895f016a271400e8033124e014402c806709a2133c25784f501860d341ca8a81070a08fc2a7813113f5038600e81970a3902d602c807902260ddc026c42d0af900ce02c80331156035405a804d06cd02d602c8033115601e453d8a8107f62a2421681cd01cd00ce0198a8101aa0ddc059c9c501ca03aa019c0330756073407e405980b205da053c0b3138901d60468b9f006d01a628d84b880bb0a3c1844059945601745448403005a29ec0348bdb00b101a608d805880bb05dc02e89c502560e8c598859117c501760bb802500f6017401283ad00fd01765408a2b004a257c2bc84f109a6060400e892700a2029c03282c1012229a41f6846f08262a3202cc07b004b0494515806900ea22ac0958059016a17d4012859504720b245988391150229a44e280fb04b6006c0bf805c816b01a403a88ab124e002c092817714562a2401683bf138a0414070801b03060e9a02cc069024a04ac5158a8d00b22a3401280b4826710ac197878080d301a40938129804212a2034ca7b024a07845408a2b08062a24558806902ed049e1a381bc824b01dc15d4105811a03ae0e68a4c81a7038407d89c50ada2a0204ec17d03a2111c0a685c68133026450c8163120d02660a5814d128d024e2ef84c30779023e45f8a9b1542251c4e781a901dd015e028801100ad02160d680070f1608743c680990e5101ce0a286b480df04cc0ba405b824e016a031c40507e6053a021c0bb000d00861958001004204aa016ca2b15020ff45444021800e09240008299039e117c0e680210172087458b81d9010a1b2406980eb00de00b40398063085611141b08a22805b04fc4a9814b12ad00860008007053209240e7845f062601140b8802101a6041412e8085008609ec0478b3505fa01bc0bc842b013a1fc2010c3ab0002001c14c8249039a09b40e7845f008a002418981d9034a024c250846d00420c8c0218b3505fa11140758266804300b4010812881d703ac0a083fd02ae27f2069c0d30249079e58b8abe82f301bc04782fd0d020a9c0bc866683c3101c20a8a2a83bb023408c41db85b61dda0ebc3ef08f106865cd83bc81df0dc4077414f927e053c509415b803613a43174159855e1d3a04dc09b0ec102e624f80b8824f049c0ad81571519049e4a38159125903be14a8395024e0eda064c0c901dd0646501888b052a28120c3c37d00360c220b9c5130d22067c58b86890d2a10cc0b98525050a1a4a0b9c695050605cc345415d94be058c48e40bf817e17b204fc15d013e053c0b189e0813f23d40a6809e82bb27ac48c814b1499049e14a8555097e0bea05cc0b9039a049c0bb81270172001c1328475041e02f40c38301087a0d2455782e50369049e00380b9068a0c040c8838b08e6001c1328298817305740d0835101720d4c17b8470817306841a981f3024e02f413981a1000e02e40da417d858a07440a685c7142a110c50b4127800e09240d0837f0716001c1a38273006a0b7c093817c827f2314463813f118507460d482a514ba110452c41a983522a9c2228aa08353111c2218a9e83432cbc0d080070322076a0d0c187000e02f40c8c29f08e1061e003823908e105ee04a811882e70b7c17841198232001c20f861282330464303415d86020d1208cc60d0c3a184422a8223053a143c2bb861b084e04640cf414588ca08a2093c02b00de049c1cf80630632111c2c4412780de02fc223806305de052c0a240bf817e052c17c40c9824e25d40ae80c881a7034c0a58141145105160ae894a826700ac1fc8070824f03bc0a580c8824b23fc16b892481d703ac09f892507fa24a2075c90307fa23fa064c0ef11f2051446840718a0e06840a5814511b500ee3d682230f3d00d6136826f0003000401a826b04d201c2000c32b006a08740d88001000e00ec060c0bd034a0ba457a802b0786078404b87a703ba1eaa01dc03b04d200d40d8800104d6001c05e81a50a92001c05e8287057211e4210838903860b34148403b806a000400380bd05362d2400440358076030458b849f000209a4135847b01d6001c04281a50536) (ReplayFast.packedGroup 6 0xce019800700aa0cec06088d480670c3c003803304460522019c007061e00ec0008827006615ec4078777047a03240038265035607dc05f403390a6050c24240058066073400240338066011c0268057036200d402f830f000e0bd4258824f00b60b4202fc0070656027a02dc1f703f2089a02bc04700ab0c3c027c2fd000d01365d58047800e011c0038001026a00b2023c02100b500ce019800710a608341ea8002806700140038135008e00cc025c0210a5500ce023820f000e000408a801500960a9401981c9009a10145038148809b29640a689e88097011c0038001022a083c02581cf02f9012e02380070002005408a820f088e11140e781d1029a286a023c007046e0af2019c09d054900b604c85ca801b0a540064025800e035408a80ff022200940ae8033008e058c01640479276251c4a1886f11e20dd414a800f003611da019c007005a058c046886e805b073c0474025800e0e2c194820b120e283c4f889b1001a106400d80ef0a3e031456481fb0c5d005e0a5812d0405004649d814b141d003650b814b1285000e00b8033001a00440018a89004a1a4c01680b900e62a32019c00d0022000c5448025005a2a3411480b909161a42016c46f0042128a00bc0250202009408c8201002e025431b8625086608ca00bc00d00062a2423784991519003600b80250022003405c8a690cc618ac120867c802f004400680b9002d00365348025001a05cc003802104e200d410781b4801b095c0064017801a29a2008c1bd00420212006c02504b609645158a4d036e06e406a811f023a041c0888a81115627144cb839500360034360837309c20f9456482310185000e0018a7b0066005c012801100be06ea008c00314f6004408a8774802f004401688ab002e00940258113008d012e001803314f500b60018a7b005a2714019801102ce015c4fd402d802e00b45158ae700061dd453d402d8006100c53d4017924e000c53d801700220f74012895f00a20b0c04989c5005a22ac00c805513f6059c019c403145500b608180328007000c4558025009e0132001c04b00220f740018069000d000e0258a2b002e00440358927005a27141cb80a5014e257c22e84eb098a000a053c117004a011a016c01100960f74012834b005902960258a2b030600940a9866280d7004402583dd00d308fc016404b802219044fd804b004a06e402fc017004a00040de8a8d028a02e43264057802e10ec02989268097004402588ab004a0444026c1dd1499012e0088113124e009402b81bb002e073c545806912be012c1da82ab03fe145a00bc011004a035400b895f009a017c02b81bb124e059c4fd806995d213e4264800280bf0134008805f00d2059c4fd40698022005c4af805f11560684493405f81aa073405d838501f9013651580d5009a22ac0278a4d01f2037c540879b1389013e0e68010809b28ac00880f701d5005e06a8017115601340698a2a809b004400b88ab009a2b9c059404d802e22ac0088025150203f407489c5158603340e289fb14d227740c78660802f009406a80468023265c008801701aa0134455817700ae017a026c0f501da036c027401782ee004405e804d026a005a026c3970726013200bc9270022265c012801715022b9c0b489c500d213ac27180ac80d3293405e806911562e140e981d5056a28e200bc007002201a445589970b861384564802500d62fcc00b89c516fa2ccc0ca81d304a229a2042c4a9037901a6008801f004a01aa02fc0250371013e515804d95022b9c4e2402f83162e2c27884bf003600da008c95f132e00944938177005e004402688ab009e00040de8a8d00b302e4114404f804a06dc0dc830701aa27145c082b309d501360bb8011004a048402c401182ee265c0128a810022035407a8059115500460268a751502265c1b989270022013c4558019052a0c22027c177004a013c08480598372015e012800102a206f2027c99715020dcc4938011014d01365408177004a013402b88ab054204740274057932e03d4493801100a2015c0b589c480af265c07a8177004a041c31d819915be29a2026c99715020dcc493801102ee2934079804d1156006402c8039051e015c19a8a8a80b3265c52680f3124e0044034405795022934079833705fe139a026c997004a0a8459280a6805f0f74017857c80670b3c321402f805e22ac4af892714f60b0c0088051021e271400e819700ce14a4267402f92be29ec493805107f62a0415f8a7b070600bc06a80db15a62712017c95f01c22bac4e24025809a22ac012895f005e2a044938033132e0144304803305e5013602b8033017a00944af892700a2016403c8a7b009a04240d689c501c208e4544404d80b201e453d8057006602f4012895f124e014402689c501c22a240428aaf15ee017c42481bc810b0164012895f124e014402b807914f601344e280e1151209fc1f6812700bf016402b802512be000423781b314d2064c042404d80b201e4017804c80af00bc5408033132e016407a80dd1156271403c804c805f00cc4cb805900be0d4405a88ab014a271408580cf01a200bc02b80f1149a04341e083210bc606f202bc05f004a00cc05e813706de249c4cb805712bd029605a88ab00be0e045458033132e036c0528059004a257c4938033132e004405a88ab01b6))) (q (q (ReplayFast.packedGroup 6 0x47c08580bf12d602340c483d3096e2b242668ab51702019c1c8899905821522009c00b003e000c00e8001002a264401582950025007e1248032803b00cc124800f0066002c0018025003a03d406d806d15da00f200ec025001e000c00d800b073e051c00a83150032007401389e10a5212e401c828f0f06007a013c08d0b8a0f4a011c0770001006e019802516da003c001801500160c54010807301aa01dc024810b04ba047c03880bf011a006c0a3803d13ea00a40c3401b92e600bc4b5400f802a009400788c700362b9c011401b804a003c46380150036008e024807700e5006e001800b119e238c06d801b006600945b688f7002a24841be831504ba24a41cb818b174e030a007c00300320054490800b119e0df418a8025001e008c06a805d01aa00641be8027052a249408f80751225008e00a89210066000c008828f052a0c94492401385d2009a007cacb0001002e0198015004a003c00580230091003e039802480170b4c012819d015600cc1e8800b02ca13ec2ad8003005a238c00d80151242003c03b88c70026249414a80e9004e00e417684b7061e2b245c0841c8027008c012400b80660094001800b0026008e08a83128027005401280490022000403b80128023008c013400b804a000c00a8011008a00640058033071600b40308027003e017c0c4806300a6292c04680e5006e12dc5648b81053e2a0a031c019052a03a45bc84f1097e00dc04681cd148d0186000801500220ba4024405382220c4a008c00100c200cc03e8025022a0ba400882ac808b0d3c019c015057900b601280ff00410076028805312a9000e01280030606115c00e887d01fe0c4a00ec00100062224050830308ae0e2c00a88a504ee009400e8895005a22bc1bc8423062607340f880d5113201244548077072a21cc55a84eb0a0a150c09781be805b000c0e78456803b000c0e3845680070924000802510c6000c0b0887500c603540168015008a01244548ac310fa01dc439805107e222b400e8193114615bc23782e50065007600e801516f213c4269806500ce0244160856f0459018e0108024808b00940b0804510e900b601288630006058443a802d008b04541c280ba805b22c40018405115100560008015005a2afc179402d956200b200ac389002a2afc15b8329004e235422b829704360634015403d934a051c4714015856e005458b8128802b0d0400a402993ea0a4c4fb4025800201ec175802c80470ba4000401f93f20a544fa401392ba0a544ad400780520114003801f0011001e035800700d201ac094806300de00a40228009004601fc5ed803d038e004c0f280248027008c00940258086024c0128a5680df01ac00b4029805201bc035804503da001a014c02900c7073403480888077018c0024029808a01bc01d80810051004e0228089038e004a040c04509662dd400981c702ed00a60b781c7010e00a2009c043010e004a014c0090052004c021407b8102000201dc03b008a002201dc03b038e05dc259816e80770004037802903ca024c5a5840b007501be03d8000807b02bc01e809880d70874000406985320c4c05d81370255018e19381da80bf21f44df82951385012615880e3004d00ee01380250782226c529829514a90006000805f02f6020a000c06900de001c08c831f0002017c01d806b162e009c56e856915561e140cf403b814a10fc02f8455000e0004052803b009201bc0cf81d7179609e2024c00700d2017c0318223015a090402440ad80be0f5400180a5007601bc0cf824b085629b202fc11900be025431a408380de067c08c80630402122c3148625045618a42f3822104c6178202dc321004d00ee58b811900c6020c024802700d2048c02d82df007608ea037c633023202540374001800209d2053c00102b1026e000809a814b00040b9409f800206ba04ec0010161026600081de812700040cd408f8002116a043c00108a102160008b6280e700040db406f80021a42035c0010ce101a6000867c80c70004315405f80021a4a02dc0010d150166000883a80af000437a405580022062027c001094d01360008252809700043b140498002198a023c0010e9d010e0008250807f2c5c013403b88de0a2201ac49b075e068c15483e2806700042528014804f009c01a8033034e00d401380330ea21da401f85e080671db4019870e806b009c38880950edd00ce04a8027800200cc419875f0d12005c013403380020874344402d800212a400a4025800204f2010c0010365005e00081ea801b00040e08250800f00042894005867a0006000821d004200140068017000e00cc0aa815e802f0034002832b000e0164043401186a60d6a006c0070076092400381a501722cbc002800d07962f4c037400d834a09841f4806e800b0014003802106560c4c01680330451001600080330452012c003802101aa045408980ff022200cc0f38135165e01241f680250496082c01a80050022052c00b82e7001a207a01aca510b660b1404686e4804b027c01680630636111c012403381720002012c40507f222f454c894501de2732002c007004a06d2000c033000a0e2c01a8001000e06c405d4001806a000401dc04f002900d6025800500660e2c0214033806605bc0028249000d00ce0028007049200040198175000d00ce01981b100a9) (ReplayFast.packedGroup 4 0xcc533401b80360074005801f803200d40b682bc803b006400d8011003e00a400e401f8112006e00d8299047e000c00c800100260016111821f0009006e00d8021022a0bca00dc01900220dfc00d4019803e00fc15d801307a2006200fc2bb05720e2400f4019802e012c01d8bc9003100960948025002500de0f18478806b00d4008400f809a003c01b4035806a0adc05e813906a6007a01bc99d1272259454a80d7116900d605b838f000e05b400f80110575009604780248067228c14a8a64804b08640128012805f028c14d80bc804b104410a821313bd006e00e8989034a00a2009c037003600dc24980128037006c04a875a802700d43ac8033006e004c00082b9005e1d5413e8225004900d601b8095003500ce01b83d507a2069c15d802f005a00440198753006a1d0201bc03700d600ca01bc0370037006c3804037812e011a019c01300a900be000834305760ae402d822f003d00061758000805b0b84000402b80f20002014c1ad0001009e0208000804b0c44099401f851e0a0200ec28f0781006e0c280568033026c0428717012a016200aca3d112e0a5451f400f801e027c04e4013814e0b8c5f2400f848a022c04e400b816e001a001c01b000201f4005801f001e0094001801b003a25344b98051003200cc01080d50026)) (q (ReplayFast.packedGroup 2 0x44006804f001d004600b80a9051a0092006c019006a0af4117823503c600ac01184b30026006c0088009001a0d741458021074600c40f481c30126010c00e8191042e0052010c28b08f20ea40658042801b0064000802d006a0af411a822f004215240f7800d006d008625980170396142c2a48024803b) (ReplayFast.packedGroup 1 0x190002002c09a802f000600ac0048027000d000e00980050005002e006800b0111003600c8035057a12cc00d8001002e00b4011802b003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16136 : (runProg 6 (evenMask 217) (s16136,get4 s16136 0) p16136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h78 h87 h90 h94 h102 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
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
  have good : Claims4 f s16136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5653 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1432,(R Z7604 u94 94),Z1432,Z1432⟩,(R u56 Z2849 56),(R Z4700 u124 124)⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z6802,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R (R Z1781 u66 66) u106 106),(R Z7787 u94 94),(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,Z3267,(R (R Z4854 u8 8) u93 93)⟩,⟨⟨Z1017,(R Z6967 u70 70),Z1017,Z1017⟩,(R u107 Z2229 107),Z3550,(R (R (R Z5010 u76 76) u93 93) u126 126)⟩,⟨⟨Z1154,Z7424,Z1154,Z1154⟩,(R u113 Z2550 113),Z3878,Z5322⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5724 u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1523,Z7648,Z1523,Z1523⟩,(R u56 Z2866 56),(R (R Z4768 u8 8) u79 79)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6845,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,Z7845,Z1876,Z1876⟩,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z4887 u8 8) u126 126)⟩,⟨⟨Z1034,(R (R Z7002 u70 70) u94 94),Z1034,Z1034⟩,(R u107 Z2273 107),Z3633,(R Z5050 u76 76)⟩,⟨⟨(R u56 Z1208 56),Z7487,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u113 Z2613 113),(R (R Z4040 u8 8) u124 124),(R Z5376 u106 106)⟩⟩,⟨⟨⟨Z173,(R (R Z5786 u124 124) u126 126),Z173,Z173⟩,⟨Z1586,Z7708,Z1586,Z1586⟩,Z3063,(R Z4790 u8 8)⟩,⟨⟨Z958,(R Z6886 u70 70),Z958,Z958⟩,Z1996,Z3359,(R Z4937 u76 76)⟩,⟨⟨Z1098,(R Z7029 u70 70),Z1098,Z1098⟩,(R (R Z2482 u110 110) u111 111),Z3719,(R (R (R Z5224 u79 79) u87 87) u93 93)⟩,⟨⟨(R u90 Z1284 90),(R Z7533 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R (R Z2679 u120 120) u124 124),(R Z4196 u79 79),Z5468⟩⟩,⟨⟨⟨Z300,(R Z6721 u70 70),Z300,Z300⟩,⟨(R u16 Z1642 16),Z7767,(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z3182,(R (R (R Z4815 u8 8) u87 87) u93 93)⟩,⟨⟨Z995,(R Z6949 u70 70),Z995,Z995⟩,(R u102 Z2079 102),Z3488,(R (R (R Z4968 u76 76) u87 87) u93 93)⟩,⟨⟨Z1114,(R Z7142 u94 94),Z1114,Z1114⟩,(R u113 Z2514 113),Z3830,(R (R Z5271 u79 79) u106 106)⟩,⟨⟨Z1403,(R Z7588 u94 94),Z1403,Z1403⟩,(R u56 Z2796 56),Z4496,(R (R Z5541 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z5675,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R Z1439 u26 26),Z7609,(R Z1439 u26 26),(R Z1439 u26 26)⟩,(R u56 Z2853 56),(R (R Z4735 u8 8) u76 76)⟩,⟨⟨(R u107 Z558 107),(R Z6809 u94 94),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1828 107),(R Z7791 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z3273 56),(R Z4859 u8 8)⟩,⟨⟨Z1021,(R (R Z6973 u70 70) u94 94),Z1021,Z1021⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3579,(R (R Z5018 u76 76) u124 124)⟩,⟨⟨Z1160,Z7433,Z1160,Z1160⟩,(R u113 Z2554 113),Z3883,(R Z5328 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5746 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1573,(R Z7655 u94 94),Z1573,Z1573⟩,Z2952,(R (R (R Z4773 u8 8) u79 79) u93 93)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6851 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1880,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z4893 u8 8) u106 106)⟩,⟨⟨Z1040,(R (R Z7006 u70 70) u94 94),Z1040,Z1040⟩,(R u45 Z2309 45),Z3654,(R (R Z5194 u79 79) u87 87)⟩,⟨⟨(R Z1222 u8 8),Z7495,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2626,(R Z4062 u76 76),(R Z5403 u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z5842 u106 106),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1590,(R Z7735 u94 94),Z1590,Z1590⟩,Z3073,(R (R Z4796 u8 8) u124 124)⟩,⟨⟨Z970,(R Z6933 u70 70),Z970,Z970⟩,Z2032,Z3378,(R Z4943 u76 76)⟩,⟨⟨Z1102,(R Z7036 u70 70),Z1102,Z1102⟩,(R (R Z2486 u80 80) u111 111),Z3760,(R (R Z5247 u79 79) u93 93)⟩,⟨⟨(R u90 Z1342 90),(R Z7538 u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u49 Z2694 49),(R Z4228 u79 79),Z5476⟩⟩,⟨⟨⟨Z333,(R Z6726 u70 70),Z333,Z333⟩,⟨Z1660,(R Z7772 u94 94),Z1660,Z1660⟩,Z3234,(R (R (R Z4820 u8 8) u87 87) u106 106)⟩,⟨⟨Z999,(R Z6953 u70 70),Z999,Z999⟩,(R u102 Z2088 102),Z3498,(R (R Z4991 u76 76) u93 93)⟩,⟨⟨Z1125,Z7401,Z1125,Z1125⟩,(R u113 Z2518 113),Z3859,(R (R Z5279 u79 79) u106 106)⟩,⟨⟨Z1409,Z7592,Z1409,Z1409⟩,(R (R Z2835 u87 87) u120 120),Z4570,(R (R Z5549 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5705 u124 124) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1464 u76 76) u124 124),Z7623,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u56 Z2857 56),(R (R (R Z4740 u8 8) u76 76) u93 93)⟩,⟨⟨(R u16 Z732 16),Z6816,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1849,(R Z7796 u94 94),Z1849,Z1849⟩,(R u56 Z3278 56),(R (R Z4865 u8 8) u124 124)⟩,⟨⟨Z1026,(R Z6981 u70 70),Z1026,Z1026⟩,(R u43 Z2245 43),Z3591,(R (R Z5027 u76 76) u126 126)⟩,⟨⟨Z1164,(R Z7454 u94 94),Z1164,Z1164⟩,Z2575,(R (R Z3976 u8 8) u76 76),(R Z5339 u87 87)⟩⟩,⟨⟨⟨Z139,Z5756,Z139,Z139⟩,⟨Z1577,(R Z7659 u94 94),Z1577,Z1577⟩,Z2999,(R (R Z4779 u8 8) u79 79)⟩,⟨⟨Z906,(R Z6855 u94 94),Z906,Z906⟩,Z1886,Z3335,(R (R (R Z4901 u8 8) u124 124) u126 126)⟩,⟨⟨Z1065,(R Z7010 u70 70),Z1065,Z1065⟩,(R u45 (R u43 Z2383 43) 45),Z3684,(R (R Z5205 u79 79) u124 124)⟩,⟨⟨Z1244,Z7500,Z1244,Z1244⟩,(R u56 Z2646 56),(R (R Z4098 u76 76) u106 106),(R Z5421 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5860 u106 106) u124 124) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z7740 u94 94),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,Z3078,(R Z4803 u8 8)⟩,⟨⟨(R Z985 u87 87),(R Z6938 u70 70),(R Z985 u87 87),(R Z985 u87 87)⟩,(R (R Z2048 u101 101) u111 111),Z3385,(R (R Z4950 u76 76) u126 126)⟩,⟨⟨Z1106,(R Z7086 u94 94),Z1106,Z1106⟩,(R u113 Z2506 113),Z3765,(R (R Z5259 u79 79) u93 93)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R Z7569 u94 94),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,Z2734,(R (R Z4246 u79 79) u126 126),(R Z5494 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z6738,(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z7776 u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R (R Z3258 u111 111) u125 125),(R Z4839 u8 8)⟩,⟨⟨Z1003,(R Z6958 u70 70),Z1003,Z1003⟩,Z2176,Z3505,(R (R Z4999 u76 76) u124 124)⟩,⟨⟨(R Z1143 u94 94),Z7413,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u49 Z2525 49),Z3863,(R (R Z5298 u79 79) u106 106)⟩,⟨⟨Z1418,Z7596,Z1418,Z1418⟩,(R u56 Z2841 56),(R Z4600 u106 106),(R (R Z5572 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5712 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1477,Z7629,Z1477,Z1477⟩,(R u56 Z2861 56),(R (R Z4746 u8 8) u76 76)⟩,⟨⟨(R u16 Z787 16),(R Z6839 u94 94),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1858,Z7827,Z1858,Z1858⟩,(R u56 Z3282 56),(R (R Z4873 u8 8) u124 124)⟩,⟨⟨Z1030,(R Z6997 u70 70),Z1030,Z1030⟩,(R u43 Z2249 43),Z3615,(R (R (R Z5044 u76 76) u106 106) u124 124)⟩,⟨⟨Z1168,(R Z7458 u94 94),Z1168,Z1168⟩,(R u113 Z2602 113),(R Z4024 u8 8),(R Z5360 u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5772 u126 126),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1582,(R Z7701 u94 94),Z1582,Z1582⟩,(R u107 Z3037 107),(R Z4784 u8 8)⟩,⟨⟨(R u90 Z924 90),Z6874,(R u90 Z924 90),(R u90 Z924 90)⟩,(R (R u102 (R (R Z1991 u70 70) u101 101) 102) u110 110),Z3352,(R (R (R Z4926 u76 76) u79 79) u93 93)⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R Z7015 u70 70),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,Z2435,Z3710,(R (R Z5216 u79 79) u106 106)⟩,⟨⟨(R (R Z1252 u87 87) u120 120),(R Z7522 u94 94),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4112 u76 76) u124 124),(R Z5459 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R Z5872 u124 124) u126 126),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u16 Z1631 16),Z7759,(R u16 Z1631 16),(R u16 Z1631 16)⟩,Z3173,(R Z4808 u8 8)⟩,⟨⟨Z991,(R Z6942 u70 70),Z991,Z991⟩,(R u56 Z2057 56),Z3437,(R (R Z4960 u76 76) u106 106)⟩,⟨⟨Z1110,(R Z7137 u94 94),Z1110,Z1110⟩,(R u113 Z2510 113),Z3826,(R (R (R Z5265 u79 79) u93 93) u124 124)⟩,⟨⟨Z1385,Z7577,Z1385,Z1385⟩,(R u102 Z2779 102),Z4330,(R (R Z5521 u87 87) u93 93)⟩⟩,⟨⟨⟨Z398,Z6793,Z398,Z398⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7782 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z3263 u111 111) u125 125),(R (R Z4847 u8 8) u126 126)⟩,⟨⟨Z1007,(R Z6963 u70 70),Z1007,Z1007⟩,(R u43 Z2223 43),Z3524,(R (R Z5005 u76 76) u93 93)⟩,⟨⟨Z1149,Z7418,Z1149,Z1149⟩,(R u49 Z2530 49),Z3874,(R (R Z5312 u79 79) u126 126)⟩,⟨⟨Z1422,(R Z7600 u94 94),Z1422,Z1422⟩,(R u56 Z2845 56),(R Z4674 u106 106),(R Z5580 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5658 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1433,Z7605,Z1433,Z1433⟩,(R u56 Z2850 56),(R Z4704 u126 126)⟩,⟨⟨(R u43 Z519 43),Z6805,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u43 Z1789 43),(R Z7788 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z3269 56),(R (R (R Z4856 u8 8) u93 93) u124 124)⟩,⟨⟨Z1018,(R Z6968 u70 70),Z1018,Z1018⟩,(R u107 Z2230 107),Z3553,(R (R Z5011 u76 76) u93 93)⟩,⟨⟨Z1155,(R Z7425 u94 94),Z1155,Z1155⟩,(R u113 Z2551 113),Z3880,(R Z5324 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5738 u93 93) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1528,Z7649,Z1528,Z1528⟩,(R u49 Z2902 49),(R (R Z4769 u8 8) u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6848 u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1877,Z7846,Z1877,Z1877⟩,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z4889 u8 8) u106 106)⟩,⟨⟨Z1036,(R (R Z7003 u70 70) u94 94),Z1036,Z1036⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),Z3635,(R (R (R Z5054 u76 76) u124 124) u126 126)⟩,⟨⟨(R u56 Z1210 56),Z7491,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u113 Z2614 113),(R (R Z4044 u8 8) u126 126),Z5377⟩⟩,⟨⟨⟨Z174,(R Z5802 u106 106),Z174,Z174⟩,⟨Z1587,Z7711,Z1587,Z1587⟩,Z3065,(R Z4792 u8 8)⟩,⟨⟨Z959,(R Z6888 u70 70),Z959,Z959⟩,Z2006,Z3372,(R Z4940 u76 76)⟩,⟨⟨Z1099,(R Z7030 u70 70),Z1099,Z1099⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3721,(R (R Z5225 u79 79) u87 87)⟩,⟨⟨(R (R Z1306 u73 73) u93 93),(R Z7534 u94 94),(R (R Z1306 u73 73) u93 93),(R (R Z1306 u73 73) u93 93)⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4212 u79 79) u93 93),(R Z5470 u124 124)⟩⟩,⟨⟨⟨Z320,(R (R Z6722 u70 70) u94 94),Z320,Z320⟩,⟨Z1647,Z7768,Z1647,Z1647⟩,Z3184,(R (R Z4816 u8 8) u87 87)⟩,⟨⟨Z996,(R (R Z6950 u70 70) u94 94),Z996,Z996⟩,Z2082,Z3489,(R (R (R Z4973 u76 76) u87 87) u106 106)⟩,⟨⟨Z1115,(R Z7144 u94 94),Z1115,Z1115⟩,(R u113 Z2515 113),Z3831,(R (R Z5274 u79 79) u124 124)⟩,⟨⟨Z1404,Z7589,Z1404,Z1404⟩,(R u56 Z2797 56),(R Z4516 u93 93),(R (R Z5545 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5693 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1440 90),Z7610,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u56 Z2854 56),(R (R Z4736 u8 8) u76 76)⟩,⟨⟨(R (R (R Z559 u73 73) u76 76) u79 79),Z6810,(R (R (R Z559 u73 73) u76 76) u79 79),(R (R (R Z559 u73 73) u76 76) u79 79)⟩,⟨(R u107 Z1830 107),(R Z7792 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z3275 56),(R Z4861 u8 8)⟩,⟨⟨Z1022,(R Z6977 u70 70),Z1022,Z1022⟩,Z2242,Z3581,(R (R Z5019 u76 76) u126 126)⟩,⟨⟨Z1161,(R Z7444 u94 94),Z1161,Z1161⟩,(R u113 Z2555 113),Z3884,(R Z5330 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5750 u93 93) u124 124) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1574,(R Z7656 u94 94),Z1574,Z1574⟩,Z2958,(R (R Z4774 u8 8) u79 79)⟩,⟨⟨Z883,(R Z6852 u94 94),Z883,Z883⟩,Z1882,Z3318,(R (R Z4895 u8 8) u124 124)⟩,⟨⟨Z1041,(R (R Z7007 u70 70) u94 94),Z1041,Z1041⟩,(R u45 Z2330 45),Z3656,(R Z5196 u79 79)⟩,⟨⟨Z1238,Z7496,Z1238,Z1238⟩,Z2628,(R (R Z4078 u76 76) u93 93),(R Z5409 u124 124)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5852 u126 126),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1591,(R Z7736 u94 94),Z1591,Z1591⟩,Z3074,(R (R Z4797 u8 8) u126 126)⟩,⟨⟨Z982,(R Z6934 u70 70),Z982,Z982⟩,(R (R Z2043 u101 101) u111 111),Z3380,(R (R Z4946 u76 76) u106 106)⟩,⟨⟨Z1103,Z7069,Z1103,Z1103⟩,(R u49 Z2491 49),Z3761,(R Z5248 u79 79)⟩,⟨⟨(R u90 (R u74 Z1343 74) 90),Z7557,(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,(R u113 Z2708 113),(R (R Z4232 u79 79) u106 106),(R Z5478 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R Z6727 u70 70),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1669,(R Z7773 u94 94),Z1669,Z1669⟩,Z3236,(R (R (R Z4823 u8 8) u87 87) u124 124)⟩,⟨⟨Z1000,(R Z6954 u70 70),Z1000,Z1000⟩,(R u102 Z2090 102),Z3500,(R Z4992 u76 76)⟩,⟨⟨Z1128,(R Z7402 u94 94),Z1128,Z1128⟩,(R u113 Z2520 113),Z3860,(R Z5280 u79 79)⟩,⟨⟨Z1410,Z7593,Z1410,Z1410⟩,(R (R Z2836 u87 87) u120 120),Z4572,(R Z5550 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5708 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1467,Z7624,Z1467,Z1467⟩,(R u56 Z2858 56),(R (R Z4741 u8 8) u76 76)⟩,⟨⟨(R Z750 u13 13),Z6817,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1850,Z7808,Z1850,Z1850⟩,(R u56 Z3279 56),(R (R Z4866 u8 8) u126 126)⟩,⟨⟨Z1027,(R (R Z6992 u70 70) u94 94),Z1027,Z1027⟩,(R u43 Z2246 43),Z3594,(R (R Z5036 u76 76) u106 106)⟩,⟨⟨Z1165,(R Z7455 u94 94),Z1165,Z1165⟩,(R u49 Z2576 49),(R (R Z3984 u8 8) u79 79),Z5353⟩⟩,⟨⟨⟨Z141,(R Z5758 u124 124),Z141,Z141⟩,⟨Z1578,Z7673,Z1578,Z1578⟩,(R u43 Z3005 43),(R (R (R Z4781 u8 8) u79 79) u124 124)⟩,⟨⟨(R Z907 u26 26),Z6858,(R Z907 u26 26),(R Z907 u26 26)⟩,Z1888,Z3337,(R (R Z4902 u8 8) u124 124)⟩,⟨⟨Z1068,(R Z7011 u70 70),Z1068,Z1068⟩,(R u45 (R u43 Z2393 43) 45),Z3686,(R Z5207 u79 79)⟩,⟨⟨(R (R Z1249 u87 87) u120 120),Z7502,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,(R u56 Z2647 56),(R (R Z4100 u76 76) u106 106),Z5444⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5866 u124 124) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z7741,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,(R u45 Z3108 45),(R Z4804 u8 8)⟩,⟨⟨(R Z988 u87 87),(R Z6939 u70 70),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2049,Z3388,(R (R Z4952 u76 76) u87 87)⟩,⟨⟨Z1107,Z7095,Z1107,Z1107⟩,(R u113 Z2507 113),Z3767,(R (R Z5261 u79 79) u93 93)⟩,⟨⟨Z1360,Z7573,Z1360,Z1360⟩,(R u56 Z2736 56),(R (R Z4248 u79 79) u126 126),(R Z5500 u124 124)⟩⟩,⟨⟨⟨Z385,(R Z6739 u94 94),Z385,Z385⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z7777 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R (R Z3260 u111 111) u125 125),(R (R Z4843 u8 8) u106 106)⟩,⟨⟨Z1004,(R Z6959 u70 70),Z1004,Z1004⟩,(R Z2178 u10 10),Z3517,(R (R Z5000 u76 76) u126 126)⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R Z7414 u94 94),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,(R u49 Z2526 49),Z3866,(R (R Z5302 u79 79) u106 106)⟩,⟨⟨Z1419,(R Z7597 u94 94),Z1419,Z1419⟩,(R u56 Z2842 56),Z4604,(R (R Z5576 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5716 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1487 u13 13),Z7632,(R Z1487 u13 13),(R Z1487 u13 13)⟩,(R u56 Z2862 56),(R (R (R Z4748 u8 8) u76 76) u124 124)⟩,⟨⟨(R u16 Z796 16),Z6840,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1862,Z7829,Z1862,Z1862⟩,Z3283,(R (R Z4874 u8 8) u126 126)⟩,⟨⟨Z1031,(R Z6999 u70 70),Z1031,Z1031⟩,(R u43 Z2250 43),Z3616,(R (R Z5046 u76 76) u106 106)⟩,⟨⟨Z1172,(R Z7460 u94 94),Z1172,Z1172⟩,(R u113 Z2603 113),(R (R Z4026 u8 8) u106 106),Z5362⟩⟩,⟨⟨⟨Z165,(R Z5774 u106 106),Z165,Z165⟩,⟨Z1583,(R Z7704 u94 94),Z1583,Z1583⟩,(R u107 Z3041 107),(R (R Z4785 u8 8) u87 87)⟩,⟨⟨(R Z932 u66 66),Z6877,(R Z932 u66 66),(R Z932 u66 66)⟩,(R (R u102 (R (R Z1993 u70 70) u101 101) 102) u110 110),Z3353,(R (R (R Z4931 u76 76) u79 79) u106 106)⟩,⟨⟨Z1095,(R Z7021 u70 70),Z1095,Z1095⟩,(R u16 Z2455 16),Z3712,(R (R Z5219 u79 79) u124 124)⟩,⟨⟨(R Z1253 u120 120),Z7526,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4116 u76 76) u126 126),Z5464⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z6677,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u16 Z1633 16),Z7762,(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z3179,(R (R Z4810 u8 8) u124 124)⟩,⟨⟨Z992,(R Z6943 u70 70),Z992,Z992⟩,(R u56 Z2066 56),Z3439,(R Z4961 u76 76)⟩,⟨⟨Z1111,(R Z7138 u94 94),Z1111,Z1111⟩,(R u113 Z2511 113),Z3827,(R (R (R Z5266 u79 79) u93 93) u126 126)⟩,⟨⟨Z1391,Z7580,Z1391,Z1391⟩,(R (R Z2782 u120 120) u126 126),Z4332,(R Z5522 u87 87)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u80 80),Z6796,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7783 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z3264,(R Z4848 u8 8)⟩,⟨⟨Z1008,(R Z6964 u70 70),Z1008,Z1008⟩,(R u43 Z2224 43),Z3528,(R (R (R Z5006 u76 76) u93 93) u106 106)⟩,⟨⟨Z1151,Z7419,Z1151,Z1151⟩,(R u49 Z2531 49),Z3875,Z5317⟩,⟨⟨Z1423,(R Z7601 u94 94),Z1423,Z1423⟩,(R u56 Z2846 56),(R Z4676 u106 106),(R (R (R Z5584 u87 87) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5667,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1434 u26 26),Z7607,(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u56 Z2851 56),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R u43 Z522 43),Z6807,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1815 107),(R Z7789 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z3270,(R (R (R Z4857 u8 8) u93 93) u126 126)⟩,⟨⟨Z1019,(R Z6969 u70 70),Z1019,Z1019⟩,(R u107 Z2238 107),Z3555,(R (R Z5015 u76 76) u106 106)⟩,⟨⟨Z1158,Z7429,Z1158,Z1158⟩,(R u113 Z2552 113),Z3881,(R Z5325 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5744 u93 93) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1534,Z7651,Z1534,Z1534⟩,(R u113 Z2921 113),(R (R (R Z4770 u8 8) u79 79) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6849 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1878,Z7848,Z1878,Z1878⟩,(R (R Z3314 u120 120) u126 126),(R (R (R Z4891 u8 8) u106 106) u124 124)⟩,⟨⟨Z1037,(R (R Z7004 u70 70) u94 94),Z1037,Z1037⟩,(R u45 Z2299 45),Z3641,(R (R Z5056 u76 76) u126 126)⟩,⟨⟨(R u56 Z1216 56),(R Z7492 u94 94),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u113 Z2616 113),(R Z4048 u8 8),(R Z5379 u124 124)⟩⟩,⟨⟨⟨Z186,(R Z5808 u124 124),Z186,Z186⟩,⟨Z1588,(R Z7733 u94 94),Z1588,Z1588⟩,Z3067,(R (R Z4793 u8 8) u106 106)⟩,⟨⟨Z960,(R Z6889 u70 70),Z960,Z960⟩,Z2017,Z3373,(R (R Z4941 u76 76) u93 93)⟩,⟨⟨Z1100,(R Z7031 u70 70),Z1100,Z1100⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3756,(R (R Z5230 u79 79) u87 87)⟩,⟨⟨(R u90 Z1335 90),(R Z7535 u94 94),(R u90 Z1335 90),(R u90 Z1335 90)⟩,Z2681,(R Z4216 u79 79),(R Z5471 u126 126)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z6723 u70 70),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1656,(R Z7769 u94 94),Z1656,Z1656⟩,Z3211,(R (R Z4817 u8 8) u87 87)⟩,⟨⟨Z997,(R Z6951 u70 70),Z997,Z997⟩,Z2084,Z3491,(R (R (R Z4976 u76 76) u87 87) u124 124)⟩,⟨⟨Z1121,Z7151,Z1121,Z1121⟩,(R u113 Z2516 113),Z3854,(R (R Z5275 u79 79) u126 126)⟩,⟨⟨Z1407,Z7590,Z1407,Z1407⟩,Z2830,(R Z4536 u93 93),(R Z5546 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5699 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1441 90),Z7611,(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u56 Z2855 56),(R (R (R Z4737 u8 8) u76 76) u87 87)⟩,⟨⟨(R u16 Z582 16),Z6813,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1833,(R Z7793 u94 94),Z1833,Z1833⟩,Z3276,(R (R Z4862 u8 8) u106 106)⟩,⟨⟨Z1023,(R Z6978 u70 70),Z1023,Z1023⟩,(R u43 Z2243 43),Z3585,(R (R Z5023 u76 76) u106 106)⟩,⟨⟨Z1162,Z7448,Z1162,Z1162⟩,(R u113 Z2556 113),Z3886,(R Z5335 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5751 u93 93) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1575,(R Z7657 u94 94),Z1575,Z1575⟩,Z2963,(R (R Z4775 u8 8) u79 79)⟩,⟨⟨(R Z904 u26 26),(R Z6853 u94 94),(R Z904 u26 26),(R Z904 u26 26)⟩,Z1884,Z3320,(R (R Z4896 u8 8) u126 126)⟩,⟨⟨Z1044,(R (R Z7008 u70 70) u94 94),Z1044,Z1044⟩,(R u45 Z2332 45),Z3680,(R Z5198 u79 79)⟩,⟨⟨Z1239,Z7497,Z1239,Z1239⟩,(R u56 Z2634 56),(R (R Z4080 u76 76) u93 93),(R Z5410 u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z5854 u106 106) u124 124),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,⟨Z1592,(R Z7737 u94 94),Z1592,Z1592⟩,Z3075,(R Z4798 u8 8)⟩,⟨⟨(R Z983 u87 87),(R Z6936 u70 70),(R Z983 u87 87),(R Z983 u87 87)⟩,(R (R Z2044 u101 101) u111 111),Z3382,(R Z4947 u76 76)⟩,⟨⟨Z1104,(R Z7073 u94 94),Z1104,Z1104⟩,(R u49 Z2495 49),Z3762,(R Z5253 u79 79)⟩,⟨⟨(R u90 (R u74 Z1347 74) 90),Z7561,(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,(R u113 Z2714 113),(R Z4236 u79 79),(R Z5479 u126 126)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u87 87),(R Z6729 u70 70),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z7774 u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,Z3244,(R (R (R Z4824 u8 8) u87 87) u126 126)⟩,⟨⟨Z1001,(R Z6955 u70 70),Z1001,Z1001⟩,Z2093,Z3501,(R (R Z4996 u76 76) u106 106)⟩,⟨⟨Z1134,Z7406,Z1134,Z1134⟩,(R u113 Z2521 113),Z3861,(R (R Z5282 u79 79) u124 124)⟩,⟨⟨Z1411,Z7594,Z1411,Z1411⟩,(R (R Z2837 u87 87) u120 120),(R Z4580 u124 124),(R (R Z5566 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5710 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1468,Z7625,Z1468,Z1468⟩,(R u56 Z2859 56),(R (R Z4742 u8 8) u76 76)⟩,⟨⟨(R u16 Z783 16),(R Z6830 u94 94),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1853,Z7811,Z1853,Z1853⟩,Z3280,(R Z4867 u8 8)⟩,⟨⟨Z1028,(R Z6993 u70 70),Z1028,Z1028⟩,(R u43 Z2247 43),Z3613,(R (R Z5040 u76 76) u126 126)⟩,⟨⟨Z1166,(R Z7456 u94 94),Z1166,Z1166⟩,(R u49 Z2579 49),(R Z4012 u8 8),(R Z5357 u106 106)⟩⟩,⟨⟨⟨Z161,(R Z5759 u126 126),Z161,Z161⟩,⟨Z1580,Z7684,Z1580,Z1580⟩,(R u43 Z3009 43),(R (R (R Z4782 u8 8) u79 79) u126 126)⟩,⟨⟨(R Z908 u26 26),Z6862,(R Z908 u26 26),(R Z908 u26 26)⟩,Z1889,Z3339,(R (R Z4903 u8 8) u126 126)⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(R Z7012 u70 70),(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,(R u45 (R u43 Z2394 43) 45),Z3707,(R Z5212 u79 79)⟩,⟨⟨(R (R Z1250 u87 87) u120 120),(R Z7503 u94 94),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,Z2648,(R Z4102 u76 76),(R Z5451 u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5867 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z7743,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,(R u45 Z3115 45),(R Z4806 u8 8)⟩,⟨⟨Z989,(R Z6940 u70 70),Z989,Z989⟩,Z2054,Z3432,(R (R Z4955 u76 76) u93 93)⟩,⟨⟨Z1108,(R Z7098 u94 94),Z1108,Z1108⟩,(R u113 Z2508 113),Z3799,(R (R (R Z5262 u79 79) u93 93) u106 106)⟩,⟨⟨Z1362,Z7574,Z1362,Z1362⟩,(R u56 Z2749 56),(R Z4252 u79 79),(R Z5501 u126 126)⟩⟩,⟨⟨⟨Z386,(R Z6784 u94 94),Z386,Z386⟩,⟨Z1678,(R Z7778 u94 94),Z1678,Z1678⟩,(R (R Z3261 u111 111) u125 125),(R Z4844 u8 8)⟩,⟨⟨Z1005,(R Z6961 u70 70),Z1005,Z1005⟩,(R u43 Z2213 43),Z3519,(R (R Z5002 u76 76) u93 93)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z7415,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,(R u49 Z2528 49),Z3868,(R (R Z5304 u79 79) u124 124)⟩,⟨⟨Z1420,(R Z7598 u94 94),Z1420,Z1420⟩,(R u56 Z2843 56),(R Z4612 u124 124),(R (R Z5578 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5720 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1490 u13 13),(R Z7643 u94 94),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u56 Z2864 56),(R (R (R Z4749 u8 8) u76 76) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6843,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,Z7836,Z1866,Z1866⟩,(R u56 Z3284 56),(R (R Z4883 u8 8) u106 106)⟩,⟨⟨Z1032,(R Z7000 u70 70),Z1032,Z1032⟩,(R u43 Z2251 43),Z3620,(R (R Z5048 u76 76) u124 124)⟩,⟨⟨Z1201,Z7467,Z1201,Z1201⟩,(R u113 Z2604 113),(R (R Z4028 u8 8) u106 106),(R Z5363 u93 93)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5780 u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1584,Z7705,Z1584,Z1584⟩,(R u107 Z3042 107),(R Z4787 u8 8)⟩,⟨⟨Z941,Z6878,Z941,Z941⟩,(R (R u102 (R (R Z1994 u70 70) u101 101) 102) u110 110),Z3355,(R (R (R Z4934 u76 76) u79 79) u124 124)⟩,⟨⟨Z1096,(R Z7027 u70 70),Z1096,Z1096⟩,Z2456,Z3713,(R (R Z5220 u79 79) u126 126)⟩,⟨⟨Z1254,(R Z7531 u94 94),Z1254,Z1254⟩,(R Z2677 u120 120),(R Z4192 u79 79),Z5466⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),(R Z6717 u70 70),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u16 Z1637 16),Z7764,(R u16 Z1637 16),(R u16 Z1637 16)⟩,Z3180,(R (R Z4811 u8 8) u126 126)⟩,⟨⟨Z993,(R Z6945 u70 70),Z993,Z993⟩,(R u102 Z2076 102),Z3460,(R (R Z4963 u76 76) u124 124)⟩,⟨⟨Z1112,(R Z7140 u94 94),Z1112,Z1112⟩,(R u113 Z2512 113),Z3828,(R (R Z5267 u79 79) u93 93)⟩,⟨⟨Z1394,Z7584,Z1394,Z1394⟩,Z2787,(R Z4360 u124 124),(R Z5527 u87 87)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u80 80),(R Z6797 u94 94),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1731,(R Z7784 u94 94),Z1731,Z1731⟩,Z3265,(R (R Z4849 u8 8) u93 93)⟩,⟨⟨Z1009,(R Z6965 u70 70),Z1009,Z1009⟩,(R u43 Z2225 43),Z3538,(R (R Z5007 u76 76) u93 93)⟩,⟨⟨Z1152,Z7420,Z1152,Z1152⟩,(R u49 Z2532 49),Z3876,Z5318⟩,⟨⟨Z1430,(R Z7602 u94 94),Z1430,Z1430⟩,(R u56 Z2847 56),(R (R Z4684 u106 106) u124 124),(R (R Z5585 u87 87) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z5669 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1435 u26 26),Z7608,(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u56 Z2852 56),(R (R (R Z4734 u8 8) u76 76) u79 79)⟩,⟨⟨(R u43 Z531 43),Z6808,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u107 Z1819 107),(R Z7790 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 Z3272 56),(R (R Z4858 u8 8) u93 93)⟩,⟨⟨Z1020,(R Z6970 u70 70),Z1020,Z1020⟩,(R u107 Z2240 107),Z3575,(R Z5016 u76 76)⟩,⟨⟨Z1159,Z7430,Z1159,Z1159⟩,(R u113 Z2553 113),Z3882,Z5326⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5745 u93 93) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1572,(R Z7654 u94 94),Z1572,Z1572⟩,(R (R Z2942 u105 105) u125 125),(R (R Z4772 u8 8) u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6850 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1879,Z7851,Z1879,Z1879⟩,(R (R Z3315 u120 120) u124 124),(R (R (R Z4892 u8 8) u106 106) u126 126)⟩,⟨⟨Z1039,(R (R Z7005 u70 70) u94 94),Z1039,Z1039⟩,(R u45 Z2300 45),Z3653,(R Z5193 u79 79)⟩,⟨⟨(R u56 Z1219 56),Z7494,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u113 Z2617 113),(R (R Z4056 u76 76) u79 79),Z5385⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z5838 u106 106),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨Z1589,(R Z7734 u94 94),Z1589,Z1589⟩,Z3070,(R Z4794 u8 8)⟩,⟨⟨Z962,(R (R Z6892 u70 70) u94 94),Z962,Z962⟩,Z2021,Z3375,(R Z4942 u76 76)⟩,⟨⟨Z1101,(R Z7033 u70 70),Z1101,Z1101⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3759,(R (R Z5234 u79 79) u87 87)⟩,⟨⟨(R u90 (R u74 Z1341 74) 90),(R Z7536 u94 94),(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,(R u49 Z2688 49),(R Z4220 u79 79),(R Z5475 u106 106)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z6724 u70 70),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1658,(R Z7771 u94 94),Z1658,Z1658⟩,Z3232,(R (R Z4819 u8 8) u87 87)⟩,⟨⟨Z998,(R Z6952 u70 70),Z998,Z998⟩,(R u102 Z2086 102),Z3495,(R (R (R Z4977 u76 76) u87 87) u126 126)⟩,⟨⟨Z1122,Z7399,Z1122,Z1122⟩,(R u113 Z2517 113),Z3858,(R Z5276 u79 79)⟩,⟨⟨Z1408,Z7591,Z1408,Z1408⟩,(R Z2834 u120 120),Z4564,(R (R Z5548 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5700 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1450 90),Z7617,(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R u56 Z2856 56),(R (R Z4739 u8 8) u76 76)⟩,⟨⟨(R Z589 u10 10),Z6814,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1837,(R Z7795 u94 94),Z1837,Z1837⟩,Z3277,(R Z4863 u8 8)⟩,⟨⟨Z1025,(R Z6980 u70 70),Z1025,Z1025⟩,(R u43 Z2244 43),Z3589,(R (R Z5026 u76 76) u124 124)⟩,⟨⟨Z1163,(R Z7453 u94 94),Z1163,Z1163⟩,(R u113 Z2558 113),(R Z3962 u124 124),(R (R Z5338 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5755 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1576,(R Z7658 u94 94),Z1576,Z1576⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z4778 u8 8) u79 79) u106 106)⟩,⟨⟨(R Z905 u26 26),(R Z6854 u94 94),(R Z905 u26 26),(R Z905 u26 26)⟩,Z1885,Z3322,(R Z4897 u8 8)⟩,⟨⟨Z1051,(R Z7009 u70 70),Z1051,Z1051⟩,(R u45 Z2335 45),Z3683,(R Z5199 u79 79)⟩,⟨⟨Z1241,Z7499,Z1241,Z1241⟩,(R u56 Z2645 56),(R Z4096 u76 76),(R (R Z5415 u124 124) u126 126)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z5856 u106 106),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,⟨Z1605,(R Z7739 u94 94),Z1605,Z1605⟩,Z3077,(R Z4801 u8 8)⟩,⟨⟨(R Z984 u87 87),(R (R Z6937 u70 70) u94 94),(R Z984 u87 87),(R Z984 u87 87)⟩,(R (R Z2046 u101 101) u111 111),Z3384,(R (R Z4949 u76 76) u124 124)⟩,⟨⟨Z1105,Z7082,Z1105,Z1105⟩,(R u49 Z2505 49),Z3763,(R (R Z5258 u79 79) u93 93)⟩,⟨⟨(R u90 (R u74 Z1353 74) 90),Z7563,(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,(R u113 Z2720 113),(R (R Z4244 u79 79) u124 124),Z5480⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z6730 u70 70),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z7775 u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z3246,(R (R Z4825 u8 8) u87 87)⟩,⟨⟨Z1002,(R Z6956 u70 70),Z1002,Z1002⟩,(R u45 (R u43 Z2103 43) 45),Z3503,(R Z4997 u76 76)⟩,⟨⟨(R (R Z1142 u70 70) u94 94),Z7411,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,Z2522,Z3862,(R (R Z5283 u79 79) u126 126)⟩,⟨⟨Z1413,Z7595,Z1413,Z1413⟩,(R (R Z2838 u87 87) u120 120),(R Z4584 u126 126),(R (R Z5570 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5711 u93 93) u106 106),Z88,Z88⟩,⟨Z1471,Z7626,Z1471,Z1471⟩,(R u56 Z2860 56),(R (R (R Z4745 u8 8) u76 76) u106 106)⟩,⟨⟨(R u16 Z784 16),Z6831,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1856,Z7826,Z1856,Z1856⟩,(R u56 Z3281 56),(R (R Z4870 u8 8) u106 106)⟩,⟨⟨Z1029,(R Z6996 u70 70),Z1029,Z1029⟩,(R u43 Z2248 43),Z3614,(R (R Z5042 u76 76) u106 106)⟩,⟨⟨Z1167,(R Z7457 u94 94),Z1167,Z1167⟩,(R u49 Z2588 49),(R Z4016 u8 8),Z5358⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5768 u106 106),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1581,Z7693,Z1581,Z1581⟩,(R u43 Z3018 43),(R (R Z4783 u8 8) u79 79)⟩,⟨⟨(R u90 Z920 90),Z6872,(R u90 Z920 90),(R u90 Z920 90)⟩,(R u102 Z1981 102),Z3351,(R (R Z4922 u76 76) u79 79)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R Z7013 u70 70),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3708,(R Z5213 u79 79)⟩,⟨⟨(R (R Z1251 u87 87) u120 120),Z7507,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,Z2652,(R Z4104 u76 76),(R Z5454 u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z5868 u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1625,Z7747,Z1625,Z1625⟩,(R u45 Z3121 45),(R (R Z4807 u8 8) u106 106)⟩,⟨⟨Z990,(R Z6941 u70 70),Z990,Z990⟩,(R u56 Z2055 56),Z3436,(R Z4956 u76 76)⟩,⟨⟨Z1109,(R Z7109 u94 94),Z1109,Z1109⟩,(R u113 Z2509 113),Z3823,(R (R Z5263 u79 79) u93 93)⟩,⟨⟨Z1365,Z7576,Z1365,Z1365⟩,(R u102 Z2770 102),(R Z4304 u124 124),(R (R Z5506 u124 124) u126 126)⟩⟩,⟨⟨⟨Z389,Z6786,Z389,Z389⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7781 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z3262 u111 111),(R (R Z4846 u8 8) u124 124)⟩,⟨⟨Z1006,(R (R Z6962 u70 70) u94 94),Z1006,Z1006⟩,(R u43 Z2222 43),Z3521,(R (R Z5003 u76 76) u93 93)⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z7417,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,(R u49 Z2529 49),Z3873,(R (R Z5305 u79 79) u126 126)⟩,⟨⟨Z1421,(R Z7599 u94 94),Z1421,Z1421⟩,(R u56 Z2844 56),(R Z4616 u126 126),(R (R Z5579 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z5722 u93 93) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1521,Z7647,Z1521,Z1521⟩,(R u56 Z2865 56),(R (R Z4750 u8 8) u76 76)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6844,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1869,Z7844,Z1869,Z1869⟩,Z3300,(R (R Z4886 u8 8) u124 124)⟩,⟨⟨Z1033,(R (R Z7001 u70 70) u94 94),Z1033,Z1033⟩,(R u43 Z2252 43),Z3632,(R (R Z5049 u76 76) u126 126)⟩,⟨⟨(R u56 Z1205 56),Z7485,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u113 Z2605 113),(R Z4032 u8 8),(R Z5368 u93 93)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5781 u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1585,Z7707,Z1585,Z1585⟩,(R u107 Z3044 107),(R (R Z4788 u8 8) u93 93)⟩,⟨⟨Z957,Z6880,Z957,Z957⟩,(R (R u102 (R Z1995 u70 70) 102) u110 110),Z3357,(R (R (R Z4935 u76 76) u79 79) u126 126)⟩,⟨⟨Z1097,(R Z7028 u70 70),Z1097,Z1097⟩,Z2478,Z3715,(R (R Z5223 u79 79) u87 87)⟩,⟨⟨(R Z1276 u26 26),(R Z7532 u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R Z2678 u124 124),(R Z4194 u79 79),(R Z5467 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(R Z6718 u70 70),(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,⟨(R u16 Z1639 16),Z7765,(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z3181,(R Z4812 u8 8)⟩,⟨⟨Z994,(R Z6946 u70 70),Z994,Z994⟩,(R u102 Z2077 102),Z3464,(R (R Z4964 u76 76) u126 126)⟩,⟨⟨Z1113,(R Z7141 u94 94),Z1113,Z1113⟩,(R u113 Z2513 113),Z3829,(R Z5268 u79 79)⟩,⟨⟨Z1395,Z7587,Z1395,Z1395⟩,(R u56 Z2795 56),Z4494,(R (R Z5532 u87 87) u93 93)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),Z6801,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1754 u38 38),(R Z7786 u94 94),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u56 Z3266 56),(R (R (R Z4853 u8 8) u93 93) u106 106)⟩,⟨⟨Z1016,(R Z6966 u70 70),Z1016,Z1016⟩,(R u107 Z2228 107),Z3545,(R (R (R Z5009 u76 76) u93 93) u124 124)⟩,⟨⟨Z1153,Z7422,Z1153,Z1153⟩,(R u113 Z2549 113),Z3877,(R Z5321 u106 106)⟩,⟨⟨Z1431,(R Z7603 u94 94),Z1431,Z1431⟩,(R u56 Z2848 56),(R (R Z4688 u106 106) u126 126),(R (R Z5586 u87 87) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16136 ok16136)
