import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35080 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 222127) (lf 8175440747327524) (lf 3589)) (node (lf 14107824679) (lf 7470651104317456) (lf 14107824679) (lf 14107824679)) (node (lf 34276212411) (lf 6767929488075820) (lf 34276212411) (lf 34276212411)) (node (lf 29150759) (lf 11700575672328) (lf 29150759) (lf 29150759))) (node (node (lf 22722974343) (lf 219517) (lf 16383196322854) (lf 22722974343)) (node (lf 6319525391) (lf 7469964983286808) (lf 6319525391) (lf 6319525391)) (node (lf 27030030985) (lf 13218583964724) (lf 27030030985) (lf 27030030985)) (node (lf 16317982808236) (lf 8316449356544008) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 13380115) (lf 22591334440) (lf 8598068216757304) (lf 13380115)) (node (lf 5550549658663143444) (lf 8953343619162136) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 28105874065) (lf 7473131447949376) (lf 28105874065) (lf 28105874065)) (node (lf 64875241) (lf 16242520911884) (lf 64875241) (lf 64875241))) (node (node (lf 58030741) (lf 25007290426) (lf 58030741) (lf 58030741)) (node (lf 25685227179) (lf 17475986585630) (lf 25685227179) (lf 25685227179)) (node (lf 113307) (lf 14524548673572) (lf 113307) (lf 113307)) (node (lf 206093) (lf 14315701684244) (lf 206093) (lf 206093)))) (node (node (node (lf 99979) (lf 215375) (lf 8317002870458404) (lf 99979)) (node (lf 44386953) (lf 19359882256) (lf 44386953) (lf 44386953)) (node (lf 17071677) (lf 8457466555695148) (lf 17071677) (lf 17071677)) (node (lf 12674084653010984) (lf 6624850704607240) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 3938827) (lf 14182422453264) (lf 8386547786739754) (lf 3938827)) (node (lf 50682513) (lf 6415395885439000) (lf 50682513) (lf 50682513)) (node (lf 8177644761352328) (lf 17481623703604) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8953355324476622) (lf 12938336279564) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 40184453) (lf 14041901471788) (lf 15970885226556) (lf 40184453)) (node (lf 33200369331) (lf 6767240414255134) (lf 33200369331) (lf 33200369331)) (node (lf 124627) (lf 8458845240207436) (lf 124627) (lf 124627)) (node (lf 33355323) (lf 6484114020509710) (lf 33355323) (lf 33355323))) (node (node (lf 7824008685366414) (lf 17480969944128) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8809175004828826) (lf 16515252378664) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 130783) (lf 14522670142502) (lf 130783) (lf 130783)) (node (lf 207141) (lf 14317580739604) (lf 207141) (lf 207141)))) (node (node (node (lf 43324037) (lf 220075) (lf 6486178826052646) (lf 43324037)) (node (lf 5372024290913567754) (lf 8949356815739920) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 104131) (lf 8953346303516716) (lf 104131) (lf 104131)) (node (lf 29153899) (lf 8596275067897864) (lf 29153899) (lf 29153899))) (node (node (lf 9434640309031940) (lf 13425302336536) (lf 14318393913394) (lf 9434640309031940)) (node (lf 5514450355327091730) (lf 20433627160) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 22829382010892) (lf 8949636793922614) (lf 22829382010892) (lf 22829382010892)) (node (lf 63299281) (lf 12666410125324) (lf 63299281) (lf 63299281))) (node (node (lf 48049799) (lf 32263430190) (lf 16386965429356) (lf 48049799)) (node (lf 94777) (lf 13215362738206) (lf 94777) (lf 94777)) (node (lf 8600133718083732) (lf 14525078206472) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34291441343) (lf 14315968547854) (lf 34291441343) (lf 34291441343))) (node (node (lf 84517) (lf 32263436400) (lf 84517) (lf 84517)) (node (lf 11126791401141292) (lf 7050091124785192) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 124651) (lf 16247771682858) (lf 124651) (lf 124651)) (node (lf 213295) (lf 6274247689784356) (lf 213295) (lf 213295)))) (node (node (node (lf 52240007) (lf 201071) (lf 6697972254930982) (lf 52240007)) (node (lf 8199096845) (lf 8950593766330384) (lf 8199096845) (lf 8199096845)) (node (lf 8036632260609156) (lf 14044563013678) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16806894125) (lf 6486174799520776) (lf 16806894125) (lf 16806894125))) (node (node (lf 7258857692533894) (lf 26213902366) (lf 8598479728314418) (lf 7258857692533894)) (node (lf 8201201189) (lf 7472301445513240) (lf 8201201189) (lf 8201201189)) (node (lf 22967089927182) (lf 7261199774810170) (lf 22967089927182) (lf 22967089927182)) (node (lf 13097123365570612) (lf 27961873420) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 14863981684872) (lf 34142485556) (lf 14863981684872) (lf 14863981684872)) (node (lf 24878338713) (lf 7261196016713758) (lf 24878338713) (lf 24878338713)) (node (lf 126663) (lf 55418892) (lf 126663) (lf 126663)) (node (lf 199939) (lf 14318921349134) (lf 199939) (lf 199939))) (node (node (lf 5299825684777029154) (lf 8947295231422480) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740691487) (lf 13766999694380) (lf 8740691487) (lf 8740691487)) (node (lf 30722597) (lf 15971287879740) (lf 30722597) (lf 30722597)) (node (lf 214327) (lf 8174478674646052) (lf 214327) (lf 214327))))) (node (node (node (node (lf 4650039322884967428) (lf 204101) (lf 6697971986495524) (lf 4650039322884967428)) (node (lf 14103628297) (lf 6415394811697168) (lf 14103628297) (lf 14103628297)) (node (lf 25684700831) (lf 7471616935095340) (lf 25684700831) (lf 25684700831)) (node (lf 61197991) (lf 15961199482888) (lf 61197991) (lf 61197991))) (node (node (lf 27017941637) (lf 217471) (lf 8601226896791590) (lf 27017941637)) (node (lf 14910510607) (lf 6063277284020248) (lf 14910510607) (lf 14910510607)) (node (lf 29180138181) (lf 13219120837684) (lf 29180138181) (lf 29180138181)) (node (lf 17075330607) (lf 8175849306094600) (lf 17075330607) (lf 17075330607))) (node (node (lf 47001235) (lf 16518890971176) (lf 8319479455993912) (lf 47001235)) (node (lf 8470687283) (lf 11566092144670) (lf 8470687283) (lf 8470687283)) (node (lf 32401365705) (lf 14182014557248) (lf 32401365705) (lf 32401365705)) (node (lf 64344761) (lf 27966601228) (lf 64344761) (lf 64344761))) (node (node (lf 57768090) (lf 13770118172736) (lf 57768090) (lf 57768090)) (node (lf 33738290867) (lf 6556135522326568) (lf 33738290867) (lf 33738290867)) (node (lf 114331) (lf 14525353983012) (lf 114331) (lf 114331)) (node (lf 199957) (lf 6485351776406548) (lf 199957) (lf 199957)))) (node (node (node (lf 68101) (lf 211285) (lf 16795512662052) (lf 68101)) (node (lf 31317117577) (lf 13213483690000) (lf 31317117577) (lf 31317117577)) (node (lf 17070649) (lf 8458016311513132) (lf 17070649) (lf 17070649)) (node (lf 61198025) (lf 8595175556261896) (lf 61198025) (lf 61198025))) (node (node (lf 44899979) (lf 21915301904) (lf 14318928689194) (lf 44899979)) (node (lf 63275689) (lf 11840183621656) (lf 63275689) (lf 63275689)) (node (lf 20748875) (lf 17482160576564) (lf 20748875) (lf 20748875)) (node (lf 17487022116046) (lf 11427307333644) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 14588969297028) (lf 16518892019756) (lf 8319479992864828) (lf 14588969297028)) (node (lf 33200369319) (lf 8456090287101982) (lf 33200369319) (lf 33200369319)) (node (lf 23380213670980) (lf 8953350598484044) (lf 23380213670980) (lf 23380213670980)) (node (lf 65922747) (lf 6274107298039822) (lf 65922747) (lf 65922747))) (node (node (lf 33311) (lf 14595960645708) (lf 33311) (lf 33311)) (node (lf 8740173365) (lf 13216704915496) (lf 8740173365) (lf 8740173365)) (node (lf 54887) (lf 28374551590) (lf 54887) (lf 54887)) (node (lf 202023) (lf 6697694961102868) (lf 202023) (lf 202023)))) (node (node (node (lf 51726981) (lf 199017) (lf 8175028698899494) (lf 51726981)) (node (lf 12804953031818) (lf 7471888054907920) (lf 12804953031818) (lf 12804953031818)) (node (lf 5840189336398889988) (lf 27400366126) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65919723) (lf 6626087655197704) (lf 65919723) (lf 65919723))) (node (node (lf 10611335695) (lf 14182424550424) (lf 6697973865543730) (lf 10611335695)) (node (lf 32664022707) (lf 7190139271932952) (lf 32664022707) (lf 32664022707)) (node (lf 31864494789) (lf 8457467897872438) (lf 31864494789) (lf 31864494789)) (node (lf 63296209) (lf 27960297484) (lf 63296209) (lf 63296209))) (node (node (lf 14955029) (lf 24470383668) (lf 14955029) (lf 14955029)) (node (lf 8739122729) (lf 17475986548766) (lf 8739122729) (lf 8739122729)) (node (lf 23517920267286) (lf 29985148936) (lf 23517920267286) (lf 23517920267286)) (node (lf 17557083503806) (lf 6626363338413070) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 5263725831013024772) (lf 34142485628) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50690747) (lf 13216720650280) (lf 50690747) (lf 50690747)) (node (lf 124579) (lf 15349186064434) (lf 124579) (lf 124579)) (node (lf 220463) (lf 6907566392101924) (lf 220463) (lf 220463)))) (node (node (node (lf 70153) (lf 199029) (lf 8316453383075878) (lf 70153)) (node (lf 10562741395018788) (lf 8951418400057360) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 54366919) (lf 17480549957678) (lf 54366919) (lf 54366919)) (node (lf 6561189211801688108) (lf 8175024672367624) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 14177456166022) (lf 13216058474526) (lf 8600953629495346) (lf 14177456166022)) (node (lf 15717393957) (lf 7191376222523416) (lf 15717393957) (lf 15717393957)) (node (lf 28105870991) (lf 8950049647657018) (lf 28105870991) (lf 28105870991)) (node (lf 64342741) (lf 16790399767564) (lf 64342741) (lf 64342741))) (node (node (lf 14868143220872) (lf 14182432414774) (lf 14868143220872) (lf 14868143220872)) (node (lf 50688681) (lf 8950045889560606) (lf 50688681) (lf 50688681)) (node (lf 56994505) (lf 29985152014) (lf 56994505) (lf 56994505)) (node (lf 206083) (lf 14319995095054) (lf 206083) (lf 206083))) (node (node (lf 31052354215) (lf 6555170228419600) (lf 31052354215) (lf 31052354215)) (node (lf 8471211551) (lf 23117978668) (lf 8471211551) (lf 8471211551)) (node (lf 61196997) (lf 16385215355964) (lf 61196997) (lf 61196997)) (node (lf 201017) (lf 6486178557617188) (lf 201017) (lf 201017))))) (node (node (node (node (lf 83589) (lf 213321) (lf 8316453114640420) (lf 83589)) (node (lf 22726658697) (lf 8456088408053776) (lf 22726658697) (lf 22726658697)) (node (lf 13219823971486) (lf 6768204365984812) (lf 13219823971486) (lf 13219823971486)) (node (lf 64868007) (lf 6624438387743752) (lf 64868007) (lf 64868007))) (node (node (lf 27022144137) (lf 26210229264) (lf 14317586506794) (lf 27022144137)) (node (lf 14914706959) (lf 6555858496933912) (lf 14914706959) (lf 14914706959)) (node (lf 29178038921) (lf 17479744648244) (lf 29178038921) (lf 29178038921)) (node (lf 6597710796861000750) (lf 15970871595016) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 11422411283) (lf 23128202284) (lf 8175856285416508) (lf 11422411283)) (node (lf 15986353703) (lf 7259546749259806) (lf 15986353703) (lf 15986353703)) (node (lf 16520780028104) (lf 8951424842508352) (lf 16520780028104) (lf 16520780028104)) (node (lf 33081643192) (lf 16792815695884) (lf 33081643192) (lf 33081643192))) (node (node (lf 16530959) (lf 14182435036224) (lf 16530959) (lf 16530959)) (node (lf 25684698779) (lf 8456091629279272) (lf 25684698779) (lf 25684698779)) (node (lf 128715) (lf 28374550564) (lf 128715) (lf 128715)) (node (lf 220441) (lf 8314939138657300) (lf 220441) (lf 220441)))) (node (node (node (lf 18092549) (lf 218453) (lf 8601226628356132) (lf 18092549)) (node (lf 8175441434724488) (lf 19359885328) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 25954187961) (lf 7473128763594796) (lf 25954187961) (lf 25954187961)) (node (lf 61197001) (lf 6485212726839304) (lf 61197001) (lf 61197001))) (node (node (lf 13904191757451) (lf 13422886408216) (lf 14319197125674) (lf 13904191757451)) (node (lf 32262674600) (lf 13764315339800) (lf 32262674600) (lf 32262674600)) (node (lf 61710027) (lf 28486707252) (lf 61710027) (lf 61710027)) (node (lf 29679213) (lf 12939141589004) (lf 29679213) (lf 29679213))) (node (node (lf 40185491) (lf 17480964701228) (lf 8601229849581628) (lf 40185491)) (node (lf 33199842983) (lf 12528165346334) (lf 33199842983) (lf 33199842983)) (node (lf 29181184661) (lf 16521161138260) (lf 29181184661) (lf 29181184661)) (node (lf 32828013) (lf 6907426000357390) (lf 32828013) (lf 32828013))) (node (node (lf 18979) (lf 17482178690124) (lf 18979) (lf 18979)) (node (lf 16793237045) (lf 6556822717099048) (lf 16793237045) (lf 16793237045)) (node (lf 120549) (lf 14524550246442) (lf 120549) (lf 120549)) (node (lf 197931) (lf 14318922922004) (lf 197931) (lf 197931)))) (node (node (node (lf 10228231) (lf 207209) (lf 6627328632320038) (lf 10228231)) (node (lf 16105366963338) (lf 7050087903559696) (lf 16105366963338) (lf 16105366963338)) (node (lf 27567426181) (lf 12806265531438) (lf 27567426181) (lf 27567426181)) (node (lf 62772939) (lf 8174200038640648) (lf 62772939) (lf 62772939))) (node (node (lf 21378702987) (lf 26212366360) (lf 8597929972496434) (lf 21378702987)) (node (lf 16655125669538) (lf 7049676660438040) (lf 16655125669538) (lf 16655125669538)) (node (lf 15146256012484) (lf 7473130105772086) (lf 15146256012484) (lf 15146256012484)) (node (lf 64875251) (lf 16789594458124) (lf 64875251) (lf 64875251))) (node (node (lf 20574972553) (lf 27431573556) (lf 20574972553) (lf 20574972553)) (node (lf 8739121689) (lf 12528183700510) (lf 8739121689) (lf 8739121689)) (node (lf 126681) (lf 29973563404) (lf 126681) (lf 126681)) (node (lf 65149) (lf 14317579166734) (lf 65149) (lf 65149))) (node (node (lf 11842341913732) (lf 10464699887632) (lf 11842341913732) (lf 11842341913732)) (node (lf 97855) (lf 8458290652551208) (lf 97855) (lf 97855)) (node (lf 28627557) (lf 16795918985266) (lf 28627557) (lf 28627557)) (node (lf 211253) (lf 8385310030842916) (lf 211253) (lf 211253)))) (node (node (node (lf 9808654857) (lf 203659) (lf 14319196077094) (lf 9808654857)) (node (lf 31855040165) (lf 5921852599843864) (lf 31855040165) (lf 31855040165)) (node (lf 54365831) (lf 16520352668718) (lf 54365831) (lf 54365831)) (node (lf 32408718029) (lf 6908799584595976) (lf 32408718029) (lf 32408718029))) (node (node (lf 4464137) (lf 16518888349726) (lf 14318932359224) (lf 4464137)) (node (lf 15719494197) (lf 8950594840072216) (lf 15719494197) (lf 15719494197)) (node (lf 32132402831) (lf 14043770296378) (lf 32132402831) (lf 32132402831)) (node (lf 130807) (lf 27963974668) (lf 130807) (lf 130807))) (node (node (lf 79499) (lf 26220230710) (lf 79499) (lf 79499)) (node (lf 95803) (lf 8458289310373918) (lf 95803) (lf 95803)) (node (lf 56988313) (lf 14526155098132) (lf 56988313) (lf 56988313)) (node (lf 222127) (lf 16383190031374) (lf 222127) (lf 222127))) (node (node (lf 15828072088710) (lf 10877037198352) (lf 15828072088710) (lf 15828072088710)) (node (lf 17062196767) (lf 13217241786412) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 16795923703876) (lf 62245541) (lf 62245541)) (node (lf 212283) (lf 14317584933924) (lf 212283) (lf 212283))))) (node (node (node (node (lf 83591) (lf 212301) (lf 8175853064191012) (lf 83591)) (node (lf 24874667657) (lf 13213483686928) (lf 24874667657) (lf 24874667657)) (node (lf 17480567057566) (lf 7050091661656108) (lf 17480567057566) (lf 17480567057566)) (node (lf 12674084653025352) (lf 5850794512885768) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 7048439726935172) (lf 13424763366416) (lf 6627329169190954) (lf 7048439726935172)) (node (lf 5444222897720151054) (lf 11565305712664) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 31327621769) (lf 14594320924724) (lf 31327621769) (lf 31327621769)) (node (lf 32409243343) (lf 8319473013542920) (lf 32409243343) (lf 32409243343))) (node (node (lf 9716666117399556) (lf 12804950881324) (lf 8176268602279996) (lf 9716666117399556)) (node (lf 5588619561984085014) (lf 11840968480798) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 16520779501712) (lf 8458294947518536) (lf 16520779501712) (lf 16520779501712)) (node (lf 32810053816) (lf 16248963387404) (lf 32810053816) (lf 32810053816))) (node (node (lf 15277104901262) (lf 16518897262656) (lf 15277104901262) (lf 15277104901262)) (node (lf 33737762475) (lf 12529507523624) (lf 33737762475) (lf 33737762475)) (node (lf 58043085) (lf 16247770109988) (lf 58043085) (lf 58043085)) (node (lf 198949) (lf 8596688995374100) (lf 198949) (lf 198949)))) (node (node (node (lf 9710085) (lf 210267) (lf 6696735304340518) (lf 9710085)) (node (lf 14373640747) (lf 7190138198191120) (lf 14373640747) (lf 14373640747)) (node (lf 25953925304) (lf 14179330202668) (lf 25953925304) (lf 25953925304)) (node (lf 32407655081) (lf 14315698538504) (lf 32407655081) (lf 32407655081))) (node (node (lf 9432437527680004) (lf 21917362200) (lf 8390121199556650) (lf 9432437527680004)) (node (lf 16518489395344) (lf 12527360043032) (lf 16518489395344) (lf 16518489395344)) (node (lf 14649955909) (lf 34124396596) (lf 14649955909) (lf 14649955909)) (node (lf 32409246417) (lf 16787446966284) (lf 32409246417) (lf 32409246417))) (node (node (lf 41758355) (lf 26221245486) (lf 8600955240108094) (lf 41758355)) (node (lf 8668436978558102) (lf 21238930462) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 32939281045) (lf 14521856968712) (lf 32939281045) (lf 32939281045)) (node (lf 13378667733375036) (lf 5992769758186510) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 84643) (lf 16521171361876) (lf 84643) (lf 84643)) (node (lf 16794286637) (lf 6768203829113896) (lf 16794286637) (lf 16794286637)) (node (lf 120551) (lf 28374553642) (lf 120551) (lf 120551)) (node (lf 208171) (lf 16245752649748) (lf 208171) (lf 208171)))) (node (node (node (lf 43848327) (lf 203117) (lf 8175441015762982) (lf 43848327)) (node (lf 14641550885) (lf 13213499424784) (lf 14641550885) (lf 14641550885)) (node (lf 28642216581) (lf 13219120837678) (lf 28642216581) (lf 28642216581)) (node (lf 8812479994762410) (lf 6626362533106696) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27824824975) (lf 11841668929566) (lf 8316592432643122) (lf 27824824975)) (node (lf 8202250803) (lf 8949632767390744) (lf 8202250803) (lf 8202250803)) (node (lf 16247379040964) (lf 8953347645694006) (lf 16247379040964) (lf 16247379040964)) (node (lf 65922739) (lf 12254897001484) (lf 65922739) (lf 65922739))) (node (node (lf 29165431433) (lf 32263430196) (lf 29165431433) (lf 29165431433)) (node (lf 10981448363298840) (lf 12803061609502) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 108183) (lf 28369254412) (lf 108183) (lf 108183)) (node (lf 64113) (lf 6697694155796494) (lf 64113) (lf 64113))) (node (node (lf 15691169481860) (lf 6765864145661968) (lf 15691169481860) (lf 15691169481860)) (node (lf 17062723131) (lf 23099104300) (lf 17062723131) (lf 17062723131)) (node (lf 30726757) (lf 27965564472) (lf 30726757) (lf 30726757)) (node (lf 219445) (lf 6626366291203108) (lf 219445) (lf 219445)))) (node (node (node (lf 4758337233296296964) (lf 211325) (lf 8176265649489958) (lf 4758337233296296964)) (node (lf 62225069) (lf 6414433812757528) (lf 62225069) (lf 62225069)) (node (lf 22553966185540) (lf 17483234322478) (lf 22553966185540) (lf 22553966185540)) (node (lf 16524545476812) (lf 6697968228399112) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 54862479) (lf 11842341328936) (lf 8597930777802808) (lf 54862479)) (node (lf 8201194005) (lf 8458425944022040) (lf 8201194005) (lf 8201194005)) (node (lf 8389164252630158) (lf 7191381591232576) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64874167) (lf 13081412923404) (lf 64874167) (lf 64874167))) (node (node (lf 49102491) (lf 13426116558906) (lf 49102491) (lf 49102491)) (node (lf 8471209515) (lf 8458839066191902) (lf 8471209515) (lf 8471209515)) (node (lf 114397) (lf 14522669618212) (lf 114397) (lf 114397)) (node (lf 208137) (lf 6274108103346196) (lf 208137) (lf 208137))) (node (node (lf 7661178405) (lf 11564213096464) (lf 7661178405) (lf 7661178405)) (node (lf 17062190623) (lf 14591636564012) (lf 17062190623) (lf 17062190623)) (node (lf 8601235784829092) (lf 32002383982) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 203069) (lf 8597240898675748) (lf 203069) (lf 203069)))))) (node (node (node (node (node (lf 5637) (lf 198981) (lf 8316178236731428) (lf 5637)) (node (lf 14103629321) (lf 8455813530144784) (lf 14103629321) (lf 14103629321)) (node (lf 25954184863) (lf 7049404466883628) (lf 25954184863) (lf 25954184863)) (node (lf 62771943) (lf 12662652016648) (lf 62771943) (lf 62771943))) (node (node (lf 27017941639) (lf 221565) (lf 8319477040074790) (lf 27017941639)) (node (lf 14910510631) (lf 8455127409114136) (lf 14910510631) (lf 14910510631)) (node (lf 31327621831) (lf 14043220831284) (lf 31327621831) (lf 31327621831)) (node (lf 16524543891628) (lf 8386818101245960) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 39660179) (lf 13216730873896) (lf 8176268065409080) (lf 39660179)) (node (lf 5552520258781471764) (lf 17475181279256) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32401366729) (lf 8458293873776704) (lf 32401366729) (lf 32401366729)) (node (lf 64875193) (lf 16792278822924) (lf 64875193) (lf 64875193))) (node (node (lf 49362068) (lf 17479754382394) (lf 49362068) (lf 49362068)) (node (lf 33738816187) (lf 11842310658088) (lf 33738816187) (lf 33738816187)) (node (lf 114387) (lf 15349182394404) (lf 114387) (lf 114387)) (node (lf 208141) (lf 8314801699702804) (lf 208141) (lf 208141)))) (node (node (node (lf 83603) (lf 216399) (lf 8598477849266212) (lf 83603)) (node (lf 61166245) (lf 17474107497488) (lf 61166245) (lf 61166245)) (node (lf 17071673) (lf 13217257521196) (lf 17071673) (lf 17071673)) (node (lf 12674084652486696) (lf 14313551046664) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 11278859) (lf 14590444349456) (lf 8597654020845610) (lf 11278859)) (node (lf 63275693) (lf 6556133374842904) (lf 63275693) (lf 63275693)) (node (lf 8177645701663880) (lf 14595931543604) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17487022118118) (lf 27954519052) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 55915157) (lf 14044990838828) (lf 16245763135548) (lf 55915157)) (node (lf 25684176551) (lf 7048715393062942) (lf 25684176551) (lf 25684176551)) (node (lf 108179) (lf 14595942033484) (lf 108179) (lf 108179)) (node (lf 66975475) (lf 8313701382760462) (lf 66975475) (lf 66975475))) (node (node (lf 8139281) (lf 14045659568200) (lf 8139281) (lf 8139281)) (node (lf 8809037429298330) (lf 22581107752) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114335) (lf 14523743888422) (lf 114335) (lf 114335)) (node (lf 208165) (lf 8315763772384276) (lf 208165) (lf 208165)))) (node (node (node (lf 51712645) (lf 197987) (lf 6626916315456550) (lf 51712645)) (node (lf 5372024291182003210) (lf 6768200607888400) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 100933) (lf 17477865633836) (lf 100933) (lf 100933)) (node (lf 28628523) (lf 5992768952880136) (lf 28628523) (lf 28628523))) (node (node (lf 9434640309819908) (lf 13216056901656) (lf 8316180115779634) (lf 9434640309819908)) (node (lf 5516420955310679586) (lf 17475181242392) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105348805) (lf 7190830493237302) (lf 28105348805) (lf 28105348805)) (node (lf 32408720081) (lf 12941289080844) (lf 32408720081) (lf 32408720081))) (node (node (lf 6414433838244998) (lf 42793006) (lf 16799282292844) (lf 6414433838244998)) (node (lf 8739122741) (lf 14177439082526) (lf 8739122741) (lf 8739122741)) (node (lf 60999) (lf 15349711927304) (lf 60999) (lf 60999)) (node (lf 34290392767) (lf 8314938333350926) (lf 34290392767) (lf 34290392767))) (node (node (lf 7125357093) (lf 17487002139760) (lf 7125357093) (lf 7125357093)) (node (lf 11126790997698604) (lf 7190828614189096) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 120515) (lf 16383600024618) (lf 120515) (lf 120515)) (node (lf 215343) (lf 6485353923890212) (lf 215343) (lf 215343)))) (node (node (node (lf 43855495) (lf 203119) (lf 6909078489036838) (lf 43855495)) (node (lf 14645746213) (lf 14175572106256) (lf 14645746213) (lf 14645746213)) (node (lf 8036632797480068) (lf 14182002491438) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 15195216429) (lf 6626912288924680) (lf 15195216429) (lf 15195216429))) (node (node (lf 14175577117830) (lf 12528863702046) (lf 16245760514098) (lf 14175577117830)) (node (lf 8201201173) (lf 8457463871340568) (lf 8201201173) (lf 8201201173)) (node (lf 22967089925134) (lf 7472306008916026) (lf 22967089925134) (lf 22967089925134)) (node (lf 13096641922902068) (lf 15965762901004) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14868143221908) (lf 12806293058614) (lf 14868143221908) (lf 14868143221908)) (node (lf 48590505) (lf 7472302250819614) (lf 48590505) (lf 48590505)) (node (lf 102039) (lf 31730751500) (lf 102039) (lf 102039)) (node (lf 201607) (lf 8175712672446478) (lf 201607) (lf 201607))) (node (node (lf 5299825134215644166) (lf 5921851526102032) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062723119) (lf 14041878649900) (lf 17062723119) (lf 17062723119)) (node (lf 26511909) (lf 15972898492476) (lf 26511909) (lf 26511909)) (node (lf 217399) (lf 8315216164049956) (lf 217399) (lf 217399))))) (node (node (node (node (lf 69253) (lf 206149) (lf 6909078220601380) (lf 69253)) (node (lf 14107824649) (lf 6556132301101072) (lf 14107824649) (lf 14107824649)) (node (lf 34275686071) (lf 8456779360922668) (lf 34275686071) (lf 34275686071)) (node (lf 64872167) (lf 16236078438408) (lf 64872167) (lf 64872167))) (node (node (lf 22722978441) (lf 13420736819216) (lf 6486179362923562) (lf 22722978441)) (node (lf 8468057615) (lf 11565285265432) (lf 8468057615) (lf 8468057615)) (node (lf 31327621829) (lf 14043757704244) (lf 31327621829) (lf 31327621829)) (node (lf 15195741743) (lf 8598061774306312) (lf 15195741743) (lf 15195741743))) (node (node (lf 47003283) (lf 22591371304) (lf 8389848200695864) (lf 47003283)) (node (lf 7664854567) (lf 6555859302240286) (lf 7664854567) (lf 7664854567)) (node (lf 28105347729) (lf 8951012525644864) (lf 28105347729) (lf 28105347729)) (node (lf 64336569) (lf 15968178829324) (lf 64336569) (lf 64336569))) (node (node (lf 29577262228) (lf 14044585826368) (lf 29577262228) (lf 29577262228)) (node (lf 25416259227) (lf 6767241756432424) (lf 25416259227) (lf 25416259227)) (node (lf 108235) (lf 15349987703844) (lf 108235) (lf 108235)) (node (lf 205077) (lf 6626089265810452) (lf 205077) (lf 205077)))) (node (node (node (lf 3412485) (lf 212309) (lf 8319476771639332) (lf 3412485)) (node (lf 48583305) (lf 14175560034320) (lf 48583305) (lf 48583305)) (node (lf 17070649) (lf 13767013339180) (lf 17070649) (lf 17070649)) (node (lf 61197993) (lf 5851894024521736) (lf 61197993) (lf 61197993))) (node (node (lf 53288587) (lf 26210269200) (lf 8175716430542890) (lf 53288587)) (node (lf 63263377) (lf 8948670694709272) (lf 63263377) (lf 63263377)) (node (lf 54368971) (lf 16520352668724) (lf 54368971) (lf 54368971)) (node (lf 17486886587598) (lf 11702186289164) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 77335) (lf 23128242220) (lf 8389848737566780) (lf 77335)) (node (lf 25683650215) (lf 11840988928030) (lf 25683650215) (lf 25683650215)) (node (lf 23376052127764) (lf 17482160601164) (lf 23376052127764) (lf 23376052127764)) (node (lf 65918651) (lf 6485213532145678) (lf 65918651) (lf 65918651))) (node (node (lf 12817) (lf 16520097620044) (lf 12817) (lf 12817)) (node (lf 8740173357) (lf 16515252381736) (lf 8740173357) (lf 8740173357)) (node (lf 58983) (lf 29985164326) (lf 58983) (lf 58983)) (node (lf 207143) (lf 14318386049044) (lf 207143) (lf 207143)))) (node (node (node (lf 13491068014725) (lf 201065) (lf 8315766188303398) (lf 13491068014725)) (node (lf 16105367230114) (lf 8457050480735248) (lf 16105367230114) (lf 16105367230114)) (node (lf 5840189336935760900) (lf 32241641518) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62248651) (lf 6696456399899656) (lf 62248651) (lf 62248651))) (node (node (lf 10615529999) (lf 16514591809560) (lf 14318930786354) (lf 10615529999)) (node (lf 32662972051) (lf 8456776676568088) (lf 32662972051) (lf 32662972051)) (node (lf 31867642573) (lf 13218599698486) (lf 31867642573) (lf 31867642573)) (node (lf 16593399697616) (lf 15964957591564) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 7656974857) (lf 25007256628) (lf 7656974857) (lf 7656974857)) (node (lf 8739122713) (lf 6556821374921758) (lf 8739122713) (lf 8739122713)) (node (lf 111315) (lf 15972884860936) (lf 111315) (lf 111315)) (node (lf 17556546632894) (lf 14316505420814) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 5263726380768838660) (lf 5569595485728784) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 49641133) (lf 8950047231737896) (lf 49641133) (lf 49641133)) (node (lf 100003) (lf 14525357653042) (lf 100003) (lf 100003)) (node (lf 197939) (lf 14315974315044) (lf 197939) (lf 197939)))) (node (node (node (lf 5509489161) (lf 200053) (lf 8386822127777830) (lf 5509489161)) (node (lf 45438629) (lf 16512034332688) (lf 45438629) (lf 45438629)) (node (lf 60658375) (lf 14595931543598) (lf 60658375) (lf 60658375)) (node (lf 6561611424266754092) (lf 8315762161771528) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 74257) (lf 13426109218846) (lf 8601228507404338) (lf 74257)) (node (lf 15717393941) (lf 7472851201331224) (lf 15717393941) (lf 15717393941)) (node (lf 32132931215) (lf 13768892387386) (lf 32132931215) (lf 32132931215)) (node (lf 32946899156) (lf 12668289180684) (lf 32946899156) (lf 32946899156))) (node (node (lf 15482395) (lf 16517144830006) (lf 15482395) (lf 15482395)) (node (lf 50688665) (lf 7191377027829790) (lf 50688665) (lf 50688665)) (node (lf 111317) (lf 14521860114452) (lf 111317) (lf 111317)) (node (lf 207763) (lf 8387368662370318) (lf 207763) (lf 207763))) (node (node (lf 31052353159) (lf 6766276462525456) (lf 31052353159) (lf 31052353159)) (node (lf 17062196791) (lf 17477865593900) (lf 17062196791) (lf 17062196791)) (node (lf 61196965) (lf 15972899016766) (lf 61196965) (lf 61196965)) (node (lf 205113) (lf 6626916047021092) (lf 205113) (lf 205113))))) (node (node (node (node (lf 99973) (lf 214345) (lf 8386821859342372) (lf 99973)) (node (lf 48583335) (lf 11839109879824) (lf 48583335) (lf 48583335)) (node (lf 17480567059638) (lf 8457054238831660) (lf 17480567059638) (lf 17480567059638)) (node (lf 60657319) (lf 14312745737224) (lf 60657319) (lf 60657319))) (node (node (lf 5921439234722948) (lf 21915265040) (lf 8315766725174314) (lf 5921439234722948)) (node (lf 10629947297647630) (lf 6766964731039768) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 31325522569) (lf 13769684058164) (lf 31325522569) (lf 31325522569)) (node (lf 34288819947) (lf 16245749504008) (lf 34288819947) (lf 34288819947))) (node (node (lf 11422413333) (lf 26217569324) (lf 8316593774820412) (lf 11422413333)) (node (lf 5586648824694721558) (lf 8455815409192990) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 14390073069712) (lf 16518476783680) (lf 14390073069712) (lf 14390073069712)) (node (lf 33081635000) (lf 16243326221324) (lf 33081635000) (lf 33081635000))) (node (node (lf 10066995192540174) (lf 14594341644352) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 25684694683) (lf 11842331105320) (lf 25684694683) (lf 25684694683)) (node (lf 104091) (lf 29985163300) (lf 104091) (lf 104091)) (node (lf 213279) (lf 8596414117465108) (lf 213279) (lf 213279)))) (node (node (node (lf 5511685) (lf 221525) (lf 6274522836128806) (lf 5511685)) (node (lf 87595) (lf 17474107500560) (lf 87595) (lf 87595)) (node (lf 50691773) (lf 8458291189422124) (lf 50691773) (lf 50691773)) (node (lf 61196969) (lf 6625950216243208) (lf 61196969) (lf 61196969))) (node (node (lf 10339228171) (lf 11841667356696) (lf 8316591358901290) (lf 10339228171)) (node (lf 32257429648) (lf 16513104895000) (lf 32257429648) (lf 32257429648)) (node (lf 54367883) (lf 17483234322484) (lf 54367883) (lf 54367883)) (node (lf 29679209) (lf 13076581066764) (lf 29679209) (lf 29679209))) (node (node (lf 41759383) (lf 42756142) (lf 14320007678014) (lf 41759383)) (node (lf 25683644055) (lf 12803044301854) (lf 25683644055) (lf 25683644055)) (node (lf 32940337813) (lf 17483234342996) (lf 32940337813) (lf 32940337813)) (node (lf 32827965) (lf 14315700111374) (lf 32827965) (lf 32827965))) (node (node (lf 20003) (lf 14596229081166) (lf 20003) (lf 20003)) (node (lf 16793237037) (lf 6767928951204904) (lf 16793237037) (lf 16793237037)) (node (lf 124645) (lf 14525087119402) (lf 124645) (lf 124645)) (node (lf 199979) (lf 8597925945964564) (lf 199979) (lf 199979)))) (node (node (node (lf 10231303) (lf 209257) (lf 6697697377021990) (lf 10231303)) (node (lf 88621) (lf 7261194137665552) (lf 88621) (lf 88621)) (node (lf 30791799493) (lf 13218583964718) (lf 30791799493) (lf 30791799493)) (node (lf 62772907) (lf 8314937528044552) (lf 62772907) (lf 62772907))) (node (node (lf 27821153931) (lf 17476664491032) (lf 6909217538604082) (lf 27821153931)) (node (lf 16654588003474) (lf 7190414149841944) (lf 16654588003474) (lf 16654588003474)) (node (lf 16245767640260) (lf 8458292531599414) (lf 16245767640260) (lf 16245767640260)) (node (lf 65923827) (lf 12666678561804) (lf 65923827) (lf 65923827))) (node (node (lf 24870465173) (lf 27691621428) (lf 24870465173) (lf 24870465173)) (node (lf 7664325145) (lf 8949358694788126) (lf 7664325145) (lf 7664325145)) (node (lf 111255) (lf 28363475980) (lf 111255) (lf 111255)) (node (lf 33356353) (lf 8386131711779854) (lf 33356353) (lf 33356353))) (node (node (lf 15691170269858) (lf 10464701460496) (lf 15691170269858) (lf 15691170269858)) (node (lf 8740697655) (lf 16515255558184) (lf 8740697655) (lf 8740697655)) (node (lf 30724709) (lf 16797529598002) (lf 30724709) (lf 30724709)) (node (lf 212277) (lf 8596416264948772) (lf 212277) (lf 212277)))) (node (node (node (lf 4757210232804084740) (lf 215971) (lf 8175853332626470) (lf 4757210232804084740)) (node (lf 31859235499) (lf 6062590089247768) (lf 31859235499) (lf 31859235499)) (node (lf 8106588688450694) (lf 27681397806) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32408717997) (lf 14318382903304) (lf 32408717997) (lf 32408717997))) (node (node (lf 4463113) (lf 21918971934) (lf 8175718309591096) (lf 4463113)) (node (lf 7664323093) (lf 7473126079240216) (lf 7664323093) (lf 7664323093)) (node (lf 8389164252632262) (lf 16517671477306) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 126695) (lf 16241715602444) (lf 126695) (lf 126695))) (node (node (lf 95899) (lf 17479217511478) (lf 95899) (lf 95899)) (node (lf 8471737907) (lf 14040012199966) (lf 8471737907) (lf 8471737907)) (node (lf 111257) (lf 16247765915668) (lf 111257) (lf 111257)) (node (lf 198921) (lf 8389842563551246) (lf 198921) (lf 198921))) (node (node (lf 8104935117636742) (lf 8947707548285968) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8470158879) (lf 13766999697452) (lf 8470158879) (lf 8470158879)) (node (lf 64342725) (lf 31193931880) (lf 64342725) (lf 64342725)) (node (lf 215355) (lf 8175028430464036) (lf 215355) (lf 215355))))) (node (node (node (node (lf 99975) (lf 216397) (lf 8316590553594916) (lf 99975)) (node (lf 31321313959) (lf 13763241597968) (lf 31321313959) (lf 31321313959)) (node (lf 17480431529118) (lf 7190829151060012) (lf 17480431529118) (lf 17480431529118)) (node (lf 12674084653025320) (lf 5991532002289672) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 7048439728771718) (lf 13425300239376) (lf 6908804147998762) (lf 7048439728771718)) (node (lf 50682537) (lf 8948395816800280) (lf 50682537) (lf 50682537)) (node (lf 8177645701663940) (lf 16518473613364) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288819919) (lf 8389841758244872) (lf 34288819919) (lf 34288819919))) (node (node (lf 40184467) (lf 13217267744812) (lf 8317006091683900) (lf 40184467)) (node (lf 25684176563) (lf 11840970053662) (lf 25684176563) (lf 25684176563)) (node (lf 43603) (lf 14045649344584) (lf 43603) (lf 43603)) (node (lf 128635) (lf 16386939738124) (lf 128635) (lf 128635))) (node (node (lf 15281266963606) (lf 25812596800) (lf 15281266963606) (lf 15281266963606)) (node (lf 6697975103968410) (lf 12804386479144) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113365) (lf 16385209064484) (lf 113365) (lf 113365)) (node (lf 199973) (lf 6486176410133524) (lf 199973) (lf 199973)))) (node (node (node (lf 18098693) (lf 212315) (lf 6907841538446374) (lf 18098693)) (node (lf 5370334616419582986) (lf 7471613176998928) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 35395) (lf 8458840945240108) (lf 35395) (lf 35395)) (node (lf 61182633) (lf 8174062599686152) (lf 61182633) (lf 61182633))) (node (node (lf 9434636550935556) (lf 26212329496) (lf 8601227433662506) (lf 9434636550935556)) (node (lf 7933291059) (lf 12802238998552) (lf 7933291059) (lf 7933291059)) (node (lf 14649952781) (lf 6768205708162102) (lf 14649952781) (lf 14649952781)) (node (lf 63299309) (lf 11429454825484) (lf 63299309) (lf 63299309))) (node (node (lf 48049811) (lf 25812566062) (lf 16245765232708) (lf 48049811)) (node (lf 8668024526163094) (lf 17475986545694) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8600134121530564) (lf 15346490689544) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 130687) (lf 6274244736994318) (lf 130687) (lf 130687))) (node (node (lf 85667) (lf 16521179750484) (lf 85667) (lf 85667)) (node (lf 16793233965) (lf 7049678807921704) (lf 16793233965) (lf 16793233965)) (node (lf 124647) (lf 29985166378) (lf 124647) (lf 124647)) (node (lf 215341) (lf 16795508467732) (lf 215341) (lf 215341)))) (node (node (node (lf 52236935) (lf 207213) (lf 8316178505166886) (lf 52236935)) (node (lf 8199099917) (lf 8950044010512400) (lf 8199099917) (lf 8199099917)) (node (lf 8036632798268098) (lf 16517668303918) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 121453) (lf 14316503847944) (lf 121453) (lf 121453))) (node (node (lf 27824823947) (lf 13423424854046) (lf 8598067411450930) (lf 27824823947)) (node (lf 7664330277) (lf 7050088977301528) (lf 7664330277) (lf 7664330277)) (node (lf 106063) (lf 17479207811126) (lf 106063) (lf 106063)) (node (lf 8813030826419378) (lf 12667215434764) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 29173822101) (lf 42793012) (lf 29173822101) (lf 29173822101)) (node (lf 10981929802289176) (lf 8949633572697118) (lf 10981929802289176) (lf 10981929802289176)) (node (lf 114375) (lf 29979867148) (lf 114375) (lf 114375)) (node (lf 64065) (lf 14318384476174) (lf 64065) (lf 64065))) (node (node (lf 85543) (lf 7469551592681488) (lf 85543) (lf 85543)) (node (lf 8740695599) (lf 12530044394540) (lf 8740695599) (lf 8740695599)) (node (lf 28625477) (lf 28374560824) (lf 28625477) (lf 28625477)) (node (lf 220469) (lf 6696735035905060) (lf 220469) (lf 220469)))) (node (node (node (lf 4758337233298133510) (lf 212349) (lf 8598478117701670) (lf 4758337233298133510)) (node (lf 31859235493) (lf 6555171302161432) (lf 31859235493) (lf 31859235493)) (node (lf 22549804648456) (lf 32244817966) (lf 22549804648456) (lf 22549804648456)) (node (lf 16524545476780) (lf 6909074462504968) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 54862473) (lf 13423427475496) (lf 14319200795704) (lf 54862473)) (node (lf 15719492133) (lf 8458838260885528) (lf 15719492133) (lf 15719492133)) (node (lf 8389164117101710) (lf 8458018995867712) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66973415) (lf 13493731356684) (lf 66973415) (lf 66973415))) (node (node (lf 49100435) (lf 14182433463354) (lf 49100435) (lf 49100435)) (node (lf 5660817894048293914) (lf 14589768017950) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113363) (lf 15347303339044) (lf 113363) (lf 113363)) (node (lf 198925) (lf 6485214337452052) (lf 198925) (lf 198925))) (node (node (lf 5513169417) (lf 6555857423192080) (lf 5513169417) (lf 5513169417)) (node (lf 5730834862954798110) (lf 16515789252652) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 118375) (lf 10188741416968) (lf 118375) (lf 118375)) (node (lf 205117) (lf 6627328363884580) (lf 205117) (lf 205117)))))) (node (node (node (node (node (lf 5639) (lf 200005) (lf 8386546981433380) (lf 5639)) (node (lf 7661177353) (lf 11564231970832) (lf 7661177353) (lf 7661177353)) (node (lf 34276212407) (lf 7190141956287532) (lf 34276212407) (lf 34276212407)) (node (lf 64869095) (lf 12937530972168) (lf 64869095) (lf 64869095))) (node (node (lf 20573393541) (lf 211867) (lf 8389845784776742) (lf 20573393541)) (node (lf 8468059663) (lf 10878110940184) (lf 8468059663) (lf 8468059663)) (node (lf 28104298121) (lf 16517131430964) (lf 28104298121) (lf 28104298121)) (node (lf 122479) (lf 8597924335351816) (lf 122479) (lf 122479))) (node (node (lf 40708755) (lf 14182428744744) (lf 8317005554812984) (lf 40708755)) (node (lf 5552520258781464596) (lf 6063278089326622) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 28105872017) (lf 14044575602752) (lf 28105872017) (lf 28105872017)) (node (lf 64869049) (lf 13081949796364) (lf 64869049) (lf 64869049))) (node (node (lf 57750676) (lf 17480968371258) (lf 57750676) (lf 57750676)) (node (lf 25416263339) (lf 11842312230952) (lf 25416263339) (lf 25416263339)) (node (lf 114379) (lf 14525085546532) (lf 114379) (lf 114379)) (node (lf 197903) (lf 8596276678510612) (lf 197903) (lf 197903)))) (node (node (node (lf 99987) (lf 218447) (lf 15970878935076) (lf 99987)) (node (lf 24874666633) (lf 12526286301200) (lf 24874666633) (lf 24874666633)) (node (lf 17071673) (lf 8950047768608812) (lf 17071673) (lf 17071673)) (node (lf 63296231) (lf 8172963088050184) (lf 63296231) (lf 63296231))) (node (node (lf 11279883) (lf 14594739316752) (lf 6697972791801898) (lf 11279883)) (node (lf 63265425) (lf 6767239608948760) (lf 63265425) (lf 63265425)) (node (lf 8177645701662856) (lf 16520084232244) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16524813913294) (lf 16236883745804) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 28628560517) (lf 14182429793324) (lf 16383202090044) (lf 28628560517)) (node (lf 25684176535) (lf 7189452882466846) (lf 25684176535) (lf 25684176535)) (node (lf 109141) (lf 8951426453121100) (lf 109141) (lf 109141)) (node (lf 66975467) (lf 5851894829828110) (lf 66975467) (lf 66975467))) (node (node (lf 15897) (lf 16519560749128) (lf 15897) (lf 15897)) (node (lf 8809174868251802) (lf 17477328722984) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 52837) (lf 14525086070822) (lf 52837) (lf 52837)) (node (lf 197927) (lf 8597238751192084) (lf 197927) (lf 197927)))) (node (node (node (lf 43330181) (lf 200035) (lf 6697285060158502) (lf 43330181)) (node (lf 25144153739) (lf 7049675586696208) (lf 25144153739) (lf 25144153739)) (node (lf 11428729413) (lf 24441808942) (lf 11428729413) (lf 11428729413)) (node (lf 29152811) (lf 6274243931687944) (lf 29152811) (lf 29152811))) (node (node (lf 73231) (lf 13426107645976) (lf 8386548860481586) (lf 73231)) (node (lf 5516420680164066322) (lf 6556820569615384) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31864494795) (lf 7261199237939254) (lf 31864494795) (lf 31864494795)) (node (lf 63298281) (lf 13078728558604) (lf 63298281) (lf 63298281))) (node (node (lf 78361) (lf 51181614) (lf 78361) (lf 78361)) (node (lf 7664855593) (lf 16513910204446) (lf 7664855593) (lf 7664855593)) (node (lf 36375) (lf 15349980363784) (lf 36375) (lf 36375)) (node (lf 17557085609182) (lf 8385307078052878) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 5262036981152760836) (lf 17487010528368) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 11126791401138220) (lf 7472303592996904) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 120483) (lf 16795916888106) (lf 120483) (lf 120483)) (node (lf 216367) (lf 6626091413294116) (lf 216367) (lf 216367)))) (node (node (node (lf 52252295) (lf 205711) (lf 14318927640614) (lf 52252295)) (node (lf 14641547789) (lf 8458837187143696) (lf 14641547789) (lf 14641547789)) (node (lf 101959) (lf 16518473613358) (lf 101959) (lf 101959)) (node (lf 16805829165) (lf 6697281033626632) (lf 16805829165) (lf 16805829165))) (node (node (lf 14177456430730) (lf 13424767036446) (lf 16383199468594) (lf 14177456430730)) (node (lf 15719492147) (lf 13214573166616) (lf 15719492147) (lf 15719492147)) (node (lf 32132931275) (lf 8457468434743354) (lf 32132931275) (lf 32132931275)) (node (lf 13097123361892404) (lf 16240641856524) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 7612489329617032) (lf 13218609922102) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 48590489) (lf 8457464676646942) (lf 48590489) (lf 48590489)) (node (lf 126615) (lf 31733897228) (lf 126615) (lf 126615)) (node (lf 203659) (lf 8316450161850382) (lf 203659) (lf 203659))) (node (node (lf 5299825683971458054) (lf 6062589015505936) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062723103) (lf 14591636560940) (lf 17062723103) (lf 17062723103)) (node (lf 62247653) (lf 16246165788732) (lf 62247653) (lf 62247653)) (node (lf 219447) (lf 8385584908751908) (lf 219447) (lf 219447))))) (node (node (node (node (lf 71301) (lf 209221) (lf 14318927116324) (lf 71301)) (node (lf 10418427941898248) (lf 6767238535206928) (lf 10418427941898248) (lf 10418427941898248)) (node (lf 34275686047) (lf 12530062748716) (lf 34275686047) (lf 34275686047)) (node (lf 62770887) (lf 5850382196022280) (lf 62770887) (lf 62770887))) (node (node (lf 27017945737) (lf 13421542128656) (lf 6626916852327466) (lf 27017945737)) (node (lf 14914706983) (lf 11565286838296) (lf 14914706983) (lf 14914706983)) (node (lf 28104297097) (lf 16517668303924) (lf 28104297097) (lf 28104297097)) (node (lf 17074789935) (lf 14319993522184) (lf 17074789935) (lf 17074789935))) (node (node (lf 7400970914441363) (lf 17477338463272) (lf 8601229312710712) (lf 7400970914441363)) (node (lf 8470687271) (lf 6766965536346142) (lf 8470687271) (lf 8470687271)) (node (lf 32401365649) (lf 8458843629594688) (lf 32401365649) (lf 32401365649)) (node (lf 61190841) (lf 16243057784844) (lf 61190841) (lf 61190841))) (node (node (lf 57768084) (lf 14044996081728) (lf 57768084) (lf 57768084)) (node (lf 33738290859) (lf 7189454224644136) (lf 33738290859) (lf 33738290859)) (node (lf 128723) (lf 14526159292452) (lf 128723) (lf 128723)) (node (lf 206101) (lf 14315970120724) (lf 206101) (lf 206101)))) (node (node (node (lf 5509637) (lf 214357) (lf 8389845516341284) (lf 5509637)) (node (lf 61174441) (lf 14587878467600) (lf 61174441) (lf 61174441)) (node (lf 33341) (lf 8950597524426796) (lf 33341) (lf 33341)) (node (lf 63296229) (lf 5992631513925640) (lf 63296229) (lf 63296229))) (node (node (lf 44906123) (lf 17480957361168) (lf 8316453919946794) (lf 44906123)) (node (lf 63275665) (lf 20414749720) (lf 63275665) (lf 63275665)) (node (lf 61709003) (lf 27681397812) (lf 61709003) (lf 61709003)) (node (lf 123505) (lf 12251944200204) (lf 123505) (lf 123505))) (node (node (lf 14430743) (lf 26217609260) (lf 8600954971672636) (lf 14430743)) (node (lf 25683650199) (lf 8948671500015646) (lf 25683650199) (lf 25683650199)) (node (lf 23380213670932) (lf 16520355831886) (lf 23380213670932) (lf 23380213670932)) (node (lf 17488499299514) (lf 6625951021549582) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 33305) (lf 16520106008652) (lf 33305) (lf 33305)) (node (lf 16794286651) (lf 22581110824) (lf 16794286651) (lf 16794286651)) (node (lf 6381115388755739682) (lf 15972892725286) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 208167) (lf 8316176089247764) (lf 208167) (lf 208167)))) (node (node (node (lf 69127) (lf 202089) (lf 8386134933005350) (lf 69127)) (node (lf 16103487915146) (lf 12801182561296) (lf 16103487915146) (lf 16103487915146)) (node (lf 28642218693) (lf 32532526) (lf 28642218693) (lf 28642218693)) (node (lf 62248619) (lf 6907562634005512) (lf 62248619) (lf 62248619))) (node (node (lf 10615537167) (lf 16518886776856) (lf 8175717504284722) (lf 10615537167)) (node (lf 32664020627) (lf 12527378394136) (lf 32664020627) (lf 32664020627)) (node (lf 31867640517) (lf 8950049110786102) (lf 31867640517) (lf 31867640517)) (node (lf 124531) (lf 16239836547084) (lf 124531) (lf 124531))) (node (node (lf 14955017) (lf 25812566068) (lf 14955017) (lf 14955017)) (node (lf 7664849433) (lf 6767927609027614) (lf 7664849433) (lf 7664849433)) (node (lf 114393) (lf 29969360908) (lf 114393) (lf 114393)) (node (lf 8989227831901374) (lf 8385581955961870) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 5263726381305709572) (lf 5921439209238544) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 50690733) (lf 7472853348814888) (lf 50690733) (lf 50690733)) (node (lf 8530729332999330) (lf 15349991373874) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 199987) (lf 8174203796737060) (lf 199987) (lf 199987)))) (node (node (node (lf 9804456457) (lf 202101) (lf 8597928361883686) (lf 9804456457)) (node (lf 49633963) (lf 8953342545420304) (lf 49633963) (lf 49633963)) (node (lf 52792967) (lf 16520084232238) (lf 52792967) (lf 52792967)) (node (lf 32408721101) (lf 8597237140579336) (lf 32408721101) (lf 32408721101))) (node (node (lf 2285640201) (lf 14044987168798) (lf 8601365946358834) (lf 2285640201)) (node (lf 8202250789) (lf 8458013627158552) (lf 8202250789) (lf 8202250789)) (node (lf 27836386959) (lf 7473130642643002) (lf 27836386959) (lf 27836386959)) (node (lf 33353271) (lf 12943168136204) (lf 33353271) (lf 33353271))) (node (node (lf 81563) (lf 16518894641206) (lf 81563) (lf 81563)) (node (lf 48583321) (lf 8458014432464926) (lf 48583321) (lf 48583321)) (node (lf 56994457) (lf 15346493835284) (lf 56994457) (lf 56994457)) (node (lf 209815) (lf 15970873167886) (lf 209815) (lf 209815))) (node (node (lf 12529537205382) (lf 7469963909544976) (lf 12529537205382) (lf 12529537205382)) (node (lf 8471207455) (lf 12530044397612) (lf 8471207455) (lf 8471207455)) (node (lf 64346853) (lf 16247776925758) (lf 64346853) (lf 64346853)) (node (lf 207161) (lf 6697284791723044) (lf 207161) (lf 207161))))) (node (node (node (node (lf 71303) (lf 216393) (lf 8597928093448228) (lf 71303)) (node (lf 44387977) (lf 8948669620967440) (lf 44387977) (lf 44387977)) (node (lf 8950050334534814) (lf 12804940657708) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 8671741968485542) (lf 8383657005292552) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7047339141565572) (lf 26210232336) (lf 8386135469876266) (lf 7047339141565572)) (node (lf 10633247847109670) (lf 7470652178059288) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 31329723081) (lf 14044563013684) (lf 31329723081) (lf 31329723081)) (node (lf 32409245391) (lf 16383188458504) (lf 32409245391) (lf 32409245391))) (node (node (lf 9714463336047620) (lf 23128205356) (lf 8386962519522364) (lf 9714463336047620)) (node (lf 5588619561984091174) (lf 11566111019038) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 16520780028048) (lf 8953348987871296) (lf 16520780028048) (lf 16520780028048)) (node (lf 16937801330872) (lf 31729965068) (lf 16937801330872) (lf 16937801330872))) (node (node (lf 25677346447) (lf 14594751899712) (lf 25677346447) (lf 25677346447)) (node (lf 33738815147) (lf 8948672842192936) (lf 33738815147) (lf 33738815147)) (node (lf 128667) (lf 15972892200996) (lf 128667) (lf 128667)) (node (lf 217375) (lf 6485626654315540) (lf 217375) (lf 217375)))) (node (node (node (lf 9705989) (lf 217431) (lf 6485629070234662) (lf 9705989)) (node (lf 7931189803) (lf 6556819495873552) (lf 7931189803) (lf 7931189803)) (node (lf 50691769) (lf 8950872402335788) (lf 50691769) (lf 50691769)) (node (lf 63296201) (lf 6696318960945160) (lf 63296201) (lf 63296201))) (node (node (lf 10346570253) (lf 13423423281176) (lf 14320002435114) (lf 10346570253)) (node (lf 32262674576) (lf 20433624088) (lf 32262674576) (lf 32262674576)) (node (lf 8247326714725514) (lf 32244817972) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29678185) (lf 27956094988) (lf 29678185) (lf 29678185))) (node (node (lf 40185479) (lf 51144750) (lf 15970885750846) (lf 40185479)) (node (lf 6697699689188502) (lf 13215362735134) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 32941386437) (lf 17486992439408) (lf 32941386437) (lf 32941386437)) (node (lf 32823869) (lf 8314800894396430) (lf 32823869) (lf 32823869))) (node (node (lf 22051) (lf 27700033614) (lf 22051) (lf 22051)) (node (lf 8740170285) (lf 12529525877800) (lf 8740170285) (lf 8740170285)) (node (lf 117443) (lf 14525355555882) (lf 117443) (lf 117443)) (node (lf 203051) (lf 8316588406111252) (lf 203051) (lf 203051)))) (node (node (node (lf 37556871) (lf 199021) (lf 6908803611127846) (lf 37556871)) (node (lf 8199099941) (lf 7472300371771408) (lf 8199099941) (lf 8199099941)) (node (lf 28641168005) (lf 24460160046) (lf 28641168005) (lf 28641168005)) (node (lf 65918635) (lf 8385306272746504) (lf 65918635) (lf 65918635))) (node (node (lf 21378702983) (lf 17480959458328) (lf 14319199222834) (lf 21378702983)) (node (lf 16655124874386) (lf 8457051554477080) (lf 16655124874386) (lf 16655124874386)) (node (lf 16247379040970) (lf 8458842287417398) (lf 16247379040970) (lf 16247379040970)) (node (lf 64349875) (lf 12941557517324) (lf 64349875) (lf 64349875))) (node (node (lf 24870465161) (lf 27700010036) (lf 24870465161) (lf 24870465161)) (node (lf 5622748059043647512) (lf 6768202486936606) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 108231) (lf 28364526604) (lf 108231) (lf 108231)) (node (lf 65137) (lf 8597237945885710) (lf 65137) (lf 65137))) (node (node (lf 8033879178167428) (lf 6414020422152208) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740697647) (lf 8953345766645800) (lf 8740697647) (lf 8740697647)) (node (lf 27576901) (lf 14525359225912) (lf 27576901) (lf 27576901)) (node (lf 214325) (lf 6274522567693348) (lf 214325) (lf 214325)))) (node (node (node (lf 4758336132710927364) (lf 199555) (lf 8316590822030374) (lf 4758336132710927364)) (node (lf 49633957) (lf 10878090492952) (lf 49633957) (lf 49633957)) (node (lf 102985) (lf 17482429013038) (lf 102985) (lf 102985)) (node (lf 32408705709) (lf 8175436989231112) (lf 32408705709) (lf 32408705709))) (node (node (lf 38084233) (lf 26213939230) (lf 8316455798995000) (lf 38084233)) (node (lf 15718443557) (lf 8458288505067544) (lf 15718443557) (lf 15718443557)) (node (lf 7825252091006094) (lf 8953348182564922) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 126647) (lf 16791473513484) (lf 126647) (lf 126647))) (node (node (lf 41760403) (lf 17480967322678) (lf 41760403) (lf 41760403)) (node (lf 8471737899) (lf 14177451154462) (lf 8471737899) (lf 8471737899)) (node (lf 38427) (lf 14522132745252) (lf 38427) (lf 38427)) (node (lf 200969) (lf 5851895635134484) (lf 200969) (lf 200969))) (node (node (lf 15829951136902) (lf 6063276210278416) (lf 15829951136902) (lf 15829951136902)) (node (lf 17062194735) (lf 14041878652972) (lf 17062194735) (lf 17062194735)) (node (lf 64342693) (lf 31730802796) (lf 64342693) (lf 64342693)) (node (lf 219451) (lf 8315765919867940) (lf 219451) (lf 219451))))) (node (node (node (node (lf 75403) (lf 210255) (lf 8598065532402724) (lf 75403)) (node (lf 31317118601) (lf 14587878464528) (lf 31317118601) (lf 31317118601)) (node (lf 98881) (lf 7261197895761964) (lf 98881) (lf 98881)) (node (lf 6489131342348980264) (lf 6273006981097480) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 7048439728771716) (lf 13216054804496) (lf 8175441552633898) (lf 7048439728771716)) (node (lf 45437585) (lf 11840163174424) (lf 45437585) (lf 45437585)) (node (lf 7614145052117128) (lf 25802342452) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288293583) (lf 10189546724364) (lf 34288293583) (lf 34288293583))) (node (node (lf 28628560531) (lf 13426112888876) (lf 8387374836385852) (lf 28628560531)) (node (lf 24878343847) (lf 6415396690745374) (lf 24878343847) (lf 24878343847)) (node (lf 109267) (lf 17481623730248) (lf 109267) (lf 109267)) (node (lf 33356411) (lf 16799258171404) (lf 33356411) (lf 33356411))) (node (node (lf 15281266963598) (lf 26222852160) (lf 15281266963598) (lf 15281266963598)) (node (lf 8809175004832938) (lf 13216704912424) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 113357) (lf 16795915315236) (lf 113357) (lf 113357)) (node (lf 202021) (lf 6626913899537428) (lf 202021) (lf 202021)))) (node (node (node (lf 18106885) (lf 218459) (lf 8174478943081510) (lf 18106885)) (node (lf 5372024291182269986) (lf 8456775602826256) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 101059) (lf 14591647066156) (lf 101059) (lf 101059)) (node (lf 8460291869348008) (lf 8314800089090056) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 4830535838627795972) (lf 12528862129176) (lf 6627330242932786) (lf 4830535838627795972)) (node (lf 7395894803) (lf 13214557431832) (lf 7395894803) (lf 7395894803)) (node (lf 22829382014020) (lf 8457055581008950) (lf 22829382014020) (lf 22829382014020)) (node (lf 32409244369) (lf 11704333781004) (lf 32409244369) (lf 32409244369))) (node (node (lf 41758343) (lf 26222821422) (lf 16795521050692) (lf 41758343)) (node (lf 8668436978551958) (lf 12528165349406) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 7755433910044820) (lf 15346759126024) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33349183) (lf 6626088460504078) (lf 33349183) (lf 33349183))) (node (node (lf 87715) (lf 32255047792) (lf 87715) (lf 87715)) (node (lf 11122667829094444) (lf 12804403786792) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 118467) (lf 15971283161130) (lf 118467) (lf 118467)) (node (lf 216365) (lf 8601224480872468) (lf 216365) (lf 216365)))) (node (node (node (lf 39657095) (lf 209261) (lf 8386547249868838) (lf 39657095)) (node (lf 14645746219) (lf 7472850127589392) (lf 14645746219) (lf 14645746219)) (node (lf 7473132551373956) (lf 24997033006) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 14657821229) (lf 8174474916549640) (lf 14657821229) (lf 14657821229))) (node (node (lf 27824823943) (lf 26213899294) (lf 14320004532274) (lf 27824823943)) (node (lf 7664330261) (lf 7190826466705432) (lf 7664330261) (lf 7664330261)) (node (lf 22967089927238) (lf 7050093540704314) (lf 22967089927238) (lf 22967089927238)) (node (lf 125557) (lf 12942094390284) (lf 125557) (lf 125557))) (node (node (lf 29173822089) (lf 51181620) (lf 29173822089) (lf 29173822089)) (node (lf 25952611993) (lf 7050089782607902) (lf 25952611993) (lf 25952611993)) (node (lf 126687) (lf 28369779724) (lf 126687) (lf 126687)) (node (lf 57921) (lf 8386544028643342) (lf 57921) (lf 57921))) (node (node (lf 7394316839) (lf 8454714018508816) (lf 7394316839) (lf 7394316839)) (node (lf 8740695583) (lf 12804923350060) (lf 8740695583) (lf 8740695583)) (node (lf 28625445) (lf 16795920558136) (lf 28625445) (lf 28625445)) (node (lf 210231) (lf 6907841270010916) (lf 210231) (lf 210231)))) (node (node (node (lf 4758337233298133508) (lf 213919) (lf 15970879459366) (lf 4758337233298133508)) (node (lf 16243074880676) (lf 6766277536267288) (lf 16243074880676) (lf 16243074880676)) (node (lf 22553966185480) (lf 17486992433198) (lf 22553966185480) (lf 22553966185480)) (node (lf 8460567284127916) (lf 14318919776264) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 27955371144) (lf 22591331368) (lf 8175855748545592) (lf 27955371144)) (node (lf 15719492117) (lf 14588962711576) (lf 15719492117) (lf 15719492117)) (node (lf 28105874121) (lf 13769697693760) (lf 28105874121) (lf 28105874121)) (node (lf 66973367) (lf 27965550604) (lf 66973367) (lf 66973367))) (node (node (lf 49100427) (lf 16517681700922) (lf 49100427) (lf 49100427)) (node (lf 5660817894048289818) (lf 16513913380894) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113355) (lf 14523743364132) (lf 113355) (lf 113355)) (node (lf 199949) (lf 6625951826855956) (lf 199949) (lf 199949))) (node (node (lf 14103629349) (lf 6766963657297936) (lf 14103629349) (lf 14103629349)) (node (lf 25954186935) (lf 23117981740) (lf 25954186935) (lf 25954186935)) (node (lf 29151847) (lf 11288257239048) (lf 29151847) (lf 29151847)) (node (lf 197951) (lf 6697697108586532) (lf 197951) (lf 197951)))))) (node (node (node (node (node (lf 9735) (lf 202053) (lf 8597653215539236) (lf 9735)) (node (lf 14107824677) (lf 8948394743058448) (lf 14107824677) (lf 14107824677)) (node (lf 34276212383) (lf 7260510700989484) (lf 34276212383) (lf 34276212383)) (node (lf 61198023) (lf 27952945160) (lf 61198023) (lf 61198023))) (node (node (lf 22722974341) (lf 215423) (lf 8390120662685734) (lf 22722974341)) (node (lf 14914706987) (lf 8947708622027800) (lf 14914706987) (lf 14914706987)) (node (lf 31325523593) (lf 24460160052) (lf 31325523593) (lf 31325523593)) (node (lf 17075330639) (lf 14319188212744) (lf 17075330639) (lf 17075330639))) (node (node (lf 47000211) (lf 16515265781800) (lf 16795517904952) (lf 47000211)) (node (lf 93751) (lf 11566090571806) (lf 93751) (lf 93751)) (node (lf 32401366673) (lf 8950875086690368) (lf 32401366673) (lf 32401366673)) (node (lf 64344793) (lf 13494268229644) (lf 64344793) (lf 64344793))) (node (node (lf 29577262228) (lf 13769707917376) (lf 29577262228) (lf 29577262228)) (node (lf 25416263323) (lf 6415398032922664) (lf 25416263323) (lf 25416263323)) (node (lf 128735) (lf 15349719267364) (lf 128735) (lf 128735)) (node (lf 198933) (lf 6274245542300692) (lf 198933) (lf 198933)))) (node (node (node (lf 6836920372497540) (lf 221519) (lf 16245756844068) (lf 6836920372497540)) (node (lf 31321313957) (lf 12801165256720) (lf 31321313957) (lf 31321313957)) (node (lf 33343) (lf 7191378906877996) (lf 33343) (lf 33343)) (node (lf 32407670473) (lf 8313700577454088) (lf 32407670473) (lf 32407670473))) (node (node (lf 40705675) (lf 16518884679696) (lf 6909079025907754) (lf 40705675)) (node (lf 50680465) (lf 8456089481795608) (lf 50680465) (lf 50680465)) (node (lf 104011) (lf 27412961332) (lf 104011) (lf 104011)) (node (lf 17487022118094) (lf 11289867855884) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 55913093) (lf 16515802652716) (lf 16795518953532) (lf 55913093)) (node (lf 24878337687) (lf 7470927861274654) (lf 24878337687) (lf 24878337687)) (node (lf 15725791765) (lf 16520087396428) (lf 15725791765) (lf 15725791765)) (node (lf 66975419) (lf 5992632319232014) (lf 66975419) (lf 66975419))) (node (node (lf 15889) (lf 14595952257100) (lf 15889) (lf 15889)) (node (lf 96829) (lf 12804386482216) (lf 96829) (lf 96829)) (node (lf 58981) (lf 15349988228134) (lf 58981) (lf 58981)) (node (lf 200999) (lf 6627326216400916) (lf 200999) (lf 200999)))) (node (node (node (lf 51718789) (lf 207203) (lf 14317585458214) (lf 51718789)) (node (lf 31590274699) (lf 7190413076100112) (lf 31590274699) (lf 31590274699)) (node (lf 5840188786643076100) (lf 25786607662) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62773995) (lf 6485350165793800) (lf 62773995) (lf 62773995))) (node (node (lf 6316368399) (lf 13770107686936) (lf 8597655094587442) (lf 6316368399)) (node (lf 25146779283) (lf 6767926803721240) (lf 25146779283) (lf 25146779283)) (node (lf 31863445189) (lf 7472305472045110) (lf 31863445189) (lf 31863445189)) (node (lf 63298257) (lf 13491046991884) (lf 63298257) (lf 63298257))) (node (node (lf 6564361) (lf 34142485550) (lf 6564361) (lf 6564361)) (node (lf 7664855577) (lf 21238933534) (lf 7664855577) (lf 7664855577)) (node (lf 60951) (lf 28374536200) (lf 60951) (lf 60951)) (node (lf 17557085600958) (lf 6485625849009166) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 5263726381306497570) (lf 34134097020) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25953662637) (lf 8457466018824232) (lf 25953662637) (lf 25953662637)) (node (lf 124611) (lf 14524552343602) (lf 124611) (lf 124611)) (node (lf 219439) (lf 6696460157996068) (lf 219439) (lf 219439)))) (node (node (node (lf 6977933276680327) (lf 218023) (lf 8175715893671974) (lf 6977933276680327)) (node (lf 14645746189) (lf 14587888969744) (lf 14645746189) (lf 14645746189)) (node (lf 20746823) (lf 25802342446) (lf 20746823) (lf 20746823)) (node (lf 6561611630829422636) (lf 14317577593864) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 14177456430726) (lf 13425303909406) (lf 16795516332082) (lf 14177456430726)) (node (lf 7126927893) (lf 8950045084254232) (lf 7126927893) (lf 7126927893)) (node (lf 32132931271) (lf 13219136569402) (lf 32132931271) (lf 32132931271)) (node (lf 64349909) (lf 16378081334284) (lf 64349909) (lf 64349909))) (node (node (lf 14868143221896) (lf 13426115510326) (lf 14868143221896) (lf 14868143221896)) (node (lf 25952604825) (lf 13215378472990) (lf 25952604825) (lf 25952604825)) (node (lf 8670640303869078) (lf 14522663851022) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 205711) (lf 8386818906552334) (lf 205711) (lf 205711))) (node (node (lf 5299825684776764422) (lf 10877018323984) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471211567) (lf 16515789249580) (lf 8471211567) (lf 8471211567)) (node (lf 64344805) (lf 16247776401468) (lf 64344805) (lf 64344805)) (node (lf 198969) (lf 8596691142857764) (lf 198969) (lf 198969))))) (node (node (node (node (lf 75397) (lf 211273) (lf 8175715625236516) (lf 75397)) (node (lf 44388005) (lf 7470925982226448) (lf 44388005) (lf 44388005)) (node (lf 34275683999) (lf 8949360573836332) (lf 34275683999) (lf 34275683999)) (node (lf 62770855) (lf 5991119685426184) (lf 62770855) (lf 62770855))) (node (node (lf 27022140041) (lf 13423421184016) (lf 6697285597029418) (lf 27022140041)) (node (lf 14910508559) (lf 6415121007530008) (lf 14910508559) (lf 14910508559)) (node (lf 31329718981) (lf 24997033012) (lf 31329718981) (lf 31329718981)) (node (lf 6597710796861000782) (lf 8176261622958088) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 76309) (lf 17480963652648) (lf 6909218880781372) (lf 76309)) (node (lf 8470160935) (lf 7048440515153950) (lf 8470160935) (lf 8470160935)) (node (lf 32401363601) (lf 14594331420736) (lf 32401363601) (lf 32401363601)) (node (lf 33081643224) (lf 16380497262604) (lf 33081643224) (lf 33081643224))) (node (node (lf 81439) (lf 14182024780864) (lf 81439) (lf 81439)) (node (lf 25684698795) (lf 7470929203451944) (lf 25684698795) (lf 25684698795)) (node (lf 108187) (lf 15350793013284) (lf 108187) (lf 108187)) (node (lf 213273) (lf 8174201649253396) (lf 213273) (lf 213273)))) (node (node (node (lf 9703941) (lf 217429) (lf 8390120394250276) (lf 9703941)) (node (lf 61166217) (lf 16512031156240) (lf 61166217) (lf 61166217)) (node (lf 33337) (lf 7262022529488940) (lf 33337) (lf 33337)) (node (lf 32407669449) (lf 6274106492733448) (lf 32407669449) (lf 32407669449))) (node (node (lf 53302923) (lf 13421544225816) (lf 8386822664648746) (lf 53302923)) (node (lf 25814978704) (lf 12527360039960) (lf 25814978704) (lf 25814978704)) (node (lf 53843595) (lf 17482429013044) (lf 53843595) (lf 53843595)) (node (lf 15195757161) (lf 12664262633484) (lf 15195757161) (lf 15195757161))) (node (node (lf 14433815) (lf 17477875334188) (lf 8390123615475772) (lf 14433815)) (node (lf 24608853655) (lf 21220056094) (lf 24608853655) (lf 24608853655)) (node (lf 32940337861) (lf 17482429036622) (lf 32940337861) (lf 32940337861)) (node (lf 32831037) (lf 6696319766251534) (lf 32831037) (lf 32831037))) (node (node (lf 33297) (lf 27431598156) (lf 33297) (lf 33297)) (node (lf 8202775085) (lf 17477328726056) (lf 8202775085) (lf 8202775085)) (node (lf 118501) (lf 14523744937002) (lf 118501) (lf 118501)) (node (lf 216361) (lf 8597651068055572) (lf 216361) (lf 216361)))) (node (node (node (lf 3936775) (lf 204137) (lf 8597241167111206) (lf 3936775)) (node (lf 8245948021818506) (lf 8949631693648912) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 30789702341) (lf 34124359726) (lf 30789702341) (lf 30789702341)) (node (lf 65920747) (lf 14315966974984) (lf 65920747) (lf 65920747))) (node (node (lf 4866635143709463558) (lf 21917399064) (lf 8316454993688626) (lf 4866635143709463558)) (node (lf 12806297306258) (lf 8949357889481752) (lf 12806297306258) (lf 12806297306258)) (node (lf 8318658068976836) (lf 8458017653690422) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 30729779) (lf 16377276024844) (lf 30729779) (lf 30729779))) (node (node (lf 9855475836790792) (lf 26222821428) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8739121705) (lf 8456777481874462) (lf 8739121705) (lf 8739121705)) (node (lf 111303) (lf 28362950668) (lf 111303) (lf 111303)) (node (lf 33356401) (lf 6486175604827150) (lf 33356401) (lf 33356401))) (node (node (lf 30781297317) (lf 6062176698642448) (lf 30781297317) (lf 30781297317)) (node (lf 25819444396) (lf 8950596987555880) (lf 25819444396) (lf 25819444396)) (node (lf 117349) (lf 14526162962482) (lf 117349) (lf 117349)) (node (lf 202035) (lf 8314941286140964) (lf 202035) (lf 202035)))) (node (node (node (lf 9808650761) (lf 205173) (lf 6909215927991334) (lf 9808650761)) (node (lf 62216875) (lf 17474107537424) (lf 62216875) (lf 62216875)) (node (lf 60661447) (lf 17482160576558) (lf 60661447) (lf 60661447)) (node (lf 32408721069) (lf 6627324605788168) (lf 32408721069) (lf 32408721069))) (node (node (lf 4464141) (lf 14182426123294) (lf 6909080904955960) (lf 4464141)) (node (lf 8202250773) (lf 13764328984600) (lf 8202250773) (lf 8202250773)) (node (lf 32132404879) (lf 8458293068470330) (lf 32132404879) (lf 32132404879)) (node (lf 126707) (lf 13080607613964) (lf 126707) (lf 126707))) (node (node (lf 79507) (lf 24470419510) (lf 79507) (lf 79507)) (node (lf 13219017609368) (lf 7473126884546590) (lf 13219017609368) (lf 13219017609368)) (node (lf 111305) (lf 14522665423892) (lf 111305) (lf 111305)) (node (lf 220075) (lf 16245751076878) (lf 220075) (lf 220075))) (node (node (lf 15829951401634) (lf 8455126335372304) (lf 15829951401634) (lf 15829951401634)) (node (lf 17062196783) (lf 12804923353132) (lf 17062196783) (lf 17062196783)) (node (lf 62245573) (lf 28374566980) (lf 62245573) (lf 62245573)) (node (lf 210235) (lf 6908391025828900) (lf 210235) (lf 210235))))) (node (node (node (node (lf 75399) (lf 211277) (lf 6909215659555876) (lf 75399)) (node (lf 61166247) (lf 19341007888) (lf 61166247) (lf 61166247)) (node (lf 17480567059614) (lf 8949635451745324) (lf 17480567059614) (lf 17480567059614)) (node (lf 119401) (lf 5780425768183816) (lf 119401) (lf 119401))) (node (node (lf 7048438653193348) (lf 12528860032016) (lf 8597241703982122) (lf 7048438653193348)) (node (lf 10633247847107598) (lf 8455814603886616) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 29180138121) (lf 14182002491444) (lf 29180138121) (lf 29180138121)) (node (lf 34288819943) (lf 16795505321992) (lf 34288819943) (lf 34288819943))) (node (node (lf 4974933052512019460) (lf 12530072972332) (lf 14320007153724) (lf 4974933052512019460)) (node (lf 5588619561984091158) (lf 8948396622106654) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16520780026000) (lf 17480549988416) (lf 16520780026000) (lf 16520780026000)) (node (lf 33078489272) (lf 32803710988) (lf 33078489272) (lf 33078489272))) (node (node (lf 25677344399) (lf 16518487007296) (lf 25677344399) (lf 25677344399)) (node (lf 25145726619) (lf 22562233384) (lf 25145726619) (lf 25145726619)) (node (lf 8811378329097370) (lf 16246159497252) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 218399) (lf 8315214016566292) (lf 218399) (lf 218399)))) (node (node (node (lf 18094597) (lf 218455) (lf 6626366559638566) (lf 18094597)) (node (lf 6320051723) (lf 6767925729979408) (lf 6320051723) (lf 6320051723)) (node (lf 50690745) (lf 8458428628376620) (lf 50690745) (lf 50690745)) (node (lf 63296169) (lf 6907425195051016) (lf 63296169) (lf 63296169))) (node (node (lf 10346568197) (lf 26212326424) (lf 16245758416938) (lf 10346568197)) (node (lf 32262672528) (lf 17475181239320) (lf 32262672528) (lf 32262672528)) (node (lf 105037) (lf 17486992433204) (lf 105037) (lf 105037)) (node (lf 32409246441) (lf 16237689055244) (lf 32409246441) (lf 32409246441))) (node (node (lf 48050839) (lf 25007256622) (lf 8319480261300286) (lf 48050839)) (node (lf 8668436978558118) (lf 16513910201374) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 29718055573) (lf 28355598344) (lf 29718055573) (lf 29718055573)) (node (lf 16807942717) (lf 8385169639098382) (lf 16807942717) (lf 16807942717))) (node (node (lf 26147) (lf 17482447125582) (lf 26147) (lf 26147)) (node (lf 16794286645) (lf 8949360036965416) (lf 16794286645) (lf 16794286645)) (node (lf 117411) (lf 14526160865322) (lf 117411) (lf 117411)) (node (lf 207147) (lf 8598063384919060) (lf 207147) (lf 207147)))) (node (node (node (lf 39654023) (lf 200045) (lf 14318390767654) (lf 39654023)) (node (lf 6051088909) (lf 8457462797598736) (lf 6051088909) (lf 6051088909)) (node (lf 30791801541) (lf 17479207775278) (lf 30791801541) (lf 30791801541)) (node (lf 61707947) (lf 6485625043702792) (lf 61707947) (lf 61707947))) (node (node (lf 27821153927) (lf 13422887981086) (lf 8175854943239218) (lf 27821153927)) (node (lf 8527424342803602) (lf 12802256303128) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16247378252996) (lf 16517134606390) (lf 16247378252996) (lf 16247378252996)) (node (lf 64874163) (lf 15965226028044) (lf 64874163) (lf 64874163))) (node (node (lf 24870464137) (lf 32255041588) (lf 24870464137) (lf 24870464137)) (node (lf 10981929802819624) (lf 8457052359783454) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 126675) (lf 29975139340) (lf 126675) (lf 126675)) (node (lf 65089) (lf 6627325411094542) (lf 65089) (lf 65089))) (node (node (lf 15690632610948) (lf 6554757911556112) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740697631) (lf 17477328762920) (lf 8740697631) (lf 8740697631)) (node (lf 27576869) (lf 15349992946744) (lf 27576869) (lf 27576869)) (node (lf 217397) (lf 6485628801799204) (lf 217397) (lf 217397)))) (node (node (node (lf 4758337232222555140) (lf 201607) (lf 8598065800838182) (lf 4758337232222555140)) (node (lf 62216869) (lf 10878092065816) (lf 62216869) (lf 62216869)) (node (lf 14112033289) (lf 28486707246) (lf 14112033289) (lf 14112033289)) (node (lf 31869737645) (lf 8316174478635016) (lf 31869737645) (lf 31869737645))) (node (node (lf 28089589385) (lf 17480961031198) (lf 8386824543696952) (lf 28089589385)) (node (lf 15718443541) (lf 14039206893592) (lf 15718443541) (lf 15718443541)) (node (lf 8389164252632206) (lf 17479744682042) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 66973427) (lf 12943973445644) (lf 66973427) (lf 66973427))) (node (node (lf 41760395) (lf 13219146793018) (lf 41760395) (lf 41760395)) (node (lf 8202774059) (lf 8951007962242078) (lf 8202774059) (lf 8202774059)) (node (lf 23793335047194) (lf 15346766466084) (lf 23793335047194) (lf 23793335047194)) (node (lf 206089) (lf 5992633124538388) (lf 206089) (lf 206089))) (node (node (lf 86569) (lf 11564211523600) (lf 86569) (lf 86569)) (node (lf 17062194719) (lf 14179318130732) (lf 17062194719) (lf 17062194719)) (node (lf 60132005) (lf 31999238254) (lf 60132005) (lf 60132005)) (node (lf 198973) (lf 8386134664569892) (lf 198973) (lf 198973))))) (node (node (node (node (lf 83595) (lf 213327) (lf 14320000862244) (lf 83595)) (node (lf 48583333) (lf 16512031153168) (lf 48583333) (lf 48583333)) (node (lf 8740698681) (lf 7472304129867820) (lf 8740698681) (lf 8740698681)) (node (lf 12673603213496360) (lf 6484113215203336) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 71179) (lf 13426105548816) (lf 8316179042037802) (lf 71179)) (node (lf 63265449) (lf 11840164747288) (lf 63265449) (lf 63265449)) (node (lf 8177095005538440) (lf 17480549957684) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34288291535) (lf 11289062546444) (lf 34288291535) (lf 34288291535))) (node (node (lf 55913107) (lf 14041878648867) (lf 8598481070491708) (lf 55913107)) (node (lf 24878343831) (lf 6556134180149278) (lf 24878343831) (lf 24878343831)) (node (lf 108227) (lf 8951014136257612) (lf 108227) (lf 108227)) (node (lf 32831035) (lf 5850795318192142) (lf 32831035) (lf 32831035))) (node (node (lf 15281266961550) (lf 17480559688768) (lf 15281266961550) (lf 15281266961550)) (node (lf 8809175004832922) (lf 13766462823464) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114383) (lf 16797525927972) (lf 114383) (lf 114383)) (node (lf 204069) (lf 6697282644239380) (lf 204069) (lf 204069)))) (node (node (node (lf 39129733) (lf 207763) (lf 8315216432485414) (lf 39129733)) (node (lf 5372023466279846922) (lf 12526304652304) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 102083) (lf 16515792429100) (lf 102083) (lf 102083)) (node (lf 120427) (lf 8385168833792008) (lf 120427) (lf 120427))) (node (node (lf 9434640309819914) (lf 13424765463576) (lf 6697698987634738) (lf 9434640309819914)) (node (lf 15449483827) (lf 16513104898072) (lf 15449483827) (lf 15449483827)) (node (lf 22829382013964) (lf 12806282834998) (lf 22829382013964) (lf 22829382013964)) (node (lf 63299305) (lf 12254091692044) (lf 63299305) (lf 63299305))) (node (node (lf 48053911) (lf 27431573550) (lf 8601230923323460) (lf 48053911)) (node (lf 8668436843023510) (lf 12803044304926) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600134121530516) (lf 14522662278152) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13449173917031486) (lf 6696457205206030) (lf 13449173917031486) (lf 13449173917031486))) (node (node (lf 91811) (lf 32244817987) (lf 91811) (lf 91811)) (node (lf 5696917197384345644) (lf 8949634914874408) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 118435) (lf 16246161070122) (lf 118435) (lf 118435)) (node (lf 210223) (lf 5992772710976548) (lf 210223) (lf 210223)))) (node (node (node (lf 43851399) (lf 197999) (lf 8597653483974694) (lf 43851399)) (node (lf 14641550861) (lf 13763255242768) (lf 14641550861) (lf 14641550861)) (node (lf 8036082504795268) (lf 17479744648238) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16806894157) (lf 8315212405953544) (lf 16806894157) (lf 16806894157))) (node (node (lf 10877042234502) (lf 21918935070) (lf 8387373494208562) (lf 10877042234502)) (node (lf 15718443571) (lf 7261195211407384) (lf 15718443571) (lf 15718443571)) (node (lf 22962927864846) (lf 7190831030108218) (lf 22962927864846) (lf 22962927864846)) (node (lf 16807930421) (lf 13079533868044) (lf 16807930421) (lf 16807930421))) (node (node (lf 12664958429320) (lf 34134096948) (lf 12664958429320) (lf 12664958429320)) (node (lf 50688695) (lf 7190827272011806) (lf 50688695) (lf 50688695)) (node (lf 114327) (lf 29980392460) (lf 114327) (lf 114327)) (node (lf 199555) (lf 6909075267811342) (lf 199555) (lf 199555))) (node (node (lf 5298136284355380230) (lf 10464720334864) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062723127) (lf 13217241783340) (lf 17062723127) (lf 17062723127)) (node (lf 30722629) (lf 16797531170872) (lf 30722629) (lf 30722629)) (node (lf 213303) (lf 14316511188004) (lf 213303) (lf 213303)))) (node (node (node (lf 20573393543) (lf 215421) (lf 16245757368358) (lf 20573393543)) (node (lf 8468059687) (lf 7188490004479000) (lf 8468059687) (lf 8468059687)) (node (lf 31325523653) (lf 34124396590) (lf 31325523653) (lf 31325523653)) (node (lf 16524545464492) (lf 8175711867140104) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 75283) (lf 26216520744) (lf 8316593237949496) (lf 75283)) (node (lf 15717386773) (lf 16513108074520) (lf 15717386773) (lf 15717386773)) (node (lf 32401366733) (lf 8950600208781376) (lf 32401366733) (lf 32401366733)) (node (lf 64868023) (lf 15967641956364) (lf 64868023) (lf 64868023))) (node (node (lf 49624725) (lf 16518895689786) (lf 49624725) (lf 49624725)) (node (lf 25685227187) (lf 8953344424468510) (lf 25685227187) (lf 25685227187)) (node (lf 128733) (lf 15348377084964) (lf 128733) (lf 128733)) (node (lf 203021) (lf 6696320571557908) (lf 203021) (lf 203021))) (node (node (lf 7661178377) (lf 7048438636105744) (lf 7661178377) (lf 7661178377)) (node (lf 25954186911) (lf 17477865596972) (lf 25954186911) (lf 25954186911)) (node (lf 27577895) (lf 11425696716808) (lf 27577895) (lf 27577895)) (node (lf 209815) (lf 14318390243364) (lf 209815) (lf 209815)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e9900642490d22258c36372896e3b5422f26c9c46019971a739924274688762ef8076293a3867488bfe100a38a372822e3d28ebe40190922258c3625b8d5a3b5ccbe33f9d2508bdce61008bfe0d99c46252800e3b58d5a30d90963b18f128a6822d3b5dc46739856220e86ae8a68fda08b8ed63c6638b1008bfe4358ec63f490961ab8c3620e8d5a1586387019a37f0dc8bd60e9633b7039d1a6a39d2626989761339862641cb362a050db43a8f61371dcfa2ef887674c8e6637290da4378eca3b38ff2404878a22584ce12d896e7499cb63268cf9367c36626c9c46019971a739820236786161628f963af90d264192427468bbe2938dc5641c0665c69ce6185836636789b271182021628f963af8fce0fb90878a686b126cc0660dc808a26c9d262f883b126cdc0e32d808a019971a0dc908672d83b20e889b28cf8b662f58bee2fa841e1339d1a2699cfa25da33a7399c9e73386166418dea19d8aa638a636700a8499421c4be26cccb602280665c69ce60dc83b20e88b662f58bee2fa841e7469d2e25d908673e89a65fa85be733820e8a385aa37a86fe38a8aa619e49a726c8afa269508739b85e25fe40670dc84a613b84ea1359d2673e9c0e72d8c86051a3664219d1a21e8bee0eb83ee107843e11185367279ce67488bfe0199c468dfa3862308a6a8dd63872e8887a2928a7274b8e6e1788dca43590da3b18eca42590b230f8cd623a896e22f637721ea376231637f0da81fe0839cce1bb86161208f6a43885b23e785818ddc04e2cea36f25789a929ac02e23682522b88945019dd222e89ce621e8c867039cfa129821e01985de8dba376733a37e25b88be2318ad229a8946236a3838b483158dfcdaa0518c860da81823bd8f023af8ed63d890b61208cd61b8875a16a8dd664a82162cc83158dddd2e39b9c46019814632184a66a3a376335818242da37b41f8f018ddc87a25b88be2318ad28dccb3629f636f019887a051836a1bb82021208f623af8ef63c3818208c896e29288c58cdcefe8cbd0e24035087703806e13b9d2625d8bb621d84ea73e84d672da3660518c860da84a60dc90860eb8b662fa9d2e39b8cd642a90b23af8eca3d8900e12088961b886ee2939cce8cd9c45421dc0e01b84ee749897613a84d672d8146129837210784467279d222ff90863afa32d421dd267038bb621d8146321836a73e8f6242184822d686e21bb8d9a73385aa8dac20e08583058d9c146321836a12983720078052024808a7469c4621d8bb625d81823bd8efe3af8eca3d8900e12088961b886ee2939cce8d8dd2e8d7cdaa16a571b10f83724909d1a5c683a6617c08a7119c0e014801a21d83722d88b9e2f88bea7499d2e25d8a4e225900e3b28efe1269cb6602c14612f81815c6c43e592c3720e852430dc80922fb83a948fd7c649085061479cb6709923e054849148fcca674a8c9a7498c7e5f1985e727851a74387021c79cfa733923e592980948fd23e18583ba739971a10f845a71c9d222ee85c23578cd20e3a35b42c986b4388f39592c7fa20498360d49649617cca632b97c6617848e74a8c9a7498c7e2dc924202f83ea0f8986a743841e10b9c727488bba3578bfa334986642a85561548ebe071983642f89b61f18d1d61ac70219187fa73e9ce62149835617dd2a6a49c2627b85226179d0e346819a61a881a59263572ee80720e6635332b815e127634f083a34736a870a16a633f8cf9c468d19ce610f83a60e88b622fa801a74b849e17585fa733a34b1c29cf98d1c5de16e85ee73e9cce74b870a8d0cbea36a85aa00783b18cfc08a0e883b210f8b662fa9ce674b85e216f9cfa733a33b1c2a33708385a98ccc86e1e7632f3bd81818cadc2674a815232984998c9ccd23d890ea42a63231bf8d0716785a20078b660ec4cff33f8b62341631f0da80a614083c5073cb2626841cb072802a073631b71c9cfa17c9c4574cdcfa2159ce5747c37e0b782e616a5c137479d3225d9c118c5c0a22ff83c58c4c1fa71c9c2672d9c0e74381de12b83224f2630f2a68a960b8a30b0578b2d8c1d53a5ec82265f2502b43390298c0c0360058be623062ff06aa2f9714dcb61419d2970bdc2e71485ce7205c2f17585d270b62fb0b6833123fc91e23f8acd6afcca63525abb6ae9abe2b362f732a84998bcc7468bbce563948b998bac2ee013494b2ff83c924fc94a2a7893d8b9c87a29c8be623162e30dca2df2fb83b18b6cca23278b2d8b5cae20b262d30b782e201362cf2b882cd311d0fa4154c433118b4a31062cb0bb81618b1c96627d504b0dc83761184edf3b790498b0cb3e234895627e89e98afce4e3a462bb3938db216a4d5332984a1353cd522dc8d4d8adc6ca2b982cd8acc49212682e632a82d332b8b2d0afc2d22a982bd1cec716056849d1cdc73a2ca87358abcc8633362ab0bc83358a9c25a089829d8a8cac22a88122250629f0b683358a6dc460a49ce58a5c08a0ec62930da850e1ba84798a3c20e169628b0d88391) (ReplayFast.packedGroup 6 0x7338b4e8f8a28a0fba3da746a3f6749a3fa74b85ea17f9ce6711863a0f9a28e03180ca36b8e1a2b363fb74683ee36a8d8a2f2887631e88ea2248a4a37563f721d806671c8f3201aa28a0fb90aa4018c8671489764358d5a2239d2e23aa3f32f38c798f6c3760199c728f684fa8fc9d2e3849ce61799c4608387968d763f330483760199c7217a9ce618e83dd8f6c06671ca3da74ba3ef17da3eb13c9cf98f9cd6e31e63db2f480668f69c718f8c06671c8b9e2f08bc674b9d1a8f6cdaa3758e1229c9ce61799c452d3cc120dd806671c83626a39a920e6838a2e78bba2f08bc60fb9d2674b9d1a36a887a2e68cde31e8e0223f865e03183e5161e3c67488f320199c7201a83621bca3da0e68b4e2f0858674b86128f7ce1273963db8f19d220199c7216d85d2739a3d73849d2d8f1c37642a8f323bd81460199c7201a83622eba28a0e683ee1039ce68ef84f221b9d268f58d5e3569d2a307856e0f781d618e817a733896e25da3c674663d73219a8e6a48cd23339c5225b9d1a8f19cce18e86de2b9a3ce3989d2d8f4c0ca0f963cf18e837636a8e06169802e08483e68f2cc262b363c70199c7217385d27119d2e8f0c08e8b963bf0dd806671c9cfa8c685c217d9cce74b863a8eecdaa8a34e3336a85a1388ce222a88e31426d0e242642f70be82f60134efb43b8ef98edce6e62663b30519c0d8ebcb8235152a37039d2621e9d1a26989764a863ab0d986161614ec33b080118e9cdaa74b63a32f88cf58e7cdd674b62978a59d2d8e6c32e06f6397749a29739b8785266c3728a5498f266898e2cb4f9743a8f953c8c6ea1de4ee33b88f218e4cb2226a43af0dc8bd60eb638f2f8a38b0dc83ad8e1c8c6746634b0308acd8d1c87a23163430328acd8cfcc0631e5c53321836a0518976714633b02f83e18cac15235463270f683de00a8b7212863233049d218b7cbea0e9c3720e95c538c9847d641c3728d04d070dc8d05617c20e8d74edb3b690b95fcd0ea3d2571b3849d2149fd0da120523f0dc80922fb83ad435cbb221d806e25d889636f8cd5427c96e060422f08b8f493d4ceca3d449e321f80c22788c1a2394f9b8d29cb53b3cc8611e4ebf3248c962cb43d70c08b2d0eccb9a01383d60ec49b37039d2621e9d1a269897649f43b32e6804e37f828219e43a30dc8bea36a83b200785a508bcebe4248c35019c372019971a73989b2711822e16ea33e17785ee0e89cce72d9cfa74b83ee107844636a836a2fa9c9e74883b22ff801e8d785a670386e21bf860e7438f0e0f0909e371cf4e43b8f6508bc22e10783a12efc01600683e22dc84990e8c0664909d1a0dc83a661783a108bc9b271180665c69ce60dc9c9e0d9822e74b8bea2ef9d0e1868dc673e83a60ec83ee111801a0079d227038bfe3b38f0e0f08f4e3b18f663e6909e72d90d68d19ccd435c202160509f051848631f8c8a3219d2a7498d7633d4f0f13f8f0e72d4ecf1b8a35e73386f21249cb5371c0667278dc672d822e74b8ece019822e74b8bea404c37200683b13b3c3722fa849a3268ecd3f6c2e61cf4f0f14685168ca4dc7019971a7398bbe743883e727836613f86ea703814612d877a11d90da3fb4bbf08b9d2e0198bbe7498dc673e8f0e72d84ba3f680927039d1a26989765fa4fdb08b9d2e2fa80663c4c3720ec4f0f08b9d2e2ef8dc673e8bea72780660dc8ecf0ec9d260dc801a024849a7039d1a2698ca625d84ce48f9d29371dd262fa80660dc83b200680927039d1a26989765fa84be72d87021244bbf08b9d2e2fa9c9e0d989b271180665c69ce60dc8bbe73e88660ec879e01486e21bf9cce08086161608f963af8f0e367e29a08a4bbf2ef822e74b8bea01983726a39a923679cb6326849612687261ca815e2cb8b3a3404d9f12d9c0d2efc9b2019971a8a682be54f422f72789b271180665c69ce60dc8dba3679cce08b860e1869d0e3729cfa2ef9d221118bd649083aa74680522939c0e8ce8d8a3714bbf0198d9e733860e5c69ce61869d0e3729cfa3998bbd372c3728c84bbf019971a7398ba626c9c461008bfe2ef8c3e23a8f1237290de3b3901230d8dba6a38fda4349d1a21d8076225990642797f23319d25434c87a0248bee22f509f3568be233e8c8e3599d29421c95226f4fdb26c9c4625b8fda746887601d88953f6c9b26a3887a0248bee2308b322b58a7d3c4ca4a2939d1a3b5c87a0248bee2304bbf0198ba626c9c460dc90963b190d63728a4e3b5422f72789b271180665c6822e0fb84467488ba62ff8bbe2928a4e746887a0248bee23088ea30f909e3b38fd63f64bbf72780660dc8bbe3b5dd1a024a2dd2efc22e1119d222ff8ba60fb836626c9c4601d8bbe3568c3642490963af8ec63d28f12252800e08c4bbf26c9c4601d888608b84467488bfe019971a2e983ee0d98bbe3af8f4a0f08fda3f48fd63b18ece435909e3728ed630d4fdb4219ce53b5c06636e89b26a38ed67498cc264197f13b5cbe233d8c8e3269c512efc876)) (q (ReplayFast.packedGroup 6 0x703806a1e19d26166a43e74b8bc215c86e20d8a3a639ba409911ce6e5fe64431e19d260199c72166a43e74b8bc215c86e20df83621c3872e1c89cfa72d9d0e8e98c86370839a11ea43b4368f311e1c57290e82e61e1643f0df8daa1694dc314284fe3709c2602f9c9d90ec59a3bdc37e36c85a51e1c59a15c837e0199c726a39a921e1896e2639d1a7038bc601ea3e29098ef590dd07e40564270199c7212b84c23e64ef71b8837e0199c720d881823bf8ef643890ea3ce8f620e4839a0fba3a61699cfa2dd870a1bf9cb6743847613f83de72763e304f814672d84de49fcc9a126478716685721b8806671c83628f884a613c84de73e874272d9c0e01a814649fa4261208c7e90a9d228ef8f3a4388ff290c87868e9c37e0199c7217da3a6169643333c8bda3999d2d90bc1d605c642b2f28cf1909c06671c806a21a8f6a3db90e241f8f3a3c0a3be748845a05c81d615b527f1379cb670381460199c7201a84f212983623628d767489d2a8ef8c8a49f8f318efc06671c8bae0d8a3bd906c37e2d985a5902c39a3ce90e23fc87858efc39a0e4a3be8da63e3166837e169a3cf2d98b82340459b15c806671c859a9089cfa1c2a33372d8ec712b9c0d210c06671c9a8e6a48bc62eb9d1a748898e3628cf9166c0660839c4615c859a08581fe012801e1b8837e8cc9cfa8c688427498ec674b8bda8a5c06671c80720d8a42d3c6cf1a0e6907e3d04ec70199c7201c83622f0839a3ce8f3e43890ca3fc8f1608c822a1de8a4a2938ec60a2883a7468c921b78bde2308b9a2b7845a2358945210c20e019a3328c69cfa71185721b89c720d8a3563ce90e23fca29608380668cca31a71c8362711a3563ce90e23fc90b273e806671c8bba15c86e23849d2235a8e6a1dfa2ae2109cb61c79d0d8ccc06671c820e711807215c859a085802e1b8837e0d89a8e6a4971a1c286fe1c49cb67438dc28ca85fe74ba3327498ece3da90e23ce83920fb8e123859d228f3a36b0fe9c9d8ccc4f22f68dd63858b3629e8b2e2638c96340632b0199c720d8839a3cc90ea3d88ece74984f25ec4ec76a39a922928a4e7468bde3b14dc313f9c9e10983d9165cc860518586436847d15cc57221b86be0dfa36a16745738cc837e0199c720d8a426183863618e9d0e727a3ea15c9d222eb8bfe0fe83923cc90ea3d283ca0f080a613f851a7099cb68ca9d2915ce3d611685968faa42618d864218fa3320df806671c9a8e6a48bc217d85fe73e9c460c082fe0839c0e16a8b662dd8b822e38db22cb8dc274688768f888ea902896e269895e22384f2362901a12785723ff9cb60758f060518171902cdba6a39a921b28ade2b38a76234825200689698f8dd1a703845a7439a9231e8d7e3628e8e74a9d262698e7a39889766954dc31169d0e6a39a9223f808e22f8c7a2638d7e3a39d2674a884e3988e7a68b45978cc837e0199c720d8859616aa35e74b8bc237090df8f88399370cf3e43290de0199c722f08d9a9029cfa3708e621e784f27494d233568d7e3629d2a7498c02320851a39e8d21165e42618e9c9e18d9d0e190863e183a3320199c720d8801e01281fe0838596711807290a9d2e906a42f3758a4a08c8f164328f3e5c68399906c06671c83622d88b9e2f3839a7488f322ff83fa43a8f4a906642b0199c7201c83622f0839a3cc8f3a3cf90ea43890ca3d28efe3c582322928a4e746894a2d88bd27488bfe0fea41b90683c213f9cb5252c06671c83626a39a9223188c225b88fe74883fa252800a0609c0d909e3320df806671c8362168859e2d98b8e36a801e07f820e74b9c462f0807217f839a3cd8f3e43b90ca4258f1608c822a2928a4e0a29d1a1b788c20fb845a10988ea7489c9e2ff8c3d8ccc4a6908a33273e64230199c721309c0d907c4fe1ba847a11d8b5200283cd906c37e0199c720d884a200e815216b9c2618380a60f2641721a856d3e7cd5e3e76413236804d903c146060640b366806671c8bc23998dc1901c8762938891900c37e00b85a58ffcd4a0c789b606763fb0df8b722e083ea00b85ad8fddd2a743a293322a2918fbc02a00e83ea2dd85ad5c6c06671c8bc274b806671c8bae5c663eb0199c728f8c06a70363c70d88bc217d838d3e7cc823334ecb3d88f4a11e84762d4800a0f14ec726388c5382cff21de4587051806671c9d0e0d8858611f847632186ea8fa9d25161cf320199c7201a83623da8eca3e785867278e0a0e6838a2f08bae0fca3e274b4e0b3da8eca3e785867278f663b18f4e42a90063cc84660199c7201a9d0e6a39a928f19d2613e8c862eea28a0fb83f20fe9ce6748886e8f79d2e17485fe4359cce7119d1a21e8bd20238e0a3988cd625b88be23f863e0a986dd8f7dc9e0199c723cc806a2eea3ee8a263c70199c720d8a3c674ba3f68a28b4a2eb83c2748861a8f763f70199c728fbc3f20fea3e35c69ce58f6cad22b363c7019a3ee71c45874018f32119806671c806a7439a8e6a483768f19d223048586) (ReplayFast.packedGroup 6 0xd88b4e3c0859a13c86fe7499c0e2ee806a0e48f3643b8fd21c8885e8a6894a08385ea8d8459b0029d320199c720029ce673e85da703806a1fd85993d9c0ba2b34f032d3860e0029ce60199c720fc84a60df885e1c8868e8a68ece1b886fe73e8f023c6e3ba74b4f038f18e663cf877e4328ff53b3c20e370c37e1674723739885e0199c720fc952614f95c63ac95c90cac7220ca88212d3c00a739806671c83f214d88661509cfa1768b4e5464d9f3ac94092d3c00a739806671c9cfa17683f20d593f129bcc06351494b00286ae73948430d88bae0e387f71ab8f3643b8fd108cc23270341ff052850211f407307f820e0199c72711807273985da367472f0df86560f7423331f857272d84a60029ce60199c720d8806a051823274984f23239cfa74a85da1668f3243a8f62120847e8a486e21419d0e72786568fe459b129800a739806671c83620e6838a2eb83f27488b4e7274233019857232d84fa71c8bba01a8b82129800a739837e0d8859a292879616a81fe0839c461798f1a08c459b019857271c8bba72d814601a8c7e2e18b822d884a60029ce60df83621cb89761669d1a007808e71185e60e68f3243a8f6212086e216a47832b78c7638a472f0199c722ee806a2e08b620d881823bf90e23ce839a17aa39d166c96e25da38515cdc0e1369cfa12984de7498e6a15c458f03283e115cc06671c83622ee806a0029ce673e85da0e68f3a4388ff274c87890f3c3620fc851a0f0400b6a48572166863e18d863a1639d0e7278dc200286ba8aa83ce21085421e084fe1459cb6709872e12281be0058d211e0c00a21085420f38a6e6a4859a18d857218fa2aa1ae883a3709cfa18e9c9e743858e18386e22529cb61cb84de1229d2639a87823fb8d2243a80163fe81be1fd83227094d230948cd72cd8311252dd0e0199c720d88642161d0ea1619c0d210ca6e6a4859a18d857218f800a8aa86ba18e9c9e743837e3c3953a1ccc34a58c46c305484990f3ca6e002883a3709cfa166863a7278636743860e15c86e20199c720d89c468c680721de8ff23fb90e243a8f3a190a3560e69cb67498b9e1cb87321378c9a210400b370859a18e9c9e18d9d0e15c858e164860e0df800a1e186c272d80668c69cfa1b883ce3cc8f3a43a90e23d28ff22529d2e3358f0e5ec4cd7137a395252dc460199c720d88e1274883fa2ff83c20f28f0e026800e137848a4a8804e0258be68a543cf0199c7271180728c683620f346c30199c7271180728c69cfa0d884aa19090ea3cc83cf1b08399002cdc273e859a18e9c9e18d9d0e183806671c836200283ce12984de72d9c0e13f864243a85851b0e3be2f08ecd190cf4a3d8a41d0f3c37e166863a727863637085721e19d0e3c39cfa5ec97be1db97d1002cdc273e859a18e9c9e18d9d0e15c858e190863e183837e0199c720d89d261318f023cc8f3a43a90e23d28f623bfa41e7039cb60028f0e0f39d1a26989765f143cf3c3806671c9c0e01a9cfa74984c6183887a02383ce252825205486c2231c1fa15743cf73e806671c9d261318a7274b85f6911400b0199c720df8572166863e18d858e18e9c9e3709d263c08f3243a8f4a703806a0d8860e73e84c63d89d0e9079cb63d0907e4058bba1909a8e6a4848a0f38516709800a2928896746887a0238a628d2804d002c06671c8362166860e3709cfa1318f023cc90ea3d8863a72786367438f4a9079cb615c848a0df858e7038f3a4388efe42c90be002896e25d9d1a21e808e23188ba0138bd229a400b0199c7201a8362060818600281d633583ca0fb83fa15b8d227484cd70199c722ee8b522ff8cd27488d5a26cc45a15b43cf0199c720d8859a1838dc273e9d261318f023cc90ea3d8863a72786367438f4a9079cb615c848a0df863e1639c0e01a8f4241f90163ce90e23bf90b22ee864226c8f662529d1a26989766309892060876e0028cd62d483cd252c06671c8362023804e026894a0f38bd22ff9d213d9c06671c806a7498bba73e8a4a2259d1a29c9d2e17da3b53c0cdc273e806671c84c62ee8362703806a0e6a3be17d8ecf8f59d21225c87625d8895370c59a18e9c9e18d9d0e15c864218f86e20df971a1c29cb613f8a6e3709d26703806671c83627439c9e13f8ece3dc8ffe42e8f6e41f8f023d990ee4308f6a438900e3ce8f6243a8c8621b9a8e6a4806a05185868ca83928f783fa74b9d2217f90d63489c46746856a21e808e23f8bd207588be25b8179370c86e0199c720d884f2703806a8f884763da8f6e438907e3ce8f020e483fa7488d8a90b856929bc5721e1e426703459b15c806671c8786749859a13184b23e6459b1e19d260199c72166a43e74b8bc215c86e20df83626a39a92703806a910a3a673e870a1bf871221b85a672d9d0e2d98b8e36b8c860518dc2120a32a3da8f723d885fe4388ffe43a9c463ce900e42e85860e490d60fb9d1a1b7808e2b982a62b3a2aa8c480c2013a3760558a6e2cb63a70199c72))) (q (q (ReplayFast.packedGroup 6 0x4388f3a0e3465b743800a7399a9202f80c6709850a5ef97b620f87ba73e96321c3834115cc14a74380720029ce60199c721c29cfa176883e5f842333078ca68d983e9052c232067814a7438572748800a01c9ce60fb806671c97de21288421f397b108cc06671c837e01c8232749a332167cc9a12545730fb819e01c800a739837e0199c7210b9c9e1868f0e15c884a252414b743859e0029ce60199c721039d2201c9a8e6a4814a7498d8a2f28cf633f8b823258c922ce9d1e2cb46432e08cf5167c06671c859e72d8ec6190459f0df8072167819e002951a8a6820e16a8b82125464306780725c2459f002837e0af820e167859b09ba2b5161c0721e745730d88fce3f590ea4328f4a3cf83c20ef8b4a0008395052c06671c8bba06780720029ce60df83620fb83f27278c123c09c2608c857272d8c86052850a11f8f6a4388f3a4374573124802a0f842330199c721329c0d067c00a73980661619c7101cc00a739806671c8362129819e0a2807213684f272d9d267038bba321806a0518232748840e0e48f323cd90ea43b8f623f4847e12086e215c9d0e1f387aa1aa858717985ea711848674b457301c84da72d9c0e05184a60199c720d884f27498c8601a8bba0029ce608c9d2210383923cc90ea3d884821b88f3a43890b2067886615c9d1a1618d6a8ab4587161800a3989d2e36a8be61218dd629782c915cc06671c806a2ee83620029ce610383923ce90e23bf864108cc59a01c84da72d9c0e051806671c806a13c9d262ee819e129800a73983626a39a9208c86fe219859672783f20e48f3a4388efe1618572746864325d818115cd09e15c45970df8656304842e0f7423301c84da72d800a739837e74386421659c9e1428231166c0721369cb6067800a739837e2a88aca36b82ca08385aa8a386fe19886427274587099865a20845732f4887a23f88b622f8ada02382c9121c37e61742333c09c2501cc07272d84a673e84de7499c0e0199c720d8800a73985da2ee806a0e68f3a4388ff22158e6a1e240731299cfa0029ce60199c72176807272783f21c88f3643b8fd2067828a21486b5026cc8e13e40730029ce60199c7273e84a60df836201c809a1039d223048f021cb9c26743814a1428585026c00a739806671c85da067828a12987223cc8f3643a90ee3d88fd208c837e0199c720d88f6e0f7802e02f8b7630785ae7099d2a1b8814a322851212140730029ce60199c7273e85da12983620fb87223cc90ea3d8809a307807274a9c2611dcc8a144814a11f409b067828a73e83ee129800a739806671c85da1c88f3643b8fd208c8f3243a8f0a3d8853e14d837e0d89a920fa802e02680be0329c26052857274384761449d2a37086e21208c7e3218d4a74989ea2558b4d11dc14a0199c720d8847611f86e231f8c8a208a3fe74a457305287a214286e908cc00a739806671c85da18386561aa883e743419f129837e15c9cb61669c9e06780be08c9cfa3db85361ab80720fa423308c857272da3b21fd46af08c859a727857272d800a739806671c8656743859673e85da20f988d08cc37e1669c9e06780be1ab857272d84a60029ce60199c7208c9cfa17687223ce90e23fc80720fa8656743883e3c8407302f8f6e1ab800a739806671c85da1c88f3e4328f163cc90ea3d88b760f48c1e74a8c8a01c837e0199c720d885ae1b8a3b21204f6f1ab800a739806671c85da1c88f3243a8f620df83e20f68c1e195a3f53c0cc1210ba3391abc00a739837e0199c720fb840e8c883e108cc57272d9c0e051806671c806a13c9d263218bba1669c9e06780be129800a739837e0d883923cc8f3643a90ee3d88fd212086e208c9d0e1f3850e1ea9d2a30783ea8ce865e14e8f028d79d2e17a86ad3c0da9200e82160cd81bd08cc57272d84f27498c86129806671c836270381463d884821b890be1669c9e06780be0df865621983da0fa882614e842e2dd8bf63078e7674885ae74a8d5e00e8d1e26d81c5067c59a727823215c9cb60df9a92709819e14285127439d2a1958c1e1cb83ea0fb853614f842e00b80ca3529d2227a89563c09cfa1bf859d3c0c00a73988562d39d2639a8d6a6894b4f129800a739806671c85da1c88f3a4388ff2215a4321e2419f15c9cb6052859a7278232129800a739837e0199c720d887f673e85da2d386ea19587223cc90ea3d88f0a11f84763218c8a1b89d2674a8d763078d4a1cb83ea26d8536026819e0c788211c8c06671c83621c846eb129806671c83621ba4b4f0029ce60199c721fd9cfa1669c9e15c9cb612983620fb840e7488c121cb86eb74385871ba84761618f611fdc59a727857272d84a60029ce60199c720d884f21659d2670386562198bba321806a11f8f6a4388f3a0e683921a7868a629459b15c9cb60029ce616686430199c720fc84a60d89d0e13f861a1659cfa176864243a8f321c8e3ea0e24597129806671c836213c9d261659c0d166c00a739806671c83f2129837e) (ReplayFast.packedGroup 6 0x2a98aca38957273798c4a3875723822a0ee1749f8d5c7cace3878c6a239477b2068b421de571b2d1a2a93e4d0023e457170ee86315c4d0ce3e2466f2558b2d19ac66a2b2866d5c3c24609b8ada0b1570b2bf8b021cf4c7f2d18c7d197c816197570727581c958cc11a8b3560b8b48309544c10a03f804d3f8c6f63ef90fa3f853eb28d888a2944fbb4428fb94a8cdee37d8b9947dcb4242e880e2b28e8d47cca3a8dc5047433904543dcb46206a2a93f3c2da3f350eb2908b2d438cc1231e49f328389f1437cdea3894fc32d18fc142fcb4620190be02a833d42fcb462018fce1c882ea013509f02a812d3f0c7fe8aa4ea70468c7904ec13a3a997293c7d0e63f047f73798dde2e6413b1fd8de204e97163c78e262a98ae6544909e3fccb423fc4f1f04e97163788b421fd86d65448f1e3878aa60d2960a3fcc80e3a38b2a0cd4f1f04e97165c286d65448e1a427813a5c5894a5c48de22d087f647c91f62038ff25c797261d88dbe3c750bb2d0880e8a7509f0d29609416ce4a3918b99415ca423918db5408cb42393881a3a64a7f28e8b3229f501728e8a7d403cb3a28089562684ffb2f28cf529dca3a29d4ff328e8b423a38e962bf8e4a3918c0629d8bd22e6413b04e883a2d091f247d83520d6960a5448f3a0b682668a7833220681a23db879e0c1413b0d793e904dc1360058139210cc5a2104f2f3018bca8f947f71fd8f2e58247f73fe87a23a9972a1fd8ff25c5894a21c97121af970e1f397053fecf2e5828ffa3fc97153fecea65ca8de22d087f647c894a20397123a3887236986be5c9970e5c285a21d88ff715da1913fccea65ca8b421fd91f247d835a0d795124fa82663ce82da8be81a23db83053cbc3525c597260d393ea1568f2d3fbcd2634b8b993f4cae60b1462f1a3862d3f3cb46201827e0cd483f2b9883d3e6c2da0c44f3b09ea2fd0bbc2ee06883312d3cb4e2964f232b78c6a38b4ea73a8972538cc6de38b47f75c98f3a1fd971638c835258247f738c960a1fd971e5c98dd23738ad647c91f60d28ea23ac95125ca97221b58de22108e2d38cc7f65c78b365c982da3a98aca38c8f225c98dce47c91f63a5878a34b8f2f3ac97213a9e29e38cd72638c8f2e5c54e335c9883a1e7881a3a997291fdd1f247d87f65c5835a0d4835e544960a4fa8ae60998b460b6a2fe8a7a2fa0688f6e0b182c21b2810a0138a4608686fe38c4f6f09082360134f6323489453d2d0fa43d47f71fd97263cecb423c847f75c987925c4970a1d38dba3c7960a1fd834a5444f1f0b68f1e54482668a78f2f2038f233a897293c7ca360898a5a41890823ec8ea25ca880e0cd827e5c3868e3c6c5761814f0f41590fa4084f0b15d86f53b2cae63b1c6d62144e0b439905931fc81209fa2a92d3d05643e8f1d252ce4e37888572d088023a3485309982c5212cc063a248433788b423128b9a3928d263a247f71b58ae63a8972a37887f520fc26e0b147f72928b4238b8bce3758e462198e8d1e2ca3a374a2da2e647874208f2d1dfc26e37e86711dec2668aa472f2b58e251c8c2ee0cd439301e83911bacad22cd8a791adcb322268a791abc0ee3d290ea3b946633298d45197ce4e37e8e8d196cba630d46530dd8c268f4458f0dd865a1948ace309858d196c3760f78587379a3c9120cb822e2821616a447b2e28b7202c83e10f3cbca33e419f1298cf5052c61a30083cd01ccbda340400b0029ce60199c7201c814a176819e1bf9cf9052c06671c9c0e01a814a01c800a0d8847a1b8871e1bfa42672d838a0518f323ce90ea4388f623bf8ff21208c7e3218c8a7499d2a35d909e73ea43274c877d11ec14a002858673ea4221c88f3643b8fd274c847a183894911ec58673ea42205287223cd90ee3f4800a3b38479165c15a2cb458701c8866161447b739a29a21786b50e3c37e8fb414b01c800a739806671c83f21039c9e1659d2101cc14a1e1814a0029ce60199c720e38072176879273e4073052847a0e3883a1b89d0e01c800a739837e0199c726a487920b99cfa1de8ff24388f3a1c883f21039c9e748865e3c09c260d0832258d447b0e3814a19683ee20e86e211e87223ce87924388e0a73e447b0029ce60df806611e9c71196c072196800a739837e0199c7211e9709196c00a739837e0199c720fc840e7279d2230483dd15ccade2b3438f74380720029ce60e3884a5f8438f0e39d0e01c800a739837e0199c7217985ea1769c4674b9cfa8d39cb621197160fc840e7279d223c09c2614297bd0e3c14a1b89d0e01c800a739837e0199c720d89a8e6a483ee15c9cb60e39c9e3c38eca43a8f321c885e617a85da7119d2e73ea3ea1c4870e0e48bc62ee9d1a749808e263a2e50e3c3ee10b838d11ec5e617a8f1a711438f0199c727488bae15c9cb60529d0e01c800a7399a920e3865e19888465f897be1769cfa1c48e8e61287f28aa96410e3c6e2743800a739837e0199c720d8865a0fa8c1e74a8c8a143847a5ef97b63da8686)) (q (ReplayFast.packedGroup 6 0x6128de2749a47660d888a294905240ea49e3a28afe2ca8e4e1e7830d927cd0a34d983a926c8ce26e64972b98c6e1b68e2d924cc6e1b68e21923c8c22f789a9922cde238b648709982ee3ce8f6d920cde23a245931648db591fcc662e6647b2fba3458fac2668be489f6108b4e227811a048855d2d6caca0b34a6b09982cd227cb4e2b8983e611889e60da47a2d6905240e8c6a29a8a1e5068ea20d3984a5908de2099a2fa387818a8f0a3ea2504a6b2d38ae248e8c6a251893e29a8ac62b08aaa2ad88d2235a3c25c7647b2d38ae20b08266590a47e287a47991fcb4e2b882c22b18c6a251489f2d3923648e8a122ce8ae291d8c6a08d8242251893e29a804e8b48aaa2ad88d6227895e0c48b2e8bb879d91ec34e50664772cea46991cc26a8c8554b2348a292d6c21e2d64b4f2d3941a0d5954991bc25a1a3829d91ac30a0c682e61e7646706ea2f9918caca0cd645f0238309916c226915cdbe296645309f8dfa2078671913cb2226b644b02a8129911c81a910ce4e3a364334118f2990bc94240acac238b4a9302189a523eca9240a88f9909cb9a908c96234a89e5907c07e04a640b3c38a51277e2da27789698ffc8d227a63f70659ee18fac8ca234a3e98fbc95e268507730d907642563eb42198398f9c08622e63e32f68cf58f7c95a2cb50cb0a090c98bfcb3a582411f0478ade31da2fd8f5c88a295897a8f4d0364175cb72229cb629563cb0b683098f1c20a0cc63bf09c804d8eecbe622f63b700285b671c63b325589e58e9c2da8e7cb360c2639709c8219610d8463ac98412d6dd262964b4f2d68b4d8e1cc1e0fa63778b68d492d6d8463ac855661040130048b598dccdfa3a363272f488bd8b8c0928b849bb25489b98c5c08e22f62b325589e974cc98a2cb5cab2f488b5714cf428de81855c5cdea38a510b234893543ec07e0218a7943bc282439c0b62b348af22b8a75433cbda2f78e1e2b08935432c276013478b373878942fc27e42f4a6b0058a6942bc37a8ac50a72b89ca9423cdda5c5508b12f9c51420c5fa74c49f32cf89f10e4cbc60e4459f0dd859d41fc37a8c94f9f2e88f9d400c37a16741ff0d981fd225cbb622542330de82312efc4068c5458b0de8bbd125c37612543bf0d983bd0dbc36e16245830db85810f1c3660f143c30d983c111fc36a11f488f21d888d224c876224439b0d88399296ca362964a5328d8a510e5c3620e5438b0d883893edd0023ed4aef4208aed41bd08241b507743b90753b0d0ee3b0500b43b90093cdd0ee3cd507b43b90ad40dd0ce40d4f7b4338f793d7d0ce3d74fab4398fa941ad0fa41a503343e90313e9d0fa3e9507344290713f7d10a3f74f7f4428f7d3ffcffe429501b3ff90193bbd07e3bb4fd74328fd53c5d0ca3c54b5b4238b5941dd08a2d64aef41e8aed41cd0722bb506b41d8aed2a4d06a2a4506f41b8a918d9cbfe0f2c3660f263637338b82124803a16a463f36a821218f85a58d7c2da8d5c2660cd484b2d0884971fcae671f5c9f2b89c9d1c8cb461c8483f1b2883d1baca3a1ba44770da84751b0c37a1b0633b0dda3393cecb463ce62fb2d1a2f98d4c37e8d763333079abd8bdc37a8bd62bf2d0a2bd8b1cb3e8b162bb0dfa2b9354c37a35448b721e88b5230c87a2304db72908db51cec37a1ce421b29182190eac3720ea43e70dd83e50fac3760fa44930de84910f8c3760f843df0dd83dd0f6c3760f64a8328e8a8129eca3a29e496b220896922ec87a22e48bf21e88bd27acb3e27a48e721f88e5128c37a1285ccf0de8495127c37a127449b0de849927bcb3e27b49e72cf89e527dcb3e27d4e9b2d08e993a2cb423a24e932d08e9171cc06671c400b0029ccd16ac37e16a45af0df85ad169c37e16945a30df85a18a3c37e8a3433f2d1833d0cccb460cc43372d183353a3cb423a34e972d08e95415cdee4154f030dd8f018cac37a8d463230138f6e09882c174bc0862684b4f552813a8c8834a0d59642506856274b98021a68b4d74be2aa8ca4b4f04ea33260c80e22d18f3a48d98022d38aa68be97be0f683ba82b81ee7234b4f6118ea274b984a60f8de228d8e265f88dba8a982262d3634f2b78c6a38a634b08783090d0cb460d063332b78c6a38b8de28cad84a3a898458a7cb468a7632355298463a8984a0d296428aa86dd8c6c21e8c4cb3a0c262ff2348a0a25162e700b82518adcc6a387433b2d183398aacb4209f881e8a7484b37d88498a6cb3609383098a5caca0b162932cf88d22b35d3317b85fe7fd5d2f2b5923648e8ea23ac984a6108de23898e2e37388410bbcb460bb5d2b15da085749cdbe5f85cb73c388f106ac1a206a804d72aca1e04682c22b18945409d0e64095c9f099811a0b05c7f37a86ca38b5c4740e901d295ca362955a9323388f93e2d0ce3e2852d3b4cde23894013004907e3b4465f2d0865d624cac60b050634209061617dd3671f83fa72a503b442903949fc37a49f57171fa97155f1ce1e41588411adca3a1ad572b) (ReplayFast.packedGroup 6 0x2d1943e59b819263858c7631819250c66bf3208cd19aecb422d1a6ba62f87ca59966bb2d08b461eb87b259d666f2d08b46947967699b98ad9adcea263466b301f812d9abc0b20f866ab02c83d99a9c0b29a8cc120f8669f076809e0395623065818e58866972d1a6969a6c7ca1ef87b25a566972d08b469a599821eb96a59a5cb422d187a61ee96b59a4e52e05c668f1fb87d65aa668b2d08b4662c966a1f898d1300c0a230066871f499d19a0cc1e0f8667f2d08b461f187c21ea96b54f1c0a20f2539b4e693c599ec0a61478c0199ccc8299c667702c804d99ccd6239a8ccd99bc7d262f666b29ca60d999c29a0394c0330083c5947cb422d1a51d998c152354665f0f1a65b30e8ffe3d666574e694e20d593c54e6c34a0d39399994cc1e8ce438b01a8389993cb3e2d1815202f81d1992cae638b4a8f17785e680a462b2b99539189c62a2a38625991cade2b98131081c2a2081664301b888e8cd817598fc05e8a2663b03280be27a663732684de1b066332eea62a8d68cd198bcc8e3078d722758d4998ac06a8a25f3798a9f3617c9fd198ac5c61709ef5989c8ce26f66230d2835257046672b28e8a3a38c1e19983e9987e61e7d59ffe173a181987e61e7d085e67f8661f16d85ba7c0661b98685e616e9fe9986e006173a185985cc8e33c4d3334c88de279661306da2c9983c9262f48086230660b2b1890e0b050a704690a60b08c5e2b1a34624e420b2f28bda387414f082814e013660709f88060cf424b2b6810a09282c1980c2468e765ff0218bd224988bd97ec4e296e65f70ee87ea82960931518d45728c24629e5c77728a0027e683fe71d5ca382483f21029ca1824dcea0fda0b1734dfda0c89e51722dcd210483fa7225cd382483f673465f301f813197bc9ea3525db397ba5f284684c276c65f312a84ae77665ef7ea9fd612d9d7d97ae5ea80684ae78465eb12d84aa76465e78549dc21309fbd978c20e16b65d7978a5d676e84b276165d712fa5d5978de1a80884ae8565dcb77284b61309fc5772ddca12a9d99977e19677884ce87165db8339f9a12aa07953dd4f6976a16612d9e25976c4ba1339dbd53de22685284be782523348a922e15d92314f4d4f60d5834a4f465d71329fb1974d0663ed8609973cca6733410f043810201365cb1109649849e12697284b212b9de5972dfea12f9d7d849e1267ea84ca76c65c71a29fd196fe5be9709ff217b9ef1970c5ea1799f4996fe18e7cd85fe7f465bb2f883a596dce923a58df641665b306e81b601365af022809229e65ab2de8b8635265a72d88d49968cb3629d57eb9688cc232f97e9968d94e33197f92bacaea0c9659f2cda549966c37e0de87364a565970b98311964c5a236c8dae3a3658f2bf8b021d0658b28b8a2a1adcad21ad431b2cd824e0c641ab95c81a98bae2d233541ab06a827b95c833e0ce827a8ba65874a88e950c1c3062c083192bacaea27048573938855960cffe3d1657f2ce830d267cb22267657b0bc833995dcaa62b1894153dd4f60d393ad95cc2ea09c83358e5c2ea8e5656f09c8fc1938c2da0c34f1b296a4e23c6656b30e80ee959ceee42865632758a29957c95227063bf09ea3bd956c53633f65572a88aa63fc64632c08afe203a462954c80e3a348fb23388f9953c19a90ce4320c9654b0b987920c349832228981951c34a5606543542a53f0d593e194ec3565186537296a4e2181653315da11d94bd86a3bf652b938a4dd847c7ce11aa11d081c2060a162e7005a2e5949c08a948cbea3c4651f945a51b94687f21f79695946d6621f898a1945e5121f587ee59965131f987ce1fa96b5943c01a00e8251942c08e8d14c0f2549cb635aa3d524ac92a2418acd302cc0e3028acd3c6c75e3c66507580834a5bf65030d3834a4e964ff519835656164fb2d18b4220d64f72228a5593ccdaa8a364ef1cfa2f61cd64eb006849943fd0fe39c64e72ce8311938d0623ec64df1d88f1922ac8d228189451bac8aa09386e9936c6be37a8f21935cade31a8935934c6be43764cf054804d932c9d628b64c732984998e8cc9a8e8643390c89c5930c8822cb64bf34d89e592ecc0641664b738b8e4a391a4b33018bce2e664af4168e8992acc8e2e6646b37e8d3e6116383006a3818f4ce4e1cf63832cea381749cc7638b584b2ce8b2d611c80a4168e8d610cc6e388583f34f8d3a2e6583b2398acd260ca528f4898141cce3e41c583777e85ea76458332f988b5608c95e26b4b4f09a812d227c89e2d382462cda469600ce4e3a657e323489e55efc26e0b3564309a82c1506c11a0af489f227984548eca1a26a52373778db5227d8360879842227983260f8ea26128de27498a5a414906640e8fb648d941a3a252372d3923a48d97e22b98e4e3919822210876271fa48a60086823c6541b2d3923648e8d0a34d983a5ef88ce271819a06596429219419929caa22b282c1928cae61b6a296925649f2c989a991dcbe62305837610889e60c983e6118ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x2de887e2e188829e3688f1378cfda22c0aa06f688754a80de4ed647b024a479a20c8ba023830535ccd723a2687f022a389a12c08aa12687b2d88b66396687708385a9a1cc3da0f780c6161686f05784a1a1acc9a127684f1e68cfd713dc4ea1363272a88aa619d5483245a32551ad4821f887ee51a686702a8125a18c86a3a3685f884a0061049ced713c2920a69c4d09dc66a19e827616a685b963a549986e61a7d69f0616d9f45a15ca9a2cb68532d98b8233c684f7d6828e73b684b2f88f11a11cbea8e2684323889f5a0fcb362cb63db2cf88d28f6683b200a2bda0dc79a0c168330d593cda0bc34e4ef4cdf3378b99a0ac3564f96827550834a58e497f332816a25f68239219c9da07c35657f681b06ca2f9a05c35651e554b250954a24f41a723481a5a04c0b204b67d327b89f62348a319f1cada9f446fb11a86f99a6c2e61e58311660c7ba1eb99818a1e69a9f196b57dce2867dc8a4e89d680f16a867da02c23e093804d1d5c7521d687565fe68073318cca67968030b883119ffc87e28f8acd9fedca22b6a3ba9f464732a9a471974e5d2296421b09882198a5caa28a540cf09a80cd9fdcafe2ca83099fcc2e225981619fbc37e0dd86759facaae290a7e716a8675624ca9e62467c71eba7c59f8c94624e8bd28d167df0d4835e4f8640b0d783524f648f30d783524f340fb90288f103dc0f600080f941cc2d641c424b728a7d2092a3b9472d1c6472804d9f6d1e647a804d9f5c26a04182c19f4c24647c67cf282a3fd9f2cdfa37b85a59f1c7a61ec96a59d2c3520d7939598cc4ca98c66d30548491277cafa27750cf2f290cd9a3cc9a9d247bf1efa68d9a2e6d29a2660b09c83312a3c5ee2a365c32a7a609946c5b697065179468e76945523b2ce92398a9c68e8a961df2d0a1dd9cccbe69cc46670318665081c0ae0816613259a611972c08297267c32cea3ed0e4c3620e4459f137859d225c06e2254e9b36b8b822dd8d4a36c8e999efc2663f04df737d8dee4168fee3a463db28ea3d99eecb2e277c15627767b702d890223967b30bc83319ebc2660b382ee54467ab254a625877ca3e21f8ae63788acd4d7e1ea77b89768774ea721e9ca22e38b6a3758ea5491d246496935e33193819e9c57696f65a30458c79898cb862daa7a233da23f21e88822ce8a1a2684ea71b58ae63888e262b28ea60b35e2388fa26225d9e214d6cad696852474918cbe3329251491d35a33092459e8cb3a9e563d31e482e6200a3d174ddca22e38b6a3755ca32cd9ca1617dd3661784061049fa19e7c6d6378a6499e6ce5a2cb679721e888226b679396f9f5e16d9f099e3cd4627d605b11083a94a3c34a0d39115343cd16343928d74ddd3684283f6816677f287a77d9e2c5c272265eb21e887e2b88941979e5ea9794ea71178b7a2da855a3a967870e0a5d61319dc99e0c7262cb676737ea765728cada728677f21e887e0468ae224e677b283a775429cae24296777220887e92f67632878125935c87a21fa4d59d5ceaa3ae8eb22e6933a9d893929d5a4628f267572d0887a378a7569dbcad62cd8a799d5d1ea375a7562b9834a46867579d5a76d9dccad629e676f28f804a21f80362b38e261b582859d8ceaa3ac8d5a9d8676b2b98a3e21f8dea9d9c26e2b367632e680260129392378a76209191a20d5834a45591ea20382da3a5833a06ca5a99d8cdd6094a75f1b58ae63b4675b1b58fd19d5c6be38967530d3913d9d3c34a475674b1378cf99d1c6fe16a65c715da5c59d0cdea3a5673f1a283ba820673b3c485368e267374c6888a4ca41a7069896627a66179858cf23248e89442ca06442673329c88c191fcc5691f66ef3018c9e2e664b73a5a4b63a3666f054a4c54e7c34e4e753cb0d593c9947d6560d295516cac34e4ec548352787d2520528b2d08b46947a66e6caa5121f699814a1d2864a28b996f6cc121078bd60ea9b5b00583e16cacb422d1a66e944a51e5a95acb5b3834a5725ab71249cce0069bd96a8c34a54956eb06596e96a5e6ee6ad9aa21319ac969ee3c224d4db736d8b9932cccb22e64bbf0d98bbd69dda7a6bb9b2a1019a7569edb5a69e83fa6a55b5b0fd84126d6672f02c81259cacabe2a682c19c9cb7212667232c48b0e2d08b469c3873d9c7e58230d671b0d694e19c5cbea0ea5bdb2d883a96e0db166aecab62ae8abe2a69bda6ae5aaf6e09aae12c9ac96e0c4ae1329b819c4daa26bd84be6cc670f19188319c2c6469c1cc120f767033ab98859bfcbd6114a6fb02083a99b6c43a9b666ef9bb84ca1309bcd9bdcf423bb80e59bccb7233e66ef6c384ce6cc5bdb1329bd99baceae69a66e79a483999b8d6c622296b99a5cb422d1a6969b8a68e9a1e6865b466e39a58b422d1969a666a6df1f89975422cbb642266db30480b20f966d7321847d9b4cb4699fa6d21fc87de5aa66d32d08b465b487da67466cf0d396cd9b2cd0e63966c730783dd9aec0be0f6667f99fa6b99b0c7f267458e33a898f950fcb3e) (ReplayFast.packedGroup 6 0x2b9914a4518de22d0a9be2108c4a516a9ea500a67236aaa1650e6a8709fa29d041c26a041a2cdaa0cce22e66a7f2f28e21a9ece4e1e7465b35a8659a9dcde23a568873aba482621579b304a33932cca3e2908b162c68cb152ee8865e680e203594b9a21e8865756a732f488c1a9bcaa6193a671a9acb7231e6a6713a83a599cc6520f980c62b3635b131a6728d68399868c02a006812d7d2c2ae0c145fb17ea1a2a9985f61709f4917eea6a17ea02a1759fd517ec5c617e9ff1a9adef27be85ca7c26a678689f3a1749f65868c5fe17c85ce86865d700a801a0495dcb9759dca13384ba75e43972eb8395a98c3f20e56a5f34d92a292b6a5b1e68f99a95cc460878a598d2cc468d24b4f02aa6b10b1c2c62d382bd092cada9f588b2092659f091a59d08ac20208a48f323c96820d394519d2d3a60d79579552ea4e5528a316cae74a6ca94f9a94c8d62506a4f2b78a31a92c96227d6a473708ece08482c1a90c97698c6a3f05484a10d0c81a0bca4428af8aca99b8341a8ec26642e6a372b986d6a8cc2ce0b1814f02a807e0536a2f02083ada8ae0a281a84b67694f8b44483ba3e26a2736a85a18d2e34a93d43270b5825e1f48325a2fcb3a25589fea2f62cba378b3628e8b460b68f3a3e6a312a02879a068895e8b2a9f22cb6a232ea8bbe223900a3d361f332a849d863e1f27fca1a2176a18d87cea2280a85b687c6a2316c85c28036a1f1fea9c1a52c2be0b382422ac8abe09aa94951ec34e51e698b0dca98a9ce64c32d182da9306a1b15d868a8206a171a283ba15da081971c3869716a131d785760e19fd5a83c2420c1570f1ae970d938e35e9388862214585b2a88ac23778de6378985a31a910a2818e2221ea4222f98b9a4978ea24956a0b0ee852d616cde26168ea26156a0700a83e1a80cae638969ff9dc8dd5a7ec0b210881317bddef6175a00da7dc2da0ce69f332a9ccda7bcda6a1e8dd5a7aca3a2908dd5a79c2da1e48311a78c65e37e84a232a8e89a77cac60cc4ec33938e89059c8763d38f564028ec23bb888e05980eda76c2e634869d70158ba225da9d323b888da73c71e35469cb7d39f5e17d9ef5a71c6d699269c31b58ae609b859a20f8dea71fa4d2121a6a7117a6a619d69bf378a49532bccae12669bb0a08671a6dd8ce3ac98c9a6cd9923ac9995a1bd2ca699c26e37a9a659a2cea26655a671b2a7ed68ecc623149059688da223ab8eb66995a236878ea268859ff68e8ea23ad99fd99fc02a128628791f8e2d22bcdd22b588ad660d9828a149df2c989dd433cade433459337c8591982e67e9a263fb0baa609195ccaea1b438f195871e0e3a3fa128571f5c9971d8bac31a8ba584737e9845a6bcdaa3755777035977540aca9e40a69ab3078661a69ccea26b657f0b9879695f5a636988eba6875a5b6968eba6846967a599605a68ceae4e35a3b67e8eae68e699f1a8868e665699b8ed9ce5a65ca4609469932fa8dd5a63c04a0098251a62c0262e6579b50080da5e669872f58999317ca7231769831bf8679a5fcbda375697b2918a4216969773788ed2387a97331b86dd68ae97268b8eb268a69733aa8ea2689696f3a895c965be96e65c8eb265b696f3aa8ea265a696ba5996023ac9605a59ceaaa58cea257f695f1a6908da10c956a104a7f2b58a7da56cc6a24f4c5f8f889ad069ca0a0694c4f3178c4da55caa619f69531f69975313cc4e2e6694f286a8c1930ca3e930694b8b48b2da51c1da785694326b89a62558a2da4fc75e673693b2f989ada4dc95627f89a919bcb3e19b693306694c5a4bd00a4255d2f74b83159cccb2226a8a122ca8b229cc831543acb9a8bb90e9a4acdfa2028e9592fc95627fa4bda49ca0e92f692323382d6953691f748a04a0fda0f9a46cb260c269172378acda44c2460af4b5b2a88b59409d042409a8f137dcdf63a3690f88f9331a42cbde8d169070d295b5a40e30a05684992a0d64a48f824e2a068ff0178bba0e5673326b98a3023a7311eec7ba628501729ea3ba40568fb0229649660c7ca66068f7022a845a3cc8ce23d6433233819a90c68ef2088e8da3aca028ac68e71f698d1957c19a95755bb0d295b9a38cb7233d68df0b9a8dd1cecc9a1ce68df1e4a4e574bcb3a2c99d2e8b468db2c9831190cc7da345a431a35ca1622689a13d9c0c23d9648f92389a1639d8e60649441a34ca1a26958a31f098a1a33c95628089a9a32ccca32f9815590e2e690748b39808ada0919ca20b882de22c804e5449641a31c2e693968c31e7a8bf33a89a9a2ec9e22b366df1fba6dda2dc75a513580337e881660068af2f788b59f5cae209186ea9f59ca221ea8ada2cc7960c168af8b4a6013d4cf523bf68ab88b897678464132d78d4941ac87e9044f2741a8f258c2e30a42b46af2ef80a21ab689f2bfa89da29cd52a1b82e22cb68a3411905da27cb2a0c5689b87c85f28035f377cd9ff685e85ce7d36897a1c8b1627d657795d82c19e6cb8e2e188829e6689322089663db678f)) (q (ReplayFast.packedGroup 6 0x8be86d60b380aa154a6b20bb8ea6ac09512a2ecea24af64672b98de24528e1d727e486a2e49bb099a75a0449c9e26ea465413c35e64b49bba96904e26e68a30ee8419727c2662b982c207aa2f9413ceb6a2e9c9ea28997126ec2663f486da20fa2faa968ae6062a35e1e882da2d1993e640988e5d48de29fd830a2bd8b3a9208ace64a8d0a23289baa828f933e4904da96c26620fa35e39d88263ab8ea2a96646764b835e5154ec73a89939044c112099a2fa06da4663a88ec6ac0d2b64ae8f6d3b1c1123ab8ea23b18e76099a35ea96a75a2096a5b3f099399ebc2da8c464e32cd82462b6a4e13b1c2668be81b23b1aa5a3b182668be81b206da46620f8f6e0d791293b1e35e20182668be81b6919929e4a68f6e20f4113044a7ae2b882668be81b2a3281b691990ba4af8f6e3b14113ac0a7ae2b882668be81b2a3281b6919993e4a68f6e0b08112378804e291a291ac0e7ae2348ae2099a2fa06ca8ca06da4662d1ab023db82c2044804e2918ace378835e5196b03099a2fa06caa5b0d791259ebc2668be81b2a32a35e9eb92be449880e0d79299a32e35e4b0912a203835e4a767af099a2fa06da4663dba8a29eb68bb0d79461a28c2668be82da2d18ae6378a7f60c2a4822bda8b99ebe35e099a2fa06c94660d7a7ae64f6817254a8a226f6473414903a92659b3378a44166bce1e389a47e1b759ab378a445669cc76abc47833788781667cd1a39f59933028c790b7c2de66b569f3288969565c8268d742df0b78eb666442df0b79596440834a5a752db2b78e2d4b5cbd238751030b795964b592da44099ae3a899b247daa763918e4aa05a29e2b28aa6a7d82da06a81b28a68d4a65ecb5e3018dd6387547b2b7a291440c80e44042df65e969e0b7947965ec26642e910366c8ea266b48b32ceaa590b7d2d64b682de22cab010b7d9a60b78b3666a8542440590b0988fd1506e4720b351032b986d660599aea328ea266c894a3b4997a36e876638f8e7244090622968a52087888a506999d0b7d90a0b783120c2a6021d387921e6821e66a997a66ba8ca38f8dbe39c91024188a590b7d2d64b68b262ca82de0b895121b58ae6a526b034b592da2cea8de65eaafe5a786d62b9ab022c98b2a0b782e2544a949ac0cae61b599aa6428a360c2821e66b8dbe2968ea241499b241c8b423b48de2253aa8aa7a8dd63698b2dabfcb3a0b6a4860c26afb22ca7d69fe6af71f78d1a3908e7dabccade2516aef2758d4dabacb3a9a66ae72cea8da26b6ae3963a59558bcace24382cd583d3ee0d38356583a35e545561758b87de1fc87ea5858fce5d8562f5d2940e5df834e1f3962e3f3976dab7c37e0dd8669ab6c51a39e9749a74cbaaa7466670bc8e4e20687418c7c1e69995ee707981712d4d7f2436a31e2d481fd7b6cab62a78ac62aa8c0a117890e31e5ed71168c790f1e15683385027b143830e09f96101a91d0e0c382104a91d08bc22e0f15c2b70a8d827b49ed970adee67b588ee70a5ed370988ee7b4603f10488ee80f6ad74528d9552dcea252d6ad337a86ca2b99c7e3898bcea6b62cf048a2cdab3e1de4d0646709aa465ab2c5b68756ac729085a9714c45e0af569702ca6b1598c15607147bb1329c5253247a71ee87a65a587aa59847a71e987b659963378cd8181990c8ee99067672d0a765ab0c2da47591d28b46abf09a90e51eec7ae1ee68e30f982aa16166e705081de1328bba9b9490b2d7a8e102dc90a02d88e5629d8b259a87d26296abb09b82662086ab730b8e1daacc65eaabe9f29738e89aaacad6230457331e8dea15c67af21983058f1c2660b3a7ae07aa3c5aa9cd7e4526aa30918305aa7c7fe20185ada72c40a0ff9f89a26e0ca0fca019420e9ca420a899aa6c5f67f46a97172a18daa4ea9216f85ea7f56a937fd85d285e6a8f111a37d8aec20e8a387fa16a57e32028dfa1dfa2ba3a34d2b34a97e1aa2e9c62f3a75da99c0fe04682aa60e6a372b986da7494d7b35e9149a8cc05a2e988ee2938892a4b8c3d193c2ae19367b30b9871a8c2654f10faa65534c4ea972464f01f845607aa865163e872193858d533c70a16a54cb2ee84ca98a54ab099a7b1524c6be37a867151dc26e19c541f1ff887109cea8a52a8272252941d516c3ba83053db233a54d451c80e099a3560cf8ff22a8aa3109cea8a52a945a53282724518eaa53453b7a8d833d09cc272aa294aa4ed8fce0d293d9516c272aa294aa5168fce4f6545baa294aa09c8dea1af834a4ed826ea80a9c69258c4a3168dd636a86760f880b2166543b37a86be09baa02a71a49619e867231283e200ba35109cc272aa294aa451941d09cc2724f6834a4ed427309c941f5348ea25334273524945a51d82daaa294aa15d90ba2038272a7d8dc291883121e6941e9b4a11e50e46fb38f87661be6a8b3ad94cd8f7e3de2e6540303283e1452c842391a481451d14a451a79e9d78bce50094766118b76375540353394023ac94c9500c60e9e7a75e2f3894a52486d6) (ReplayFast.packedGroup 6 0x601981206688ce271a61ea95903d382c62a38297ba5f783ba1a2a0ad382c62a0b5825e2bb97b25fb93da5f94aef15d868a86046f73ad889e378aa8a18aaa021bda4822ca8e469808dd51bdceb6227aa3a3ac96529e78de2aa28fe220282de097894a60982d65f387da18aaa023428c061bd983e2e6986e3288c8e06683263ca904695798660d394224f698522ce897328589a91bdd82659482d638f97ce1f68dba2e08dce35297f661d834e1d8857628d94221bd8fe63fa8fde3828aee43c8a5239c888625c900e6194fe3378aa7692e8e8d1d5cde2452a64918ac62a1b286bea8847332ca833518aeb2eac0813a1cc8ae618a8756227a9a6ac0813a1cc862aacbab321d5cae695594129478ae6955894a1a0875655195425398e3e1f385761d883ba3f847572b5a5565938dbe2b7834a3fc80e2591462b2b58adeacbab0204e97d218a97c25f280e25ec8dbe3fc4733ad1ab2e378ab021a08ff61d597d25f397b63ad889e1b5894a54e97baad292269548731489cd2e5ec953a48892263788b422bf8b2a39188423878dba1e297ca8c1aa593fdcb429b1a872341cb1a9204757acb8de23fd8756215881a2278eb60d496551d5cff6acb87561b58862203a826ac0813a0ee8d06551834a58f4d079478d06504e2a654f4d0715d876282185a23b38d0636a9f167e285fe83647573fdab2e3788b42ac0813a227ab0e3ad981a60a83ba5058e8234d8d2e1b7879e1d594125fe54172278eb6acba8863919415605c35a554541760a981a227879e1d597fa1689d29504db4a15d9926821aa66a914ff7ad1ab2eac0813aa9d99b297394122278eb622799b2964879e3fd97f9504d9b21b5941260995460d5855a505541366ca5921b5ab1e21b9412ac697da1d8a08686484fe84654131bb9542605835615694111bbc3ba1f3a0721bba0c1ac6c3baac66b1f606ab1e5fe6b47356ab0e227886ead16b1f0eeab1dad1eb46ad3cb2a2bf8311ad2c86aa9d6b47356ab0e227ab2e378a861ad0c6469b1564f0d2964d8a9c34a58d4ff30898de21a0834a29690663b8a2a60a7835a095889e3fc86be58e6b3f01f8251acec08e22e6b2facba7022276b370aba3c22506b330d6889d555d5563a89551acbc6d6acb8ea255483563a894263a88eaa156987dacbc6d655598863ac9882acac35650ac55a50a4fe30b58fe21896b2736fa09d0cfc2b60a98acd0cec33e0ce8aca2caa551ac8c3de9ae83da2de801609e6b1f15dab1b1f3a0892a0e2de2a06b170d29655ac4c3565096b0f3ad8eba61f4ff7606982a1ed87563fd6b031b486daa88c89e0d6aa21a96e52a91667033ada701a88c89ea69ceb6554692f2f28d6e33d68cb1bf85a19eacc8e35da3e1997cc8e35d8cf9996c9167b558cb6328eb663d573b5d18eb65ce422f2ff8402029850208b64078a5a6492edc4062ff88ee0188bb6a888bbe331a65901dc07690166270288bfe10183c991cc0ae0aa8125919c3fa2ff80a699750e3983845e249a7c604d501b10b90e13bcd01a3bc80f10f3cd8a0f3642f2ff822d816c0828165c9fa1d9d1e0c259672e08bda1e78dd62cd82e63af59632b08e1d657ce1e37a8dde169595b30fa56603c595310fa5b9650c43e38859273a3886a1575457a4b8c41297c99a9488dd6a7f8a5e96b505f04589b9413e7fa22e50372b7a42d3e2cade37a86c67494ec79fd8e8d39fe41e0c24e4391ca4f52b8e3be2b34a8b37a8ae671fa3f23894a871ae8dfa19e49bb2b9a7a925fd03e3118a5918cc2668774113390904e72789ba091821e04482668be82da2d186329ef90ba4b092be65999422a1a48665b99721b58c6a15481063c88e22a3d81c62ab8dde36ea9ee05481563758a5a2cb8bda4178b3a0c084fa40d99525ff895225f463326e824618c99323ad996118cc6322a289ba4a6929e92194512a2ceb651889ba0998f3a0bbab012a1c9ba4b092be921946518cc35e18c8d0a39081d6a32904e72789ba091821e099a2fa0628b4664f929a6498ae26238d1664da46636e8a5a414903a378a4822bf8b1a2c88e462b38dd62328bda2f989be26b895264a463318c835e62346330d7904e3909c9e26e821e099a2fa062a35e1e8993e649a2aa6408ae2378aa365d483baa828f823e38f863118ede3c78a5a2718dba2a28a86389868218c4e433ab8ec63a8a35e9ef8fce39d904e099a2fa06287a2647996e626990e39085523468dda5d68f8a39f52a73a89461413c112413995e3a89959413c11226e92aa4a9a486515904e8d75c9f26e81128d79c9e4aa92a69219456989995e413c80e41367ab1b682cd989c8ea39daa59727c8ea26e824608782668be818a8d787a2a96880e1dea2aa3b38ae68779c9e3ad8eb24a6993264499026239936a6f97520ee97c636e98a229690523df903a149a7aa989846a64a894e2278b3aa6957c737897c5727c8eaa9682668d7880e87789ba64e92b67276a5ba96ab0bac1993a3ab9971ac1cea23ad993da96cae665b89ba08d8266))) (q (ReplayFast.packedGroup 5 0x73985b65fe52539bf8065493d7d204e8ae618aa9c671f8aca2ab8aba606a8720eea0fa82b840e7e5a5269d6523348b813a42f811e488a70222791462b9862a3c88c6a9368ac2379981a48c893649097d20f783ba83e9f96103a0ad48cd0be047862a4888f2223a985a61ca702227a4da6068c6a3888de62b2922e04e9886451a75a041a5260f98d825f483ba3469fa282e840e842522f047a7022278552488522b2b2a2a2048a3c28b552272cf8acd42fc11e3a890be59692229c0889e0d3942942fc11e3a8925e49892229c0889e4518ae618aa7be099982e9d682ce5f5807e42f981e154813a9aa83ba48aaa02377a5e2489522b60b8486489ea1a5ff51470479146488d2223a88eb262052236218eaa61f514704795569c0889eaca811e9c09556451889d46dc25aa5751473a89221447c55a5094fa73e98fbd3f9c1427b94aef16a86711bdc7fa21c411f1bd91b6047889eac39256496aaa61bd91b6047889e378862a9929815047d256496862a378811e595880e955a4b63b44a4b2f38fe1047cfe64479426252982a37892564968a4a18a834a554a75eaa2a64a3f8880a5fe8dd6606aa262dd8b82369a482352811e1538c79047ca0a0478aee04e511f4479256496862a45183565544fe73f99552488c55aac44fe73f9a75d447c34e5954fe72929256496862a378894a3c8982a5f498563f9981a1f3911e3758b762e08da6a97a55292098725958d0a097a921447cde218a8c5aaa28e2e554a556ac54fe72528d5a20e9256496880a447943a31695520d28fe546dc6f661e9256496862a3788ad61cb8dce38b8dd23f88842ac3889e20396562b58b36495925a0d29552091a75a0af826a43e960946cc062a7451672038871447c80a9d08d2e61146f71bd862a3788eb23ad889e4478fe6459a552203aa7635f8c0649392524168bce9558ed1459d1b246daaa65944fe73f9889e378862a38ba556594855a4f24fe72278de218a94e63f9916a459aaa6553511f1bd834a3ad889e3ac954e156939d411c03601282869ff4ff336f8226916868e94a4fe79558e2d3cacad638b4e0b3788ade68e8e2d271e9ca72446f73ad889e3ac894a27186f64939222a6f813a01183760df862a5f8922a48ca73e48b49c73ad889ea8e91b60d38ea644746f7378862aa808dba3ad889eaa2aa3a2b9a79e2528fe220286f61e8a9be1d58f222108d7a04e8ff68b78d0a34d8dce36a89c658e963e2bb9635271c62a38297da5ed980e) (ReplayFast.packedGroup 3 0x11f09ba6ae0b3400b047a702227914648890be621922e48c800918ac26a0b3400b002862a1568d92a718aca509a2962d6a6b202a834e8be9655002c00a4474f7f3798c4a38b400b615813a495925a2b9862a037800aa808e2293497262b08dde30b8c5a6068b9a90898726a4901e3df97d2014c3ba1fa8d1a065852d002c13a61580de075813a2b9862a5f4924e3128e023628d7e494800a9ab925e60683ba1faa0ae83fa1027e59b526d5a0e21a28bbaaaf886604ba0ca014a359497c26ea878679002c62a71c800a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,88108),(4,276136600307031751799606276),(20,5444822201351819793),(25,27960610824),(28,16868142848172),(29,11407790176242197),(38,8425239284634788),(45,15833585258121),(51,6977933679333511),(61,9293627408785417),(62,4088545415564356),(65,27026076295),(67,3500750622851404937),(68,41759284),(71,4150924150541733529),(77,13766483845257),(78,23129511976),(82,10351841726713381),(83,6836921583345289),(89,365434437400631317535345871876),(103,16524545476653),(105,27835835019),(106,6838846670840452),(114,27690344591),(115,15146256009371),(127,10492233063878159),(129,12528190827145),(130,33079806680),(134,12252776573075),(138,9714466960714244),(139,2021313871740685839),(140,16448427742887),(146,7507624616864913),(156,28491950096),(157,4440069733091471014),(158,6838846670838916),(175,24736245896),(177,1995857725152438591620),(180,4511883240118245018),(183,32260022326),(187,21380014731),(189,6838640511356036),(193,96404),(198,55933061),(201,19661703626254),(202,6768549335742095),(204,21381065870),(205,25543128214),(206,17549420478094),(207,4439367421650088597),(208,17548610459295),(219,10774259140945426),(224,4186670233074815497),(226,10277415978813965),(227,25682597543),(228,20075359784997),(229,10281059184822788),(230,10280715588487684),(232,16860746438821),(233,30646816933),(234,15691170269828),(235,31316855428),(236,300148345282963164646997562500),(239,10347922430381574),(240,10351222040580135),(241,2143215012239865051183),(242,10351222039006726),(243,16317984118956),(245,4511425016225936533),(246,24471752326),(247,30917873831),(248,30914203270),(249,15829951401606),(250,30917873286),(285,20493313791503),(286,31585291913),(287,10492233332577802),(288,31590016667),(289,32932193941),(292,25009673866),(293,16105367230119),(294,31452124810),(295,16105367230090),(296,31455794826),(348,581386830296207356271087766),(352,10770410850248210),(353,8142874722520726),(354,11842745355909),(355,7825802245001383),(356,17212682106551),(357,4511425704497862283),(358,48050824),(359,31858448039),(360,32529542323),(361,32528492178),(362,32529540754),(363,16655125669522),(382,8597929985124405),(393,10911423485731878),(394,14868143214727),(395,2861373215666866762262),(396,34276720281),(399,32931931799),(400,16731107346604),(403,24869412489),(404,26757124263),(405,53310635),(406,12674428788067368),(407,66942647),(408,17487022116011),(409,34291142295),(410,13081444705446),(411,8811239547181722),(427,969752721797568008708),(429,28642218644),(432,31452124815),(442,55939717),(443,898986693980575511633449),(445,13288141058231),(446,5660923447027194394),(456,25543126155),(459,33081633464),(460,33738538646),(461,13081982624938),(462,16311928313499),(469,4602167434913334425),(478,34274623129),(479,8985096327357593),(480,17556268478633),(481,219935),(482,1159188325357606077547674),(489,12806291751487),(494,1966246203561613828),(495,6768202503454263),(509,17005177570466),(527,48050836),(528,8988677403673762),(530,34291176167),(532,14868144796308),(533,34290107067),(547,11406618723912196),(548,11406619797654020),(549,22279762250253),(551,25814925356),(554,8495405637407368),(555,30793640653),(556,27565316767),(557,15696548434117),(558,14595962014340),(559,15695473642116),(560,15696547383940),(561,7331566663572616),(569,15833181032070),(572,25811296308),(574,2129363844435553288),(575,4439755275991616150),(578,32274501292),(586,4439755275993715350),(591,15970888681608),(594,66945723),(602,16108059989642),(604,8318657665536657),(607,44993391124),(608,4088820294521356),(611,4511953607518947994),(614,30646815381),(615,8847524773337796),(617,31730014916),(620,16523997573776),(622,22722981000),(625,1736990112672211292710),(631,8424348892370575),(632,32130567823),(633,16383207118022),(634,14321487285390),(635,16383207117966),(636,8495816743920270),(637,16383071587470),(658,8988882478136482),(660,45664479812),(661,45656344596),(662,45664479764),(663,8636831934535845),(666,14868144796296),(667,17487022118121),(669,16797136956100),(670,15147331848340),(671,32805067412),(672,15146918432933),(673,4600475285037068950),(674,4331561816495575193),(675,8597928077978133),(676,16245767606917),(696,595841864647958121852769412),(698,3085762254001305037838),(699,2273315703342833151122),(723,7048439326121609),(724,13689750181400079),(726,33200091784),(749,1967268544432590345),(751,20217631100425),(768,10351839440555529),(770,8213862748890262),(771,2038623142391614484),(784,24754071572520),(785,213845),(787,4367979984651125922),(791,1159197620716386118097045),(799,49114783),(811,27291375242),(812,4295746193206367394),(821,55933082),(823,2236405857491958192802),(831,32274487468),(833,66968787),(835,17480949227087),(840,6625265192346756),(842,8495610722096329),(844,16592452820682),(851,34154340046),(852,32126883466),(860,8989227832695505),(862,8988607604163746),(871,11564229087248),(877,1182864974000693092902050),(880,25012299410),(881,153383),(882,6733227524708517),(893,4602484304986602658),(898,8989290500026530),(904,64082104),(908,4439719676881752216),(912,3876132708717076),(927,3970215149742133894),(930,34291182830),(931,34291182782),(932,34291178686),(933,34290130110),(934,8988745981852851),(937,26223129233),(943,8354875116201114),(944,34290130107),(945,34290105492),(946,25945780884),(947,25012299413),(948,34289594552),(949,28506688165),(950,208749),(951,219983),(952,221977),(955,207625),(956,5857215542374697988),(957,33736451730),(958,201485),(960,61165199),(962,2898338761752727808538),(963,174921),(964,30646815364),(965,204565),(966,1071444459882099792404),(967,215863),(968,33080840888),(969,19738885919770),(970,33078487736),(971,16455825723560),(973,201509),(974,41755271),(978,213885),(980,151309),(983,217897),(984,8177645703238280),(985,8670640303840903),(987,6836921314907270),(990,217901),(991,32407138488),(994,52784809),(996,171823),(997,199475),(998,57768095),(999,12815647582245420),(1001,159541),(1002,215861),(1005,222005),(1006,211767),(1008,25953123990),(1011,50687647),(1012,24736246932),(1013,204601),(1014,17205419931314),(1015,211771),(1016,8988057173327010),(1017,9432437393461764),(1019,4602202831495201954),(1020,4403895599917593),(1021,17552505393319),(1022,16524545479340),(1023,208745),(1024,31858448555),(1026,201541),(1027,27836909713),(1028,30646815371),(1029,3970782161138690180),(1030,16524007018663),(1032,17556546614943),(1033,23031647078408),(1034,60919480),(1036,213837),(1037,15969947840648),(1038,211791),(1041,4439367833563511960),(1042,15967659050632),(1043,14045668520580),(1045,34289608370),(1046,8989294401258658),(1047,22722981009),(1048,219989),(1050,7085755747341444),(1051,29496514743318),(1052,14539746632562207),(1053,539384709942891189391394),(1054,201581),(1055,12806295212199),(1056,4402140564700557365),(1057,22962928651278),(1058,3948149370017293),(1059,5588935808879710742),(1062,203625),(1063,7048438654767748),(1065,1140049431429732776354436),(1067,7826077119501962),(1070,34276195990),(1074,6838365632402564),(1075,31869739209),(1076,27432946341),(1077,1721931883831507511695373),(1078,199467),(1079,32805843127),(1080,16798876770441),(1081,4439367835568378503),(1082,566865534806481813436712090),(1083,4439367835577029255),(1085,34274623126),(1086,15147331818117),(1087,14786042616928316),(1088,8457536629694518),(1090,8495405637407428),(1106,8988608281543842),(1113,17549419966623),(1132,22279223282185),(1133,10915890115400217),(1138,1681505132091699915806),(1148,32805857940),(1149,34291155615),(1161,8670227180915862),(1162,2282594597558076658329),(1165,33618519730),(1166,16593123120273),(1167,51728549),(1168,26486067365),(1169,16520106039405),(1183,31854777994),(1185,8530729332963374),(1186,29979405375),(1187,26212376607),(1192,8989020060222626),(1193,19360671760),(1205,16937800544453),(1206,33078481592),(1238,64072388),(1239,4258307129145063480),(1254,5921852627111952),(1261,1792817650246789968534),(1265,10351222039006729),(1268,12803068993594),(1274,23380213668425),(1280,30922330279),(1286,1995749638349062213764),(1287,13288141058207),(1295,8459593101368335),(1301,22348889886760),(1302,1755833238796631825961),(1306,4582214040905596432),(1309,8668436978558105),(1310,16933231366806),(1312,16039743163012),(1316,13288408442006),(1322,25140474510),(1325,8950044010250256),(1326,3826100923738925065),(1330,20080727443981),(1331,16655527532178),(1332,49629833),(1341,8316593791073325),(1348,3500503712831706249),(1362,4331632806402793608),(1381,8950049662385817),(1390,7190826466705439),(1411,13079286930472),(1413,2346219832130867584552),(1416,3716887931460264463),(1419,1163855207281271477711510),(1420,13837351070865),(1424,7472851218407561),(1426,23129574020),(1432,14183496228486),(1445,7048441743351945),(1447,16451657373322),(1466,3716533751274545679),(1473,16452047937679),(1474,15212555105970),(1475,28639063705),(1476,217903),(1477,16798747553975),(1478,25550470806),(1479,595945987511689381654637702),(1480,2253931786957059811878),(1481,32812420824),(1482,64057495),(1486,25813867560),(1501,1848031001423823249929),(1510,31316856463),(1519,14868151087752),(1521,4602273197143450786),(1528,8985302485774994),(1530,14041888381492),(1532,199463),(1536,34288006839),(1538,9436912354597380),(1544,16247378249867),(1548,16864779538629),(1549,7331015820601868),(1550,1163827537165161588665478),(1551,4602202692574348450),(1552,32812396713),(1554,8811376985609370),(1559,4295601049061874729),(1562,203557),(1572,26749511816),(1576,32935873173),(1577,3465321335197040174),(1585,3717731396601003535),(1586,32262643758),(1592,17486992171054),(1593,7257892910022159),(1601,16861283309733),(1602,24736245907),(1616,32810029733),(1620,31858186405),(1622,496791068624949675822084),(1623,16798747551378),(1624,32810053831),(1625,2264003845087568165548),(1627,66707508),(1630,8672017785925844),(1632,8949636802314815),(1636,1135521116681964424876182),(1639,6885977045511994415),(1641,14320680915592),(1642,66942623),(1643,595945996951233099229381784),(1644,66944187),(1663,34143830088),(1672,34146975828),(1674,34154315840),(1678,8989294796833954),(1686,16520373663822),(1688,16521178970196),(1689,48055961),(1693,8178121091125289),(1694,2263913103629075451029),(1701,16247776430125),(1704,6766964731039775),(1707,16247771650597),(1709,12804953034917),(1710,8318861773920805),(1711,16524812852395),(1714,13215385843776),(1738,13215385853976),(1750,30914203269),(1760,8318861800668205),(1782,31317905061),(1796,4259574309860710920),(1802,2227018907249578381838),(1803,4401293662086260232),(1809,171849),(1811,8316176096614425),(1812,16036378522260),(1820,27952957448),(1821,4185825808144715817),(1823,60911257),(1826,4185614698131509797),(1831,32538457267),(1832,55937177),(1834,16040145817797),(1837,3665026206698516),(1843,31455795371),(1844,3429009824099616799),(1863,63530651),(1865,16934035091625),(1867,1040842787405391413187206),(1868,2310120247737570400922),(1869,32934823577),(1900,6626916879590445),(1906,8316453934619172),(1928,4403830242407389756),(1972,3753900803348533774),(1973,8460291869348025),(1974,16524007018121),(1981,2253823206733345220132),(1997,3393193098364350517),(2002,25281507977),(2012,4403831068123256917),(2063,3753902311007867401),(2070,30646815369),(2084,8953285932843693),(2119,1755653235342194531885),(2121,8315766739854381),(2147,4402140566583830581),(2152,13766481745545),(2167,34276717206),(2172,17273598334602),(2191,32400311953),(2200,27565840529),(2209,2273317253518131810978),(2210,10280714513697284),(2211,32528492181),(2212,8670227180917398),(2213,33200091796),(2214,55915653),(2215,49888918),(2218,66940575),(2219,6561611630827821099),(2220,14321488071822),(2221,16937803690185),(2222,16656067552917),(2223,34288008379),(2224,27836912270),(2225,16383070510219),(2226,3844293036322930321),(2227,13837355266710),(2228,13353362459780),(2230,8425243860378778),(2231,32928518309),(2232,51730597),(2233,28494080647),(2234,14663336150150),(2235,8847113526539938),(2236,1088250721305268557792410),(2237,33733826186),(2238,41757838),(2239,7226149638835332),(2240,16864778488455),(2242,4511425704489997978),(2243,17209454057099),(2244,53818516),(2245,15695473642133),(2246,53818389),(2247,4757809466238569476),(2248,1995748863672387177604),(2249,14936870577318),(2250,27295045803),(2251,203589),(2252,16524806543015),(2253,11440149518095364),(2254,30914203279),(2255,8460704588861608),(2256,4439367835572841607),(2257,15696548432516),(2258,14687022137776713),(2259,16937803682488),(2260,32932193938),(2261,25543128217),(2263,49888921),(2264,25011509419),(2265,10351428197436934),(2266,3752844855691463176),(2267,16247379040907),(2268,34291154103),(2269,2217922837779799710874),(2270,207629),(2271,31317905573),(2272,3699790403672807046),(2273,32125832838),(2274,30645766788),(2275,31853726340),(2276,17280321822925),(2277,23932512403),(2278,6730611074864262),(2279,55915668),(2280,16524529194661),(2281,55918228),(2282,5516420955713332775),(2283,17487425036006),(2284,16383207119558),(2285,14311919741448),(2286,16863704746628),(2287,6836922120737924),(2288,32936921749),(2289,1995749638349871458961),(2290,57753236),(2291,32677140652),(2292,34276210354),(2293,3805763695317524),(2294,16933634019990),(2295,310071218169265385156247110810),(2296,16868546303148),(2297,14595962014345),(2298,41759374),(2299,15146256009355),(2300,8636695169306792),(2301,4294754967601569297),(2302,41756302),(2303,14321487286926),(2304,32528492167),(2305,31186825876),(2306,14589773260865),(2307,9434640316897796),(2308,16524813912782),(2309,16518358585488),(2310,30783661714),(2311,7047339814490758),(2313,1145039672863351646028962),(2314,16524545479372),(2315,2021313870263504390),(2316,1043666750166766728214),(2317,207685),(2318,153381),(2319,32931145362),(2320,34290105531),(2321,34290103967),(2322,7047339143139972),(2323,17280321821380),(2324,17548210693279),(2325,23381421615636),(2326,23381421615641),(2327,29579621509),(2328,34283553439),(2329,1034912703362425965071),(2330,2356273346929590890146),(2331,9855410876196872),(2332,6520674013221508),(2333,16864778488452),(2334,28507736741),(2335,8530729726726818),(2336,66974958),(2337,6836922121267857),(2338,34286448824),(2339,3970641080187719812),(2340,32812389017),(2341,33080824473),(2342,22967089928777),(2343,16247379040923),(2344,32390853268),(2345,33191962760),(2346,4367909821669803170),(2347,4602343361617167522),(2348,4422058708291650722),(2351,17555867409094),(2352,33612203679),(2353,32123213450),(2354,8460701360267407),(2355,3500820990655270020),(2356,32805847735),(2357,32401101507),(2358,32399262391),(2359,2843054472614098266644),(2360,28639051417),(2361,53835930),(2362,31452124805),(2363,3429363253232350346),(2364,32931145365),(2365,23376050819604),(2366,29980718262),(2367,17475185998900),(2368,20438870047),(2369,8953344431291504),(2370,15696548432533),(2371,28494080651),(2372,8949633556180527),(2373,12806291783231),(2374,8597238735727141),(2376,32928516740),(2377,32928516757),(2379,150285),(2380,1755653235342195318317),(2381,2092665029426177044),(2382,19359885337),(2383,10877037198361),(2384,10878116231198),(2385,20433627167),(2386,29578589844),(2387,30651282085),(2389,34282504863),(2390,16524537594537),(2392,8460701361315983),(2393,185097),(2394,271296174662301883736263684),(2395,25953123987),(2396,49888915),(2397,4186954117532690568),(2398,25550470798),(2399,27563743892),(2400,185125),(2401,4602061611485199522),(2402,8458914655447184),(2403,15212555105962),(2404,17549016788147),(2405,57768123),(2406,13081976271924),(2407,28639065753),(2408,2217814751798360351369),(2409,16524812864206),(2410,32275012803),(2411,15147331832453),(2412,3735817413582200452),(2413,8988400770710690),(2414,31854776485),(2415,4401999414895340082),(2416,16038668087956),(2417,1700312792014834129449),(2418,45173385),(2419,32126884011),(2420,2092665029426169876),(2421,11565311006345),(2422,2143215012242817833510),(2423,8317830743745581),(2425,14318928742445),(2426,15969947562632),(2427,2217922979065431166094),(2428,7048439730082438),(2429,1755761185668823014953),(2430,31854514341),(2431,31326309001),(2432,55915673),(2433,25952075406),(2434,29980980287),(2435,31328406153),(2436,27827715723),(2437,8988952148429004),(2438,4257884226819512373),(2439,7331017712019509),(2440,14594338760735),(2441,20217633197577),(2442,10280714513697293),(2443,16455819415183),(2444,2021455024095250957),(2445,62215823),(2446,14321487269511),(2447,10280714513697289),(2448,970258182476773200905),(2449,14934711012484),(2450,33078472857),(2451,29975465615),(2452,32122162831),(2453,11566118412328),(2454,4331669437108554425),(2455,16455824414892),(2456,32126883471),(2457,17548748608671),(2458,16867596249737),(2459,32123213455),(2460,2273100658525699920039),(2461,3500680253165605508),(2462,20218434833935),(2463,31455794823),(2464,32122162822),(2465,2346201817042747686455),(2466,13218600484918),(2467,16524543891627),(2468,10312046829900804),(2469,15350261967935),(2470,57767597),(2471,4757210232670917124),(2472,31316856454),(2473,4439752661021568137),(2474,24471752329),(2475,30914203273),(2476,7048439326118534),(2477,17480549695534),(2478,24471752335),(2479,6561189349643294764),(2480,2346201810574659575327),(2481,32125833383),(2482,7256724696522286),(2483,13215378472977),(2484,25009673871),(2485,10492439491008010),(2486,31320526473),(2487,3465321331036290591),(2488,1958964517782580133918),(2489,3838674940467716),(2490,17486991908929),(2491,4530145099213014178),(2492,8460566881474732),(2493,5279627789579062276),(2494,15691170269833),(2495,31317904009),(2497,31320527015),(2498,16037322248359),(2499,8950050334264990),(2500,8318859116304932),(2501,16859401374340),(2502,5921852606402590),(2503,10316731723073576),(2504,4023979211464467623),(2505,31049471626),(2506,29970737288),(2507,5922471102452356),(2508,4530250790168795836),(2509,3826243522003241536),(2510,30652320388),(2512,34288008375),(2513,16655798593170),(2514,13214578403352),(2515,13426109218841),(2516,13426105548831),(2517,8530729332982897),(2518,25944206484),(2519,34289582745),(2520,2226604753794581728388),(2521,8986886527348377),(2522,29847547545),(2523,55937172),(2524,29583837332),(2525,17555867672259),(2526,17555867403921),(2527,16588422853265),(2528,2309849960702910756523),(2529,16243074030117),(2530,2143034725444812558885),(2531,17487013709454),(2532,2253823700426430638612),(2533,31733160643),(2534,4583483298533962906),(2535,34286437017),(2536,61971139),(2537,2253823700426415697461),(2538,32946117292),(2539,53821076),(2540,4006951487470917803),(2541,15833180768905),(2542,2310156276534588028047),(2543,25953123993),(2544,27971127435),(2545,64072345),(2546,34290362002),(2547,14252096430734),(2548,4331843775197945998),(2549,28641150105),(2550,2851421384130754590),(2551,21244213313),(2552,1996074744839839223940),(2553,2273315562467767168146),(2554,3807595047698377874),(2555,16929735394966),(2556,27827707019),(2557,128660),(2558,14664681468548),(2559,16934844335766),(2560,57768075),(2561,8457045773939757),(2562,7507624615810182),(2563,2273315703342694476946),(2564,7048441742037636),(2565,23443964988430),(2566,27824827537),(2567,16513108074513),(2568,7085412153373329),(2570,8947707548285977),(2571,10464720338456),(2572,10877018323993),(2573,50682516),(2574,34288009915),(2575,8811377389573274),(2576,16383072345223),(2577,32927468164),(2578,31854774933),(2579,16524537594557),(2580,32677944012),(2581,8811240487490714),(2582,6803665795765396),(2583,2180901626364667392041),(2584,17557085586105),(2585,5921439236297348),(2586,16311525660298),(2587,13216057163830),(2588,7825802244214951),(2589,32529540757),(2590,34157218490),(2591,30645766805),(2592,14595962014396),(2594,10877042234505),(2595,32274487467),(2596,7297136859622022),(2597,1125974709922031319731854),(2598,3753620981385556521),(2599,65894548),(2600,5334236069533861896),(2601,2310156698885835814059),(2602,7331843673463356),(2603,16315023724741),(2604,49109652),(2605,3355753271019202576),(2606,34134096436),(2607,32400841389),(2608,2226803161018136623802),(2609,53835963),(2610,16655798594739),(2611,16247378778769),(2612,16593123117201),(2613,7755226675778193),(2614,57775804),(2615,53838523),(2616,537785035316401783739585158),(2617,4582421288110028319),(2618,14252498297486),(2619,4602484643750046878),(2620,22550610741256),(2621,32927468181),(2622,23129574037),(2623,10281334062729737),(2624,4511848055746156715),(2625,7050088977301535),(2626,16315023723140),(2627,7226222384046144),(2628,28636689032),(2629,4439684908055109270),(2630,57775764),(2631,4186670233074847785),(2633,8988604112669841),(2634,34288009911),(2635,16455826002604),(2636,3716041170065563663),(2637,16593127055053),(2638,8636419751910090),(2639,3465317336850131501),(2640,4331774299940685968),(2641,4185962271035629065),(2642,1182624660796196881248904),(2643,2226803055257518961809),(2644,1774244517161117179423),(2645,8670293209736358),(2646,16589363972232),(2648,16513108860952),(2649,17486999255064),(2650,34154295320),(2651,13214573953048),(2652,8495471129881752),(2653,4602273197142928536),(2654,55405747),(2655,32946903764),(2656,2272360834531140127894),(2657,31317904021),(2658,8530729332998821),(2659,28505354389),(2660,32946890917),(2661,14596888930948),(2662,14318382901768),(2663,6767923043789337),(2664,34134095937),(2666,17487022085799),(2667,32943220915),(2668,16518491963446),(2669,32262619182),(2670,8668436978558087),(2671,34288784025),(2672,25952874137),(2673,33078477465),(2674,3392558803611570697),(2675,16449637537418),(2677,11407241090701833),(2678,6627532935079044),(2679,26751087758),(2680,17555458446986),(2681,29578589855),(2682,64342227),(2683,17488500074682),(2684,33737496747),(2685,49888910),(2686,7048372756222596),(2687,8636831934548116),(2688,33081618585),(2689,30914203275),(2690,5444222898795205134),(2691,49361541),(2692,1737206280162253232681),(2693,1700312862383578308137),(2697,32932195507),(2698,3393192548852849190),(2699,31316855433),(2700,2111386003336866313),(2701,33070338713),(2702,34276195993),(2703,31455794831),(2704,2021455023155726861),(2705,7612630668489352),(2706,16386830994574),(2707,16521854556304),(2708,8178677567555720),(2712,5263726725977360900),(2713,595879699028562731384251017),(2714,8460429710954664),(2715,2273100658110023945879),(2716,16040144767620),(2717,66968766),(2718,17557205645996),(2719,32811371192),(2720,2236405857767107429538),(2721,49901215),(2722,17556544258713),(2723,61167781),(2724,3393193098356226101),(2725,2253895970090906839603),(2726,1700312796001369877042),(2727,8527906587098770),(2728,55933081),(2729,17555874219170),(2730,15697218472580),(2731,17556532975787),(2732,17556532189355),(2733,33081634921),(2734,13219823956631),(2735,4439367835569164935),(2736,6766068979761182),(2737,28368791186),(2738,2254760445845004642853),(2739,6874167271554112),(2740,28502222489),(2741,4602167440556786850),(2742,8948390297358375),(2743,25549696675),(2744,25550747306),(2745,31729223868),(2746,53835437),(2747,17487022105231),(2748,15970888682632),(2749,13449173369910831),(2750,7507624616862340),(2751,7226149641728657),(2753,34141698612),(2754,66682932),(2758,1755653094604706176553),(2760,6697560234083487),(2761,2253715189134376854566),(2765,1159123508917142578082453),(2766,14595962014357),(2767,14588969297033),(2768,16449639108775),(2771,128700)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35080,get4 s35080 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35080 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45d51332de8b8635586e201084a2070849e00d915e074819a7a6912b11a854245a425b127825a0d290bf3a890bd096cfce1f7912a376aaf64438f1e0968ea24ae512b3a892e141cd12a41c911944ac1c24a350733f381c244587de1279132376aaf64438f1e0969129343dea67ae86167a245fb9e19dc9070cd0e1b586e20128b8e070860e16b90722b9887a0098b862da9ca217e879a3c48dd69d78e5a46492aa4c8a7a647052ab2ae8e25464c2664aa45fb343907207091924d985fa1b586e20128b8e18385ae54e82a211492aa470857650f553b2e18b7a343907207093661b586e20128b8e18385ae2b98b6a29a91c215da98a50fe18e4dbaa9aaa4536f86385e2aa4536721e9d3517ec87a72886d62e38ae62da88520af845237586e20128b8e18385ae17e91c344a834e47051934648d0d4c8c88228f83d70bf83d54aac04200d92f5464c87a72886d62e38b6a43fcdd63884d0f41c910644f834e47592aa4ce41c341c8ae644181c244f92ce43f834e47541c341c8ae61b8849e2e18a3e21f80422de80364c89366464a7669da8dea43fa49607084a2355936a28b8d0d4dac12231da5e9343dbf26b49b76343851250f51931b5849e0098b8601280422de803644c85520b7834e472aa3a0998602350a2ce0718d0e46453671b890724d99132009804a01080364da532341c86e24c8536b0d3a35e47253671b58b8e012826e37a8aed4c8c026012804200d932244c834e54f91c94c8c6d62e3804a2de803609b8dea0f8a7e541cd1061278ea641c50bf009804a01080369f6411f1b58ae637a883e04790be93450734ce8b862e38b962de8b6a41c931a4b4e756a4352ab0998ea2ab35073254887a2e18b8e2e58b7a2da9ca24ca8ea29d5aace4cc82669df91d64c48a36222907240bd02e414897a3988a51441d2aa3ad835247a4fb73ed91054aaceb60d692aa18c91a14aaceae2d1835a20e86e246aa76a56549bf25488ce2229026342a4822bfa34a40f89be144851e81d50272228e42926828e40951df287a4d5464ca2e8fd449f4779192127835a4c8520b0b98829477c49e4c8920a4dba1de09991dd482c49e3ab9321477c352477514396fa79216e85ce803449f48292d212792aaa638ea63f391414aad20a4b492aa20f9191114c452a8b52ab2da8b8e1278dd64d992aa4da8dbe009822654e9f0aa0d8f11450d142477553b48292d21af849e4d992aa4da8dbe2da8b8e37582267d7804a176a51a7d9879216a520b4aa849e4d980262e3804a2de8b6a00d860e54e919209482261a3936a3758dbe9169f5e41986d23b8920a0f9a38a91b9f260fd9f0954ec04200d8ea654e91de54fc2664bdc1c68be524b2de803637a827e201867a15383e1127c87a728849e4648b360d28f9a47750ff37a953d127cad612792d237a953e54e91dd127c49e1e492f5127d2aa15d887a4da8e3e1b8804a2e3860e169874e0098b860108b6a1e69ca22cd935a492849e3c491929dc8dba1a3821e181a1263ea8cb643f553f2d1827e9ff51430d3914154ec34a0d391923a99141545cb1a2c38acd064c19263a54e77609db612c9e01520c4ea8b74cdf3398cdd50ee13e1bca18550ac4da15840772e988ee01d54272faa9ad508c44aa11539f33f8c8e33d8b5e2f7900e352527302283a9180d272180880e6388eb249cc60263d880e3aa98fd49bc4eeaa35233a118e1d47fc8ce2228952a3c9c4626f51fb47e9516036973d47ec0d60379561180c60247e87fe62e460318088661b58eca47e880648c98aa15486d61518eca2b982660b3807e5929746626aa12002460347e956a18091fa0d5944147ec60220391fa3a8944547ecea215487fe201880e62b98be5d291fe63c91fa3b2811208785761a2876236fa53547ec80e47e51ff203a4e247ec35655b4fa70d5942d180cfa615385421804fa7201880e62b8ea262a4f1b099a819335c2da93946031ff800a33586020df837247e926e3c6aa124994f1b0dc837e218a5c64994cd70028b6a00991fe0ea88661ff92720128b8eaa7aa1249a460318082664e746030b687fe1e8800a3c694223768cd68a698ba55a989a5d198ee1d785761a3825a0e182263e98601335cf1a1ff98ba219964a3c682da0028cd6509956a626974663b875e0e182267be54270b68cd65928f1a18387fe002a50e3b38492626857676c542320398fd3c6c8660b687fe203800a33594223a898f255b989e0898dbe1a38f19508cea262f54175059f4e0a69c41505c2920a39cdd504e4ee1268b8216946ef1bbab19228c94624f88a241a50ef43b90fa049462f37a8c6e1b18e2d096c25a15d862d4f6c2468e953cb1ae97bd4e7e4869d6525f023948147ccad647c525b207a741495caa23a24f270b58f260c9525396ba52103ec88a23380f9493d83678b52338aea4f2377aa010b4c2d21d2522f1218675488c156a22514782f9f86174a081447df86173a08142fc26e19d87fa121501f0ee868a97d9f868208866170a0a1) (ReplayFast.packedGroup 6 0x34a526b020a9f910dc4369c252639e38049277cb16277524b02094211cec4e61ce4caf0578cad22bcb3222b52479dd8049487e77a01251eb8ce8b721b051e3012971d0eceade0ec51db329a8a5429ca1e42951cf91aa929472cab29fa51c300fa38146bcb32a3551ab1f2a6dd463d45e0d383565a2811255f51839e7926a4999182aa99895460ceb2626517f93e83ea031a34110ecc1210ea6ad45dcde6304a64945acb5e2dd8de63158f2b3ca8dd5164ce5216440f30a580f11c3c0b29a042171c382168d4515b80084067e151371879fd144ccb462cb8ab20cd512b326807143dcb822d88dd509ec37a0068042054827940cc79a9b4903142fcbba98f5033219a9f5408d40e3a89409350c6d62b98a69317cb323174a7ba76830526fca3e9e6449f4088aca43d41c305a9e29012ca7a012849e07089be66a916926fc1c22e18b8e2e58b7a2da89be66aa7564e249bf66a897b1569341070c1c24c2897a4bc880e26faa7525ec6320d69181127ca7a3a88b8e2e58b6a2e18b7a9d58e76458855a4e0404b44c8a7a25e804a46383524cc834a3a99199012c1c247391e240c91e212791d60128d1646e404b96a804a00980360108d4247291e22e18b7a2da8cf245691ba0faa2828438a220d683ba457936a46b4d432e18b7a47881c247390be47591363508b4244a5137600913544ae76a0d6915d42fd1e207091ce40cc94a44d497b070913229e897a44a919242f91620d290323a991a940cc34a3a88ea6468497b070912a25e917625290bd25ec97a0d4917e4c6497b477849e2548d0a21e834a0d4917e4c4918a9269ca240f932a9cd9032311897a2948e624ce517f2e18b7a2528d5544ad1ce0d2835245f918129ec1c229e912a47091da252834e45551db0d390bd464cde23b0515b4768cbe47a51570d791d544dceaa47b512b29e81c2010803644d924a0d5835e44a9189450cade250513729e91360709192491513701080364984a7b070913629e894a4568ea24554a7b44f81c244d8a7a16b513344c914245591424a0921e16b913d487d142487894a3a891594a0d21e4508a7b010803644a804200d8a7a498913d44cd21e450804200d834e0d5835e44c915e46292631ff81c695e51334879142010803644c912a475513348791329ef90bf42f91ed492c35e4bc521f45081c244d921e491c356460521f070913646491c30d391cd450e23e07091424bf918f2e38b962da8b862dea75545fcea64bc517747a8eb64755163458916b3ab8eb64e451634ce8ea24d051432e18b6a88fa7a2aba8cf544cce4e2d0888228f82e6612512b07194a9441c80e8d55103094830541cc6ba5f84a7b0d689c30d7911516bc3520d791190a1c2d690c425b06589c1070d106070825a41c849e09681d607086e221e80262e180422de8036440812a44c918e0a1916203784a207183e245b81967099c1e7068a2e1418d9270a428744c828609681d60708036440849e29e86e22e180422de84a245b912a06583ea16b51330d5825944ac6d23788b8e012880a2bb45af01080360718b862de855228b8d4a7a59e821419ee10a1c1c229e9102378912a0a18aa638b8b862de85ae31b8d4916bcb7a2da8d7e31e428709681c200d8a7a3788b421b88b8e28f804a2de86be1b4aa6e16b82862038356458917e45d8576ac6916d440ca7a3788b420708ade9ff910244ac04a00da92a3a5880e0a1510329e8de22d08ade9ff825a075910296a51132b786d274951032b7887a009887e3c88c6a1b4a47225050730d591893edcfce4404a7b070825a29e8ea2070825a0d591a129ec35646a49bf2e18b7a1568d49096c9be0968a7a45681c2445804200d834a446880e071a9f529ec9be09681c229e91aa3ed85424e48b862da92628988d024d88cca1b88b8e01285aa4b090724ba8fce0d291ed41cc68e15da1853edc6e20098b8e0128b6a1af86d216b92ea487a38a4b08fb6498886ea844fb746a8026012a8361e68d220d282da47b4a7b1508a7a070855a3ed5047450a5be16f85d27bd4fb72e18b6a3408de22d0887a0098b8e0128b962de8d4a491a92a3a5880e4118ad62b782523758a227dca7564dd4a7b88fa5aa920a2622ca879a93949bf09691062e18b8e2e58b7a2da913e4d092d244181c2462a74e441933a4c6849e41c9312070918a1b88b860108b7a00da2aa0b692ce444927a12883ea26f8cca152889d26fd31a21e8a7a26f932929ece3e21e8ad64d68b3629e929e36e821e1d885761a386063ed8e71444d1064b386e20128b8e16b933a4c68b862da933233c8a2232fa1c615d929d41cd1062e18b8e2e58b7a2da91de14ce7564cc425b441825a3a89339096c25a4488b862e38b962de8b6a156a7564a0425b39d81c21278b862de8d1a3559072096913245a818a14c86be492453334687de1b88b8e01285ae45f8ddaabd91125c4912a2e186e201084a214ca12a0ee861645886d2850516b2e186e201084a22e3804a98185ae45f912a84a8576)) (q (ReplayFast.packedGroup 6 0x2ff8ba6a8c9b6e3b588ea65643b70e69a7e0a580026bc8a3a4909b6e293952a0ff84166d09bda6de439b0009af297280026bc84420efa8f66e2839a6d88b1628e8af613a84ee6d99b7e1788e6e0ed9b7e6aa8b162bd9b6e26b897665343bf0009af22c78af60ef839a0009af22ab8a96816a6fe0f0cbea38a439b0009af297280026bc839a2c78af60efc4ea0c543b791e8ed624689a90e6c08228e8a460ab82510dbc086a42409f2eb83fa2ff8c39000c0026d8809e0ed80e5027c09e6dc4323934a705027c0026d8809e1169a7e2c78b1a2ab8d920c881f23c0a4166d09b6a0fd856e21b8e8e1d0961658343230ef9a7e0db80026d88b1e2c68aae2ac9ace0e6886a15083326da8e8e07883223aa93e50e6c09e36480026d8845a15b9a7e6b3809e36480026d8845a017836e12981d66aa81420f083f66d08c129c1863a6d785821ac839a2e78bc69969b6d1acc0026d885d23849b89160c1429a443c369f805e0db84a60f043bf0278d920009b621169a7e017836e1298b1e2ac83be6b3858207585426aa833205086b26d083f60f0e6920f046b32c78b1a9c1843618e9b6a1d283225b296ae1ea966d160dace69f80026d88b1e2ac858221a83326da81e20c893dd160c0026d889b202743bf0278d920009b621169a7e2c78b1a2c58af607c8f029059b426da83f65d0851a44c97066e1409f6de809e0ef9a7d027da7e01784120f08f423bba37a0db84a60009b626dc85826e186b203b809e0289ace6d0842699446b336088ea6aa86b225b817a0509ace2d2c1f293246b369f88ee6db88ea28eab3a039458369f805e2eb84120f08f463ff9b722fe86b21609b7e3578c351accbfa3598c391aacbca3618c79160ca3a23a88ee6db8992a2b43c30db84a60009b628a28bc22eb9b8a3849b790efc1e66aa422b30182290edca3a29182aeacf436f0ed836e0ef83c236e8a962ab8e1e5c98d8a3169b7e3988d7e32ca9a24cd43c30ed836e36e80026d88aae2a583c10efc36e0009b622ab83b636e8a960ef83c3158845a38743bf0db8b1a2ab8e8a36e8a9635f8e1d0edc36e0009b622c78b1a2c58aae2bd886a21b9b6a3a3874244c9b6639985f65a399721f8991d0dbdb8a4d0800a6df84ca6aa422b2908a3e2f2a4a9052cd763238d49039cb1e2bd830901ecbe6a7a40030008682003caae2a58e25000daaa01a800e0009b424d09b7e2ee8c0e1329ace0e68f4290d8f02a7a9b7a2d78be68ce9b6e10aa9d669f400f29085da17985ea16d9b666b79b8a6d7938aa1d9b6a4d09b7e6aa84ca1e58792211889d000c6820ed800200385da16d83be4729b661bf9b5d003c3f228e814a3d08eee0038bc62f08bae6db9b8a6dea60e6aa9a7e01a80a207980ee03988ea0a598a26b7400f6aa83f2000814a3cc97f23e583c26db807a2d28f3e3c58fd6003874e080cb1e2bd8311003c3b61a08aae2ac9b664e286766d786160808b560f2800e16086e20db9ade0a482290dbca3a291807e094828a04486aa20e8821080c61628e8a460db82026b7807e094828a1ac538b2908a469d14b4b05283c26db807a3d08eee0fc8b4a69f43972c58a3a2bd83950f0cf423bb9aaa0f08f463ff83f228e9b724e29a7e983891a8f99b7a91d89922ff9b8a1969b7d4e2c06a0fc8b4b028a31d0f0c0860239a7e6b780a207993890e5e48e22e438b23a8c3d052c14a2e78bc2a7a9b89000c3f20ed86822ab8ab219e83be0008f4e3cd83962f18bba2eb9b6e6df9b7a6aa838a1298d8a33f89926dc43970008f4e3cd8aae1a08ab20ed867a0ef814ba98806a6aa40032ab86822ac83b619e83be6da861a0fc8a3a0528f963cc80028d983ca6de8b4aa98807a0179b6e9839a7d000c3f228e8002028aa620e59a7e2f19b7a9839b6d0efc5b6a5e9b5d052db6a0529b8618683f22c78b1a2c58af60ef83c24f1851669f9ace07a91325c19b710efdb6a1868aae1a08ab20ed867a0fc8b1e2c68b162bd8b565089b5e0dba3aa00383be1f787da3a391325a954232ab86822ac83b619ea979507ca96a15538b0fd805e17982969bdaa614ddcefa05d536b17aaac94d9cdc638a536325d9bdd4d0cbdaa7a533b2d78b62351532b28ea83d4b5c03601081bd420cb3a9234e872b08e8627949db2cf8aaa2768b2d2a3d0824b58a8e7be85ea7d9531b67e888a68752ff4bfaa9286352ffaa5943d026cd4619880994b5d0822a385da1789f09300cc8a1418c01371cdea3788831300cc02371847d49ec72a9e0470f10a870d46ede1e80984ca897516f639818ea4c512322d98324b54f1b44892fe49e804a0d6835245b8f1a46e52ff4bf91ba448834a3a9916d4bfd12201281b2180a9f5448d1224bf83560d3916e46e930b180a35d4bfd1220d79279224c8ee22452f3360a5614bac7a66294c0f01aa6e5233c8ce30352e3015a69d0cec80e0ce4a8709b8a854b4cdfaaac52c31e4941d4aecde2aa251cb29191c9470c042470529f138a3a14a0cc8ea4b4d2b18da8c9258c962) (ReplayFast.packedGroup 6 0x203975e3a7975957dcb768eb4ef71cd8ef61d055db0f783e237ea9b9575c08aa1d8b668e255d30d39611558d5421e688710a0c2828dc55573788e8d554d5525cc97361f59749554d5521f787ce5db55535d887ea5df554321a95428d785421518536554953f54f95563aa9535555c3564085553550886e553e4623e655473ac97ad550c54214d86d6995553f54b8356501553b04282bd54acb223a089f54edc2664eda35552acb326085377168aa264dccdaea8046cf06a82da8a6410f1b3810e0af535709982c14d2ce4e1d243cf6ca83560f352eb2b28aa207d82cd1e9c7a64ba934a1f387e65aa534ba5496994d1d3464d29fb612f9d894d2c4ca12c9dbd4d1de2680d84ae8594c8b53984be1329fad1abcade378a2b513dc6d291f8e210f3db2a0d6834a4f541ef02a89d607b80e90e5cd5e9af40eb05481c5039c6de3c840032b38b1628e8af607c81ea54a83ce03a80026a7a47a32289a9000c0020e5808e03943972c78af64d18309000c1ea69b81f22bd8b160b082ce023839613d894626a8f02116a6366a980020fd86ae04e84aa6ac886e15846af2c78af64d240eb0f38ace2bd81f207a8b1e2c58a3a1ab896e26aa6360008c8a039808e0e588ea25193460a280ea4d2c4f20c440eb3c081ea07580ea69c84ae00240eb051805603a93763ba40eb01580ea028800a12b9ae94d1ca3aa654c8b13b8ed64908446251493b2eb84128a246af0f38ace2bd81f207a8b1e91784f728ea7e20e5447f322850611f43cf54a81ea07c81d62b38b162bd893a26895426f79a8e13d854e15083ce6f988ee1ab858254f9be91abe63600087ba8ce9b5210186ae04e9bee12ba65e2f89b211eecb5e9bc46af10185061ab43cf15081f26f7806e07a9a8e2c58af6268893a1ee85822f283ce9979bed1eec1f23c09b5215381ea6a38b1654593463aa87ba2799bee3a29a3e34598dd4d1da3263697a203883ba0ff95ea0b786ba6ed44f707a81f22b39a8e6f7a7fe54a95422c58af6268893a13d934623b9be64d29a064d5835a0d495ea54e96e14d2c1ea07c9a8e3c09b526f7806e2c58af6268893a1ee9bee0f38d626fa43cf3c09b5298d80022279b2213b91322dc83cd227c1460fd84ae30047bb0758c0644c9b220fd87ba6fa8bca997853a31e44f707a81f22b39bde9ff952a550893a28e85824d2a63600081f23ae8b1e2bd83120c284f213d94aa227534b4dc888a4d299f60d68352576953a5b6537368693720d6835257d953a5bc554307c9ac154fda326138cc268d552b2b381f26b08ace54a8556152800a2bd81f22c79bea1329b22a3e83094d1d9f24d1835a0d495d25b5953b92182c154ac1f22bd85561528b1e98d800254a8be20ea808a0c2552b6b0800a52ac4ae6c8543f1528009508cb422cf8d4d1abc0561ab53c7a7a8e1d4e2cbd223faaaa2b34db70dea9ce36d53632b58acd472e8f60c151332f5844631e507302ea3993fbcade24e4fd7a6d8eb63ae98f52bbe16e78a84ae81344f72f884f6266469b556972e1a698890a0ce463938dfa09da92a30783e200b82822bb4f972a3a8764bf4f577428e627404f3f3ac82dd374ce463928fee9614a3fa3d8a3d1acc6b27244d872b58d863748e1d1dfc80a1dfa9293c5c7ce85f886e8644ee72a98bc25ca4e6f391aa769e792ba9bb4d872f48bce29d4a871799fd91dfc6ba2a190721df820e1c382bd0a1c2865b34c0f2b08e952f1c01e04b4bc32f38e2d2d5cbea41646e72d09a669da86e51acc6b28334a4f54482c128fd23e2faa9fd26cc08a0eb475b140851283546e73918e4a2c68b4209b86ca2b99c7e382875691f8c0a2a246b31049f89178ca46ab145834d89be9108c91a8f943bf0f8802a35443b72908a3e92c439b90ea6d50e2cbf60e24297108a6ad016cab22a582cd003c44e0eb40030009af22908a460e69a7e01684ea6aa9b66003841e10f853a6d09b620a585aa4729b5e16c861607994490a5c39a69f80026bc800e1079b4202884466de805a0fb9aaa01584ee6df84ea2c78b1a2908a3a291874607985a6183a3663d38f564028eeea7580ee6db88ea3b5400f0009af201684ea2c78b1a2908a46003829616a85a618d87410a5c0026bc805a13a9b666d782962c68b1e1d1800e13b9b7e6aa8b162bd923e6db89ae25d99160ed86e664a886a6da43b72bd8b1648f89ae1d6994d0a5c0026bc85c61729adea3d9b89003c00e0009af201684ea03ccb1e2bda8f60c5405b0009af20a5a2de0e69a7e0009af20a5a5266b7805a0fb841e10f84466d09b626de80a22ff83b66db88ee03c8ee65fc83ca18386160e89b5d0edc0028b89af10a5c0026bc8aae2a59b8a0a583b610f844638a43b7000a8fa6bc42970009af22c78af60a59b620ed9b7a2f5a54e0c543b76b780026bc82966d8843e4909b6e293839a2ac8a960b08aaa2a5839a30b894269f9b6e23b8a3a0a395d50a5c39a69f9ade01680026bc8a3a2ac8a961a082960b283b60fb841e1119b426de80a2))) (q (q (ReplayFast.packedGroup 6 0x9395a63698a52e98a5a6f2ce866d698c06a9035a5f1b58135692c4a64a04f5399e8f5205d5a471299649515d45646c54cb3648932680409f0fe809e96094c9690c4a68b85a3f2f884ee816488f01ba3362235a370ea9a3302283052becafaa365a2b7d28135680c1f628c59f72e8897699059f31298cfd676cbd28c58315668e8fa0c1599334d9191631ead25ff548b32aaa3d4fdd48a03893f550dd3b256d80de54953ef50d80e24fb54a766498c6063819a52959934f596c20659669658c22629644831208b2d656cae65d8575f378aa4e5d746432d98641654ccaa396594f9b896bd651ddee7fd84ae84c592777b9ff6132a1e9645cd1a64b58f34fc964a02282bd2a2d1762a255eb63c95fe33295e963cccc233195ed63bd8ee3308cc668258ef6898cca68158eb67d888a68158e78099e1e12ba15d5e0c6d609b8dea4f2aad29a99c7d064c18e06454a35e093fa03894a15e0c0da035978143aca0643aa3d9585c04a06c961649858db0ee8625635c7c61ec9665627c0da03795355fbc0da03795214dbccea62743972e883950e6c4b20e648932ea88914bcc1f24bc512b1a0936d24ed7ee68a42f339382f1017c05e24e4ee72b28ee5139c4e644a58af13b9951470c02a47049632818961277cb0a277570707c9705059c05605958ab0adab35629d636ab5589f2bfa731622c7969ec4a5f2fa8a5d621c376ac8506b2eba4650e0c0d20e040b730680b5251d06a25150eb2b08df290942fb0be895e43a4def37ba8ed620e3962935353286a36d37fcb3e37fa915274c9d22b34a4f09982ee293487f21f88824d4587f87ba1321449ead61ee2ee0b48b9961de2027fe85d285f58733ab8eb65c0586f2348fed43bca3a43b58673ae8eb6535586334da481616ca3a22b8b32615e2ee8f7585337a8ad628e867219f86c6163584f3ae8eb669345fb17e8009612cebe33d58472a9833160ec11a287aaf160dc676a7a940160bcde63778cdd579cac231b95e648a582b25da0c503dcc4295980f5609e24280683fa832581f2a98aca387581b2878935605cc6a2b79109604ceae3ad99b5603ceb658158075988acd51dcdea51d580300a83e95ffd40219d57fb09a80fe0b354032b3858650057f7389a3f238b57ef3ae8eb69ba57e7126801a0ea57335cc85a95f8c4e640047332a88aa61cc42f320682f21d257df00b826260e47331cc8e8d445c35a44557b72dd97b51b9c6e692057db416a4815f5cb1e0cc57d315da5355f3c97686e57cb8338d6a83457c3a1ca0a55efcbd223f99915eecade38757b72e08d495ecceba3ad95fd5e8ceba3ad96f95dfceba3ad99e55dbceba0b748d72358d555d8cde25d7c20a98557579f48a291cfcb222c9873d5d2ce223778dd537dcc0638b4dd33748df55cfe9f292042831af880a15382815cdc6ca37aaa015ccc02e0f8572f2bf8b22268571f046a5a15bcdc7e31b86d62b98f7e04794915b7ccdaaa055e7284812266943c32f583c14d4c9f6012534f6988eb63ac9a193c5cf166928ea26914f173c596de0d49a024d3894a676534f3c596de0d49a025bc95e69e793524d392ba3f8880a66898d69d79a461b8834e09c8542618846a651aa2637585762e08eb27339a4235ea1215bccf160d296dd3c5d71e6808fce668971e680880ea8e95e669196f26769946964868e1d885763c598d55c7d3524d3835a0d795e609c82668fa8ae692181ea0b056f35bc877a57956f3252835a68056db5b696f280784ce76556f313184ca78556db78ca056130a2515b5c3fa7234d175b59a5e34598fd5b5cd129b256630308aaa2cb89da59846931a4957159bc07e07e565b12f9ced547d65a1a88686547565b5d9868e549511f4479f11595e96e57354e73a89795469df527fe85ce85f49ef15681b227b855635fa2fa2a98aca09f826638c4c8b322a13e53984ae80149f30d691a527bc1b228389ee27c8b26a7756532c087450aec2baa99564f6b59afa1759b39591dafe6b685d66cf563f23b80a22ffa569585c882585563b2be8b02058563721f8882279804958bca9e658562b99b8cae27a436f0db8935585c87e5858049589cb7637fa80d585ca0e27a56131249cce00a803a2dc8b820f885aa19a51834609559524cae6934826e20f8486524560f583828e0a49cad583dc360a69f29582c4929b4815a0cc5253020a6fe9488e2135bdcce1248b624044a774948a7519ecdea5ca867929bcc8e35b8a6d574ceaa0b7439b051839a53255636c09b3a178954316f9af92a1d5422a19f3d550c5b616e9efd54fd72a52453f3020964904ecd4204e52db37892d9495d256a1c4d9f3aca965350c5361508d421518d9e5014d430d3853635085465898eb258a4e9f57493f106dc1b68b14d43558880e150854614d953e3a7956220187fe219954293882668be82da2d1854214d93769d68d422b9824202a812e0c48af658392fe5828da258ba649583e8f61148e21582d2fe3758b622f6aa3e13e4e9f14d85465d59562) (ReplayFast.packedGroup 6 0x41a9c0943fc17e9ae80be8cea64e71f8dea03a8b5e8388a0604d88b6217db2a7e8902254d97ad06edaf205f81ba217a0ce8349daa8359f8a25d8bfa803a0c6724891a021904e04d485f2e9885d06ec17e06ea0ce8349daa8359f8a25d8bfa803a0c672480866a941bb17e81526bc91620de90fe0c18f561ac81ba4089cfe0799e153d5c0aa01f9aa906ecbfe0c185fa0549072458837a1ac90225eb952671f8ae63db88320b380c206e8a2662a8f56079a00e76150ff47a90fe0fea026146a01147ae256146a22143fd0fe146a02632a9e1d43fe01232a9e0941acbfa803485f6b49ee62178cab2ff8bae30da58298a46b37d886b12e9dee60fe885f895851e7b1416f45285fa3658d5a32b816e154855a82f885e47aa0da1afa4da40a89f6289485f00291ba5b685fa32b9ece2e9963e82e885e706886a180902a27d8a2680a88ea63790692e9c00a7b39a9617e8cae1b0a6d22d88b8232a82e64ca90fe1468ba543fdece5b6885e2e9dc1a21a90fd217eada39e83fa63f98de808416f00291ba6a585fa4528cae365a0be6bc885e155816e109842a6108ba658f85227069b8a40a89f67c28a262f98f8a3c8883237782da676d32a375563f7b29d421329e592e9c6c29b48b622e08caa0b9932a7bd416f2178556452a0be6bc817e0029a9617e8cae3659ece82e86c29b48b622e08caa0b9932a0c1a50a05b8456676416f7b383ee5b685fa35684621b68dd68b99e2203a8ba62819cf67869d0288d816a05b963d73ddbf278384ca8055c1b804a226287c4ca782485f452a0be6bc817e0029a9617e8d9615781f607c8a1e0c1a0ba7b3a0da71f8dea838ab3a70686464d7885e6fc96560a69cf5706dc1a6bc60e328e8ad61638e2d706c17eace9bf27069ebe148a239836c3da0f7802a9c960bb6b49ee6132a0b982fd73e17e60bb897851e7b260873a28ec2a7c60838afa9f23a4573f464973d7b3dece834506b894a02241aa0d181dcb7681ccdd65c95f637d883fa1019c6580ad16e59c54bf3a894bd637ccca3a898dd803cbae104a71e0175fd32898b3e7e89c7e2b9904e194a8722c59f097e8dfa249e80e267f5fa303799fd7dcca262cf953671f8ae6194a8955ebd7ae3ab97917d9dcb274185127085af36bc8eb63ab98fd7d3c50672455275499f4e50255273ad95260d593f97d8e01e73f83f68335f5f3988f5680a8412896536328e93617d4e23273d84068315f4f0d797913e7df4e3e7a0d613fa15d7d3e14a88a85068305f173418b429d08e962a8a8717c4e0ce7e2840e8284f9f146850e81b4ccf3208cce3e78bba8075f0b27d91422895ef710999db3759841452cd92891914a15299d9452c5fa364914a8918546676cd9267680097b9e0261479e597b3ddaa1329f896b4de1e1479d4102eccae9b481527b980ba03089e63f081c917ec4fa17e514b4529ecd676e01a1329e11452cd9214fa2463649ef60de9636806a0ca784914a7ab99da02a9cfa0fd81e66b4514b58d973a45283f605f9cfa97fa8a9676c15206f8c6a0b6837a58d914a05f8c5aa2a99da2cd88b57bde7069a8801600aa9e205f8c5a31a88bea2a5ee703a81be2798ac63f05ecf31b855d1d6c75a835a06e1449e797aee24a85485121419ec23c0a0c91d6deba1d685067b35ebb857851e7a45eaf892851e7b05e9b34e983e9d593317a2d84e6815e336139a06682ceb26825e2f2cea79672359f705081da67d58cb5e998ca0ee82dd04cc02a0068131772c97676a5db3373872d236c8da0f85d374ca88c15e8d7a25b2597b2dd8c1665e5c8f2ce895634f983e4168a427235d2b2bfa801749cb7665e5ce761994ad723d1da3a35c471299ccd710e19680685ce7d85b4b4ce9b4970dd1c295f84a170ac2da0f35c2745a8e21511d4463a89441707ceb651853c32b79bee0249c1d49ed3c23a893bd476d27a4765c1f2b7aa520209bed706e21e88989767825bf367f888a6885a176858ea26844ae32d18ae16fbe8465c95beb8efa2f952dd4b652c5be73058d556f7c02a12642334b482316f6c1ca911a6616edcca63078d556e2cda61ca99516d5da0e3a8a81d683c35658057a75e38eb65e953334cc93833ad9381061d0ca19d417f6d59a0d001c17e00181856e1c9726285b7f37a86dd6dedb7692054db33581c9535d4da3a894d56ddcb2a9395b733938e4a416a5860f4882163dd23eab958e363898f56dbe2e60495aeb6ba97a503bc05603b5b6b30aa4ad6d9e3c23875b6324e9b5fad3a48160addaa60aa0d16d5ceb63ab9a55683da0a3a89a0d6d4c9b20c15b4ba1f83055e6d79a9c183e21fe80ca19589f56d0c93aa27a4816cadc0a740897673d5b23388a4823788e463ca5afb2a78e1d54dd5360368ea25e755373a895356bce6b66335aeb3a897a96b7c2e68bc5ad345290216b3c8125c65aab3db81256a9e0c6724891a413a4496a4cb3a42b5a8f3238d761379002a408e4e4ce8cf569fc926269413b116813a15b4f5301581da3d45a7349f815a)) (q (ReplayFast.packedGroup 6 0x588c6d621c488f2239cf94dec86a4de54db21a93ef2318d414dec9c6350532f832a152141a24947ee64a9128461470ceba3ac93352fbc2aa381a291271cbee271a0a12fbcbee0fda9ca7fd4bef71983f27374b0b2618d62808a0d20fd9d01261e0d680983f6741472b8918d6a890416f4de8eb64cb40eb8928d6289140a702980ea10793ed03ac0a605b8b3a17e80ea1548546836800a32b9a9626a89ae0e38d9228498a21af8e21164c64643f40eb02985fa05b8b3a1648b0a28480ea14f84260028cae6a589ae0e398a2388438f2ce83164708b1e42b40eb05b8b3aa4d80a617e85922c28a1a03a8a123609b5e5399af2ab989860e38086a04438f43f82ba191838e9c3907e0f683de9c882da1ca80162d79d3503ac0be03a4b0ba4d89aa3658cae1958c1e6ed853e19783dd029c0a62c284d605b8b3a32b809226b4b0b029816e2c285521519242ab94b0b029816e2cea9369e58b0a2fb8d8228691fa5369af210f81b9536c0a64fbd8f605b51fb53687592fbc9a6024cbee024a38a14f8f112c2c44663d40a705b8b3aa4d8d5a17e8b0a15685521518f9a0028cae0729ece26a963e3608d9228480a651596da5eba42e1ac9a5e2314b0b05b8b3a2c28a1247e4b0b05b85fa1648b3a2c28d8228693ee14f800a7b394565cf9af1515e0ba965a6d14fbdb5e4fb94e52c2cb3a47e45930de8b3a9e58d9226a89a62c28b262568cae195831614f8c6a0238bd2628aa7231287f6616a7c61cb85921b753ef1ac9a2a23151fba3689a947ac95698e509f40a99a5424c8ee5154ccf72c9f4e74141bb0dc81b9305caae4f148c77c48cce87983f2807488f80683f6832473f22e88b618ec0162d783e10f2deae83242bb47aa2567b1852288841ff47e93ee4e8416f0ae816e35f8d8207f870e107a65248fa242019a2467849ec267da22d07fc2ba05b8d7e3608d5a07f83ee110843e14f800a8908066891a0ca87880a22e88bfe30d90925fc83ca183861661083a297741ff0ae816e35f8d82356863a12984d6152873e020a242891a15283281fe472a24d07fcbfe3218ba2398a2ae42a90b2436909a07f8c327b088ea427473f48fa242019a2468549e1288b8baa23ba8aa051888d18ed9a20aec16e0ae855215185fa329849a00aa682151800a17e8ca6126a5ce35f96da15685527b3863a252854600285fa99b963e0298d7e5b697ae973855a1548d82356902290b8516706886a1ff902a58a962118ec6b23339f4a97542bb05b85fa32982ba307863a1cf823214fa6c60f8865e99f473f3078ca635f8d825398d5614f842640a962918ecc1e1c38ca635f8d820fb90fe9b183e2ad0863a00a8d52197873e98e8d550aec16e17e8ca635f8d8235688c60ae83ee14f8556115800a99b849a5b69ece58f802a00697ae2ff80a690b8516706902a30d962a42497f28d9860e305a9be3789a81305cd5620c8c168fa9a833c881290aec16e23185fa3298d7e3608d5a6a094e62d08d3634b8de26a1854a973849a4b4a59600a801a2bda64692282ba1b75a8715784a6890a01a8328caa7845a8335f8d8260948c717e8ca635f8d5a1ac88c614f8462002a5ce99b8cae1269a965b69ece58f82e6006803a5eb80a690b8516706872a4ca86da44048c735f86b217e8ca65398de234d88c61b0854a6f648c73608d7e35698de12988c5637c6b2890a01a8328caa2ffa00e70257af2e88bae8085537890a01a1049cf9539d7ae3ad94e54f0d26a7f585ba7be526b16d85e67ce52337ec9f8a1409e59333ccce7c4514b148850a85750ff43fa01e71984167fd50ff43f840a1039cfd43fe1e61049cdd434e25685585127b1506b6caa9ca4d74ccf10083fa7fd429707781e6708416f05b829615485466684b577879dba1449d4124bc3de0f68b5e00583a90a5c16e0a5844610f853e236ce229498305217de1e76a850676e429705b8b56135854a6d79af20a58d9224b429748f9af205f8d96333885e6bc82967d9906a40897ae7dc8adea9488da2504297020829602ca6466fb506b6bc9f6641a9c7e37a9fa22b7aa526d6923141ac3da0f780164f09fd1217c17e9aea33a71f93c249a90d22174ccf1d68306a3d8e22a1f864e2fb9b2a78886ea40897ae0798e6278646eb7d486ea772a0d1310e8aa8914b57668816d24bdeba36546eb7d49b2a101a25225d9e1506ecde29208e2240a8c2a2d5416f356914a36585fa05b84a6152854614f9b5e06e90fe310a6aa9ab80b271f8b5e2dd8136049892e1baa071310daf205f8cce40897ae3109cfea519ec5310d06a3109e5a0769c65310cbae98a8f463ff8c363108bfa23a9f727414ccf333a2566f19bc28079cfe7b1840a148a1e68888646a1c95272b986dd333d06a47a8cce104840e6a19a826ca9cde19183da0f78652a1c80160318de64d88ade22e4ccf6c39b0a808a0267969c6605081da105805605c9ff63c186463b6a8723338e167d751eb47a84127419c221489cf147ae0267968522804506b7879d86) (ReplayFast.packedGroup 6 0x29856e17e809a24e9b5e3019abe0ef8ca6378837a68a839e3108bd29d59db294283050efcb3aa33439f61397850d8c39e0ef40bb1ca81f20f1409b02980ba026841e17e8362153853a24489390d8c0ba026842610b80a610785fa388842a0fb849614d800a6a596da2438362244c2325cf436317e8362a6a91b9243ccae2ce838e26a89ae6288be62448f8a4448c1630898026a443635eb8bfa30d90963cd89866939e1a7619dee7028cca32e8362a3f937e69a907617985b639e8d9a7589dda8ae9c19125c0ba026842610b80a610785fa388837624e93322d08de238b8ade125a3322438b3a7238be6a50490f2b78ad660c890d125c0a602e809a10b8426388893a3788e2e2b79b4292098a22bf8b2226b890d026c09a1258ed602980ba199c93a2d08de2ad386669208c1e1c3a6c60f8801600b80ca4d8830616682513b5c542668449702680ba02985fa247854283686be21c87fa12584922dcaa05247c93a6d7839f307a6c60e783e1026c0ba029809a15b891e0ef894a0c1a6c6575a8f61af880a54f491f02698f6029809a02e856e48f89863108a2aa938b3e24786be080a871247d1ca0c8c32238843bf2d08d06ad39255026c0ba02985fa15b809a252907ea4a8c1e0ef409b02e80a615b9aea24786be37a809a3b590fe71f86e93b5cdea9a8801603280c6939aae62c78b124e2409b02980ba15b891e1af9aea0268985247e6aa9b1a7069ae9a5d026c09a43fa6ae30891761bace2e128cade04d409b17e80a61598c120268306029856e21ca6a200aa70630480a615b979a1fe8a2a1288c422d8a3c28c5891e934439f00a865e35440bb02e839e1ba839e02e8ed6236c536111843e2365a4f535816a2614ed702e98f63b54f9f2ce923ea504ed70e780ba0298ed63e7982b3788306a3d982a21a98dfad38e8d60aced23888ade57dcbd68cf4f9f02e80a63b5839e4ce8306022a7393b5db5e029839e02e8566135923e63894d62618f9e310886aa938306a3d8e2238994ca2d69b55261da523a89a4d1bac54215399a10e7c0ba0e786ea111843e14e88d91bac0ba63d80a65e9839e02e9e8a48f8c4207d830626c86e90e7c0a624e8de24cc9b6202e837215a856e135844610f839e7098e2e388905a2a58aa62b58ade5098e8e3758ed66b786762e0882235282da69b890f7a2aa4e31040bb02e89862438b3a60a853615095f560ad82a17e55f724385fa02e80a65168565243c98617e80ba029890e150854e32ba5ce99b894a35386626ba88de9f38c061ac9a0227a490f26185fa02e80a6329837a24385361b4800a973a4c699b894a4b0804258f933a63894d61fd818e68396e1243c98617e80ba0298ca615984a657d894a37886569988d5224394da9e78e8e97598dd243c5663018d4a6d9890e8685b67378970b350a8022718afea1855f71598ca657da0926ba8de630188c61ac94daa7186be97583068a384a236dd70a965498717e80ba0299b662618b3a36d853a60ae5969734db75168561261db6602985fa02e942224e898636d853a1b68cae973a4c60b98e4e006803a4ca910136dc0a67a29b665e98db607d8c4297f982536dc0a617e80ba24e8de236d99b23a39d2a3544db726180a617e80ba5e986b23848e1a30185627a29b6624e8de24cc8ca63a09bce122865e36d98ca2f498296f3d7a60c185fa32986b23018d4a4cc94220dea66235481fa00aa802273a2ea2bd8aceaaea50d261c0a617e80ba6d9893a26197a614e800a97392d27b399b21c782de6f186166495bc78679dda1329fd56d9c0a617e80ba15a945a6d95bc31188e229928e2e01f8ad62b7812a8c0a9416edcde25088ca60de8c063199c8e35258df637a89d6d9c5fa02e80a615b8ca64cc893a3789e8a6838456116856a1298306637d8de69fea4e6d99549683c5fa0de80a6683846238b8ad6a938ade8f98c41683c0a691f8c7676c8a3272a8c41516cb3aaba9457a008d51261c8c627194ca68a490f532890e27a40bb6d79b6202e854214d80a66389aea26188b23d5962251586beaba82de9449459515c8c6271813624c9a7d3d5c54221a94da2718306ab9a66a43849870299b6202e853617e9aea15094d6638837a51581523d5962221c86be0c182de19383ba683898639ea0c13d5c54221a94da271830653296363d554570299b6202e85366ba854253598e251596226d5545721a94da27194ca0f240bb6d885fa029800a7b391ba5cf98e2515a0ba1468b3a02e81ea706854e21a89c66ba40bb15986d202ea6d20548a324b0a88a31d84616d8c0a66d843c70f197c96e2d3ba0d395056cae9625805aab6aa9b296d6dbce3589bd16cae252358a2550f1c3c635aa15a1409ec96b4e1ea35aa1e56aacd6635aa25d495e92a4954ca303a872a3c0842e3289aa7307a6529b183e22028dfa0328e8e2c88c9e97b5a879db8dd55c3d70e5e05a8343f8d41697d8e26ba82ba21a90fd68ae89a87857473ac9745328cc063538d464ce8ca28ffa33d)))) (q (q (q (ReplayFast.packedGroup 6 0x404927d0f2c09a05383ca33a9a710f2c09a0538d8e98d8ca215483ca6bc4ca3026814e32684de3408d8e06e90ce328855a60994e5328c09a05384de328a1a249f4ca3053809a98d8d8e06e86b21bd9021217cb3a74b41bb0268bca0538c9a36284de33d414f053809a68f809a05381ba367809a05384ee32e809a05384ee3b58f363678ca21b48e22310a526333885e50581e60af92791d6ceaa1d64f37026814e36785523664f3331b8c6a04b4d9f026814e06e8d9d3b5c09a49b814d06ec4ee2f88b42341a4822bf8b2a6128d8a363963662b81b9367c09a24e8d8e4cb9af1366c4ee96e4d1396e809932ec54e96e4cb32798e86237a4ad328c09a05384ee2f89a35193d2a26da436350c8eb6510414f0d8809a0538556153853a24e9b7a33f414f0d8809a193814e32c85363284cb3053864e0268fd64cb9b7a5d74ca31b4a4821188c9233d414f193836224e853600298e6310885e0538d663448ca21d6ceb2537414f0d8864e24e809a14d800a1d68cb2310885e1b4846233d94d62e28b86079a5e633389960c1814e0c44cb30268362193a55a24e4ca30798cce117a0ce141a1551d6c75a310d8e23aa8eb263f4c176be8c29193c36214f800a0268d8e97944632f6aa7d0d8c362193846215685420028a7a1d681f29794a7b5d19741118c64e0d88a7a1184b538079e1612ba1552c2e01285284ae7824a7b193809a262cd8e15186ab97980090d8c64e0d885420028a7a1ac83621938542002898a979809a2f286a929ec1f69794363262864e0d88a7a2314363262864e0d88a7b21a86d6a9d893127dc07e6db493324c8d9e3ac8eaa0d594dd24cdb565354363271898a193809a21c9a2a0d8893208080aa04da6b241ca759193c9f6193856e3f581f24cb464f1939b5e539464f0268d8a27d86b2231864e0c149f71d68fd65ce898b0268d8a363982502ec0ba3ae8eae5ea43632f29eda532893226283611aaccfe33d8a162dc86a9261ceb252c492b835a2560fea025081c2069c146f71bd9cf9081cc129a880ca081432314883210aed0fe19182b9247cc1ea81a4c5243cb5e2d89bde0f84907107a05a2d7a6ad236c0d20a548d771f91760fa488f1409db91cacb523cc46f778481da7b046677b0850285440af02b90e5198c082a114497086951103bc0a203b42970a59d420789c09118cd4215943c7378894a150aaad0e7cbea388436327d8a2d0c8ce7a63e42330e9964a2d8a4e907bcafe8e441a72bfa44d05bcb02927413b63083ba661412b0699ae903cd1c205b40eb0e797a502ed78e3aa9795029cadeabc8f62235409b029809a02e80ea10b841e109872a6aa8e2217e8c1e3298662378823238b853a2b7aa4e2ce9c36628a94103ac0ba02680a604a85fa07b80ea307a6c632883e250886be37a801603280c603c8ade44c813a38885429c540f30c880f22b340eb04a85fa02e837602680a66aa80ea6d68bd6304913232c89069a8a706081c0c615c41ef02e80a6199412b02e80a604a8362a6a80a602e809a04a8ca26aa9b5a3c0a6a29c1802a03186be37a81ee15086f612441ef07b891624a8af62c589ae5d541ef28ba84228c412b02e80a624740bb02e812a236812a02e80a607b982a04a80a66d281ef0269aaa6d4812904ecf9e28c412b02e809a02985fa04e8536153800a7b381ee329a5ce931802a006812a2528d4504ac6d23798c06444a9c604a846107bc00a6a583ee17e9aaa03a91ba1178c763588a326f29e1a740896e6a4813e0548f5258f413b17e80ba02983c607b894a3788d52973854204ea79e975970904ec94a97385421298d5299886563788c066af813a5c2820324ca1a104ec9ea2a788d25fda1a2223813907bc3c617e80ba02680a635386620698de6301a9c623186b21ca886a1af81f607b8306a7d8206080947a04d43c717e80ba02683c60698d425cf43c702680ea6aa80ba0298b0a532893207d85663d5962204d41a73aa954502ec09a02981a602e844610f97ca6b48e2224e8de238b8aa62b5942619d8912185a19e35aa19902ec1a602680a615b85621358fd602e9b52069c09a02985fa0de81a624e8b421258ca6243853a0028cae973849a4b49ece0b999b2393871e006803a010932a6f1891218583c66b486da29e43c70de80a624e8496026845a31d9bb672a935e0f149135dba9b1243c5fa0de81a6029893a1258ca6378809a15a890e1ca8912115945a3789a7e0c1491338baa4e2ce9bc270d490f17e837a06980a624e84963298de22d0809a301845a3199abe9d59e2e2e39a0e0f144970269aaa9208c563198e4a391a755069c09a029856e0e781a61ac81f61ca41a702685fa029856e0e7893a6d78de22d08c066af83be0f181a607d89ce28283068cf8bd241a8e1a1258af62b382a62bf8e8e19286dd125e596515439f3ae8eb25e441a7029809a17e856e24e9b5e3019abe0ef83c60e781a631043c76139a09069ce123018ca60de887a2f4a7567b581a63f8a9ce415439f) (ReplayFast.packedGroup 6 0x803432b0269f1636285469e7a92a21a880e24b90fe4e642bb36386f60ae42fb2d786650aecd8a363902251182ba15784de13b9cfa434841203242bb362854600282fa97e82ba83642fb11e87ba1af892d04cc14a21f829603180ba026856e15984de13b82fa7c5a48290581326a042fb310872a2369f65052c29602e8c1e0f880369b1809a32380c60dd8d76052856e351838e47342970a5887e02e842610b837602684620ca85520bea4829228b2a6119b710bec0ba10b84260ca809a363909e14f800a0a5887e10786f60be8c9a97942fb15480c652d853e002809a36380ba109842e3888462107837634087f62cea49638b927a2a58a9a0e483d2604869665182fa1674393002809a11880c602e83762e69c1e36986a2a4099450cac0ba10b842640a809a118829621f80c60dd83920ca92da920aa762dc952a33d8a2e14d86f626143930a580ba109841e10b83ee031809a310893a1ca85360028cfe1aa90d225b86f626483910a5c09a32380ba35d8426031846233d85360a589850e4df6663983923599091194c0b271f8ae60f98b5e3df9726a7a885d162c4621fd8f21138c6be43f81290e3c6be11841330dd8c122f29a3a31e40c70e380ba02684e2031854a3628d8e04c85737c58d062d0a4822bf8b22324857219184626c8457319483de9aa83daa1c8b5eabc80162b5a48e34041330e384e203185721528d12002809a36280ba6bc94e61ee8c9a243a0da162927e32b8d0271f82ba00a813246ba6ae991a0751eecb522d580ca11e84ae1049e927d9914a9aa86462c246672dc8d0115cc55a031c4e20e380ba02680c615caa761588fd613784ee03280ea199864610da6aa43484127d94667920887e0dd987e3828462103901a43445733418b42150a92a49583de2bf8b2a2d79849031c93a03184e20e380ba026854221a800a1b586be96ea70683698866398b0a2d48d6639ea505031c0c624e40cb032a02511ed0d261f84161039f6624198e6032de5a1449fb1031c542138838e02e809a11886aa1998c4204a8cf661f8b7211e83e27d9801603280c610284160ea9b0a6c385728074667150800a138838e02e809a0f7a7069aa892e1ee90fe1998a79217c0b22b9a8e1138c09a35d80ba307809a323838e0528d460f884e2224885e28091e9224e6c637eab42637485f02680ba15884ee1c38c8e03aa42a43f44e33078c8e351814a1509aa62808cfd0e4c4e288e438f14e800a153855602e842a109842e10783ee02683923f5838e19986ab326846233d466725b9f666398b523599092138899297944e37af8512853439315580ba109842e0268c8e3078d4a0e38a02255902a27a438f14e855633f80990e2c062224432b11897d908ad8ea686414f2a78ac208240bb13880ba24a838a15b40bb02e838a24a80ea026856213b86b207d982502ec0ba24a8de20e280ea03c8b42026814e3238bca301a42a3cb928208a8a162b784ee0529e9a234a2c28a48b8e39181ea3f889c63fb8e12192898e0ca90550e2c0ba24a8de203c809a0538c8e0e2838e0e4856a26184ee223845e11580aa4b6846299291fa9078cf2009885d0e4c09a14e939d0e3cc8e07c89d64bc8d4a28b89923018c1a4b68ade11589410e2c0ba24a8de2026814e0e2838e26186f61178456388a7aa13786663f5438f323853a33f8cf62d7820a0528a9e8ac438b24a83ee02e8b42026814e32388de5d78996264856a3f584a613784ee1aa923226188c60e48bae98a8f463ff838e352838a28b438f05380ba24a809a237975e03c856a26188c633b8de234fa2c27a683220a58456992838d261dce66198985237cc8e14e88dd24ac09a24a8a6215984ee02e814e32389fa2e98cce32e93ed333c86a3284cbb053809a3cb8c0605280ba13b88728b0880e4dea88a249a7c12e9c4ee33c995a90a90ce04d8ba527ec09a24a856613b80ba053975e27e94da328cde26dd8e8d27ecc063cb89fa0524a6302685360538c8e33d86422daa7aa2db84f5199c666832492b026814e150939d237ccfe33d8a02904475b37897b9084c212370472b1d694d50e4e0ce7b1a1561ca839102ec0ba29884e2026814e4ce8c8e14d8cf5231c45e0a5488f78481e673e46ab76a9ab27509a8e22340bb138809a053892a237a636abb88c607a80ba36685421aa40bb02e856213b86b12e9c6b23504a6f2b7808624d48df138809a0538c8e29888c61508d4e35188dea3a87b9231c09a24a8a621388d9a04a88c61b58931298c4e224e492b0268a6e0534393807839288c48af4858ea248644e30268d76053438f59083050bec49a0068cae0de8b3a0e3a7c242082fa6288a625c943cb3a893350c8cad63738e1d06ec2da482414f6d783ca06e814e026a636138929e24e854e04a8c42231892a2e9886a8339e7a8308d660c844e3053809a98d887e13783ca06e8c9a0de84e2a23929e33d86428f888ae11884f61b5812a1aca5d627da86a2cea549138c93a0f2c09a05383ca1388be2)) (q (ReplayFast.packedGroup 6 0x2f1c5463b582061e68bc53b5c4fa081834615192c23414bc73f2809913ec34e08185461ca42071e683464598bc63ca8bc61e6809a0818346459894a13e4bc708183461e691663c28eb21519b8913ed3d20d283561d893cd081c6be4ae83461e6a73a2b985469d7a79e14d90123758b922e38b7631e81068b4a4e65d88b42a7a84fa119830608797da34282063508dba0a291660268ed63cf8bc53b5c8721e8901a41a8ed659c506b0ee852a3e08c4629682720d396f5406c94a3ac8e6a40683ba460876262d501b82d868a46350137288246a4489260b14bc72f196a13fbc34e5a34fe70d396793f0c5a2a898dae389462b5d28e2d040c10218a4fbf0fe9c6133be852a5f488f2b98cee3888e261e3c4522d646ef7ac9e7e0fc9e5d1afc79aa8343471518d420d185423ef86d21b586be1e6878e2238fc23a1880e0cea592a9da662994835651086ee51f4fc31e6954ea59488f22395ad3efc79a3ef8fc20268eb23f94fc33ef86d61e6809a3ac876255f4fbf1e38fbe3ac8fc13efc6d61e38eb256a43471508fbe15083453f2c92e1d8996d0d1cfca1e6809a1e38eb20d18fe71d883565174fcb1b58eb21509b893f0c3565254fbf1b58f613e7eb4e555434752583465ab4f63950834e3ca93bd3d5c34e5184f530d3967d3d1c34e5ac4ef7527835656c4e570f7a706a1c8b5e37993c5295c3de0f68b76900478f2958e562528f461ffa57a0628fc2095a56e3f3a7be0b986d21e38682566960655a95320ee87ea4238fc63bd97121198525395c94a3958f4715085463a1c3561ca4a571af8a563a1834a0d585424f84f370d594453cac34a94f4a573a18a561b59599295ce862528f2a3cda69a2cda836087878e0b9a4e61b4868209786d655a953258195ee57e8dda4238a363ef8fca41b8c46232a4f62958eaa577888657f8ade31a98193cace863ca8f371b595093cac6d6a0b4f0b4ef834e5424ed70d394413a1c5422528e563a8834aa0a4e571b5894a1518eb26ca4dcf4b59261367c5a64bf4bc70d3947d0b2c4868d482ca00b8bc5359d5d266d4d4734197023aa96f934cd68e3a8894a5a44d13252996d341ceb23a896fd33be8f619882bd293cb7a2e18d4658d49fba8d89fa92442eb0ba8a4d33ad91e3a89921337d2a65194ccfa2e92b5298cb469ae97d6a1c42eb0998b460baa3960cc85a206c8b7636b8a6132ec6a60359c3d32acade4064c272b58a7a3df9859308ca0a61b4c1f37687ea6674c135048ef5303cea266643cb0f2933d223c3565264393127839299943430d0888d2fdc3fa32a4baf3159c25285caae2854ba717692692d5c0563f9432337783212d4c6ca51d4a7b3779db129bc7525f44a6329197dd0b4ce560b44a172a593c5280d34265949fb1b695e527acab659849931af953d255d9ee3aa99e5231c82e4d147b36548b2d05bccea286816d11ec7b211e47d71f587de557489f227835a231489f22795c924bceb23a899e924ae6a219d490f8299f8e1029c95241c37e0de82f24bb48df973973d217c95621746fb2b58e1d0b5c2d61be48db1f39345235cb3a19ba375231c35652c48a70d69509227c35e4ef48935b3834e52c488f973960a2b2a08521fccca39c485f34d87e23a18ec11bec7da1be47e334d8c0e92f47bf1158e2d1eee5ce820472325d8e711bdc2d63c246eb60c9caa38846ab22295b51a5cdea09b86ca19d43636608361061e7ee99d8185199c4f21e7459f20c8749164ccc233296e1161c7ca63545731a2999513bd93aa6795c9138d5ce64f868e66640bf73aa21677fa13a800889e82c40bb02e80bd137e35e1b6a41511ec7e211e43630d8a686666447b1f796690d8d1aa0d843d37649d6a1739de10e4e66e95e438f50ea1fd0d8c7be5a641c333181c10cac8a643a42bb161a3390a5dc065969cad052dbfa70584b270040cb627979d02ec0ba12c84ae78d40bf85c9dce1329fc902ee05e12f9d9d02ccc9a137890e33d409b02680ba02c80be3c080ca07a842a9aba6aa30982ba02e80b203281ea10a8149032c0ba02c83628ce809a0a5a6ba0ca8d8e35d80ca3c0838e15ca482496854a2c88d32072438f363953653943630ca853e002809a36380ca02ca636979432b0a580ca02e80b23c0893a0caa6529ae80ea1649f150cac29624e8de202e809a10984629859b7a026829602e842602c8f02388a62e9ea853a22389850a5c0b202680ba02f82961568d763638552151a33a9ae8b5e2dc8c26340a3b207281c609f88061c8429703280ba02c8f020a5a6529aea92a138429702e80b2026842614d86423c080be38884628f88b720fa8dea3ca40cb02e809a13b841e96e40c76fc817d02cc0ba02680c603280b210aa6ae9aaa6a230982960aec56e3639c7e04d8a6e049429703280ba10a80c6052e6ae30880b29a8a6aa1af88d61ba41331ae8125032c09a04c8d8e1bd80ba026813205280c60a582ba464859e9208e463628d5a21f83760ca855e0d884a613b8cde7d980ca4348bf6) (ReplayFast.packedGroup 6 0x3ab85de4af930615d92e669989f1144ceb63ab938e0ec85123ad804603c92de0ee9216a6f835a4674797044835a45c45df0de837e0bc938d144c37e0dd837a8198eae3ae804617785124e182f24be4513011837a0df837681985de0dc9f822168eb6026835e8238d82363a09a825851212c9e7600281f21e59499177ceb611a800a0d780f215291510eccdfa0dd837e207827e19f413336385f904bc5de4f0404700981322e48b8a0dc8046008803e0dd8b6e00c87c64ad886621b83b24a48cce3ac85322528de215685524a58f22480926604b83ba1f3890d1f1c02604c8b922e28046008803e2db886621b83b21f9887a0098b8a0118866008803e2db8b9221b83b2156912e1f1a35e0d591791f9c2060028132219886e21f8b6e2e487e63758ad625e8e2e26788ae485aa763ac8d7e483499f2db8b921f98dd62b5813221b8206002886621f897a38b8b8a154845e33da912267868e4658eb2467499f0de8372322497b21b8866081800a2e2837a0dc8b6e0df8de222b855233da1264d18612322487f0dc83760df83861a29ffa44d9f851f9c13221b887e1f988833628e211f9c7e604c487f04c8b8a2db820633d87e521ec2de3ac92dd1f9c0260dc886e0df8b8a0118866008803e2db8b920ec8206002837a1e4a1264d18c8a18485be16d92c61bc9fcd1f1d1c60d3912d04cc20600281320de837e1f1873602687761d793011f1c132081800a2e483722db837e21a809a4bf87761d78dd64c0a59e4b0919e0d291e506fc4ba7fa413304c82062e2837a0dc8b6e33d85f904cd2b61568206002803e00c912649981324a5a59a1fe87fe4a491be06f818e1f183ba15492011f1c37a0dc837679c9e7a12a9e4904cc20600292660de8372008837600c876611aa06e7ec855248083ba0fc83f64a4a13204c9cb11dfcb5e96945331df993614c877e64d81120d496891dfd18e1f18206002996a344996e646877ea8ea75e38f87660b7968a36e98960b58fea3f7878643c832639c887e0668cb665283be65547c755f87c646392ae1f2c7ca203996d1f2c0260b68b468a7a9f61b38aa62ac8aca06c996e3a5a462749a3751f1c34a5a2463300986d28a145330d6957d0cecafe26741af009837a93340cf23881ae033403700d993a04483525a3404b1e58009010e8b20024037009855a4ad996e9e792ba00d88663f8403700982060c6855a9d792ba0c1a52637583c619085f9009cb862e38b962de8b6a01280269d59381009cb7a2e58b8e2da8b8601285322de8b962e38b6a2e1a756012803628a820633e800a0098042153849a0ea92121f1886e4ac8ea632286a6466404b012833a00d921e585a74e1568035012c33a00d921e25e86320ce804a00d8f1a48796162838b3e21e8a2a1f2a76a728855a20c92ce9cda2661f991d51f2cea246846330ce8036477855a4c4433b00d921e5858eae0d491ed00dc63200d833a270918918cc33a00d8356445913d16bc7fe963433b08185ae2e18b8e0ce863239687ca36485663738c769308b3a28c47cb58d8d7e29346330ce80362e18b8e2e58b7a2da86329d587c918ccd92491433b16b820618c8882378a462955833a38b92461b48565220c6320b68b6a16b80360128b3e2208b862e38e5a4caa98e375830626fc86e38845af25285ad1f2d19a0d5914d18cc0364a3911a0d5915d16bc792081887a00988822e18b6a16b83aa1f18d0233d8b3a36389a116bc7920818b8601085ae12687feab8433b0128b3e0b689be0ce880e275aa7516bc55237340372da85ae08180263c4887a72886d62b9804a2cf8b862e38036375a75e1f2862a5ca8f323fe86329d647cb2da8b8e21e9ca237586d62b9972a0b346331f18792396932116bc63216b915644645af9d485ae18cc63245847c72e1804212685f91f0c85a02647af1eb966662f87ca62c47af1eb87c29b047af5ad87c65aa47ab1eb87aa59d431b0c6aaf9248e0ee745840689c48a32a488a1240c9022488acd217c9fe2174df7157983a1584c037a59e823009ee1147c51e7df8512792451f147850679343830e0a91e8da9c71350c40675d4d176aba711341cd0674f84ce79a4d0713184c27524bcb75e9db61039dc52f1d60e71384ba5054ba72428bca5c74a8b0548cae8bd8b2d29de2e229d40cb032940d05bc16e939454337a826e2a2922e5cd4207150820528ac87a40380491e6c1de70345df7cd8ba617785b27bc46173798df5151deb67a886167a045370898cb90d1d1760f7420708185360d18fce4f88fce1af83565424347151879a08185363f3834634148b30d392791afcae65c34537151834e081879a0d1872913ec2e61d043470d1880a21c420713e85460818bc635944fb15184fa0818e8513ec34613e85462d18bc608186be22c8c42a59996e3aa8d424dd8ae66798536395aa1522ce7bea5946bf13e854622c8bc608196064e499724e39a6a1afa7be8fa8eca67b8ece08d857696c8d163538a2a87244fb13e82061518d45))) (q (ReplayFast.packedGroup 4 0x3558d1a343433b097868a0cea48a0f2433b0dc83760df8c2e3648c6a4c39ffe8609bb282b83f618888f903ec87e22b851201186da4818ae6a1b929a2db83ca03e8c6a1ab887aa7a833a2fb88a90ced31e474837200f83760df803249d81d20ee819a7929e761739e3d03ec512011833a4c583ca3788ae6008930e1ad931e9fe851201193364a68b922db93263758dbeaad80f91adc51201183ca21f88ae699986234d8afe393aa768f288210cec04614483ca3788b4221f88ae1b692062b99a660ce8a3a1ad8a7e384887a47488be21788221f848bf0dc83762df8032239834e2b3913a0aa8a1a0e0487f22b80461448ae60f2887e091833b3788b920088b6e3758e1e1ab8d923628d7e230833a3a2487f01185120f28de222b86da4818ae6a1b93364a68b922db82464c98dd638786ae30b887d22bc04603c487f36f930e0088b6e4c588be22b887e47448af0dd837e241857649d9ca20eeab264c9487f03e888a0d3931e89e8a0e44e487b01185122b98b922dba3a63758e1e37883c91f1e7f6a3b47979f18271177eaea00245133ad8b922e28b7e2db92861448eb60d491e5144ceae3ad85de4c087961f183b21448eb615d92dd1f9c40671647c71448eb6) (ReplayFast.packedGroup 3 0x3300c837e008837a01185124a6933600f918603e91d2ab080f20f283b20bc89064b2876249d8ff21a3857602687ce4c9879e2b58b36a5d8dba0c2821e9378fa23ee86260ee8356481853a44e40fb144804600f834a461403f22b803e03e80461448ae64cd929a2e480222db833a1b8876202683ca1e78ed2378a8be3758f229fe433b22b803e01185124bb99920f2403f01180f203e80461448ae64cd8b922db803e21482463758ea23b4933d00fc512011931e03e8ae6a1b929a2e2803e0dd8b7e0df91d20ce9206a6f8c6e155933e4129276a2294a6))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,4439367833957769871),(1,18427031855117),(3,31321311876),(9,195),(12,163),(13,20573386804),(16,49096748),(17,98979),(18,49641004),(22,28368253576),(23,20080191621641),(29,11407790846519817),(30,64333509),(36,63277733),(38,96316),(39,2021454954838641165),(41,4584082397888352904),(43,8670640303837831),(44,16524528930983),(45,16452060548745),(46,8390121213713453),(47,1126066365877624349184056),(49,8951426472575045),(50,2346345298502241243145),(51,7294593028919431),(57,4440035305438400664),(58,32262672424),(59,4758337235311401481),(60,63013027),(61,2021311945308643337),(64,14868147417735),(67,1792816911374168958090),(71,8105694123085977),(74,34154303528),(75,3393193098364351029),(76,16589494768804),(78,3681705212537492007),(82,4257390679752448008),(83,62245575),(89,713739135548108042061222406),(91,16588957899409),(95,34144878668),(97,595709342751437119426204292),(100,8951003642339855),(105,33750620868),(107,11770663865476),(109,16383070518923),(110,17480567057563),(111,2179928138068048238116),(112,8317820650936849),(123,33750622413),(127,7048439728725001),(128,8212343653734025),(129,98989),(132,25012299415),(133,32932980379),(138,2217435532710757042752),(140,23130362021),(150,11759150042734097),(158,25546276491),(160,34276208273),(161,464974794372855199116844566),(165,4257883673281452552),(174,4006810747158736015),(178,593395530803039880530439312),(180,2171499380148477453466),(181,11056490701675039),(186,523202220061361714762164369),(188,17548612031647),(190,31870261420),(198,7507628108886673),(200,63819989),(202,583790357659621244750611606),(208,34270697119),(209,12668855471769),(216,8950049662385215),(219,1121344577336142238944393),(224,8177090298974249),(226,22279225379337),(227,2180145022593905227320),(228,8985096865274015),(229,12814753959548972),(230,3838263435479565),(231,31198638245),(237,8636626584839842),(239,31729752721),(240,16935783854245),(241,34276202129),(242,34141718080),(243,25811300496),(244,7330603511867916),(245,8811376984816277),(264,14596634151561),(269,31322895015),(270,61165193),(276,61164169),(280,62245560),(286,13215379258939),(287,10492576661261834),(288,2310084218940549592243),(293,917783781660757141558409),(295,34288006815),(296,14934714949769),(311,16517546455696),(312,4582425148228403257),(313,16868134976171),(315,6767926819455033),(317,4404043960805577378),(318,17205419931306),(327,3068299641460907556),(332,62971956),(333,1699771376683565986321),(336,2217218725509240795797),(337,3753481068820852238),(348,3465176599360727593),(352,8318039591262733),(353,12803062399551),(354,4349824844356481186),(356,4330644128664934942),(359,1201790395014625859550362),(363,7789034372682911),(375,53835308),(376,55407795),(382,31724754084),(384,25954172462),(389,32138703032),(394,15973576976568),(395,32403189417),(396,4440072760777331362),(398,30779985541),(400,32677943980),(403,1206402839224251176275106),(404,4349648093426037385),(408,32927468169),(409,31860030138),(414,16793102020262),(420,3283973027713274392),(421,24608591001),(422,6415121008322606),(426,1848138525760841613336),(427,34289607369),(428,4185966545633048617),(431,50687641),(435,7507628377325201),(441,34288004761),(442,14595962014392),(443,1755761188222988210702),(445,2898338761752727808543),(446,33081643221),(451,62738057),(456,3507137474293707077645),(458,34154291216),(460,34282503327),(462,31859234459),(463,7473132551360679),(470,34289602761),(479,32275024590),(483,17005031803545),(485,16788125427728),(486,14311909236232),(489,13219151821887),(490,8947705116393019),(491,8950049656045114),(492,1201717149633297955509914),(494,17549016783019),(495,16936186499721),(496,96321),(497,4602340194603580564),(498,8457533945356852),(501,6414018142828056),(505,1570932399916663983652),(544,32812423864),(547,24740186777),(548,13215383746624),(551,25809723516),(552,571710571884712209429369989),(553,10878110958110),(556,17475185950232),(561,1201661267770099004636205),(563,3981685824983572),(565,2310174889756229999258),(566,2180144529035711241773),(567,34274367659),(576,4439367422055885961),(580,32262679606),(583,16447085301927),(584,2254688813903179185193),(586,2273153362443047611526),(587,17487008168506),(588,34154295440),(590,66707648),(593,1097585026463819270525060),(597,17487008167994),(600,32408182473),(609,32262660112),(610,8495746142786724),(612,16793506246322),(620,31316855445),(623,32810042045),(625,3393192273727485993),(628,2272956331818946997391),(630,8811239142405263),(631,32131618447),(634,8811238056861839),(635,32400817809),(637,7470652195152009),(638,32399250073),(640,4421882509931936428),(645,60934355),(647,3429357877514492453),(655,16868810248357),(661,24474636455),(663,16868810250405),(664,7612353908391574),(667,1071444671194625501716),(669,15147331836069),(670,63810232),(673,3429009824908079669),(674,4006951485185012879),(675,8597930790430773),(696,1163698193149439382459524),(699,8317828324186157),(702,104124),(706,3429362083093313581),(722,16524807344271),(724,25549431961),(725,18422729284105),(745,4331810373224440457),(747,60649641),(752,16937934762168),(753,2180108993244184992281),(754,4185826082997948940),(765,3947871134829069),(768,576432513333636001116460041),(771,8950049110523958),(772,1755833985929841288330),(773,8672155090931366),(775,13449173906779695),(776,14251960902280),(777,1140141755256801780122778),(784,66707502),(791,2264057852479580756117),(802,8316179056717869),(808,34279357628),(810,16524007027367),(811,53303467),(812,1206402730291992617123490),(814,1699771374482927921169),(821,53835935),(823,34129078288),(826,34140091444),(827,16868546291916),(833,8314800882080270),(836,32262944308),(837,16247771711533),(842,16655798596275),(844,13287999170590),(848,2996167610654005257),(849,34154298398),(857,17487007119414),(859,25009673893),(865,33077704917),(870,62214309),(871,2254868888762667050037),(877,25550747314),(881,33202208414),(884,8988606929140898),(891,4602484437591616670),(893,4186426145261047961),(895,8142461599575702),(917,15284762661031),(923,4602516254844601497),(935,11566116268072),(953,60125335),(957,8949632772144186),(965,28507678796),(969,2200646829842644494),(970,21244213273),(972,8495464674823300),(973,34129075225),(977,12803061609489),(980,12803044304913),(981,19359885343),(984,21246320764),(997,4404040798633543733),(999,66944188),(1001,19341007897),(1005,16518620176438),(1007,1700059608434509893128),(1008,14868419800243),(1013,63012910),(1017,12528165349393),(1019,21238933521),(1031,467515926560486560672013865),(1032,17477333438480),(1033,3876132708717081),(1035,14504562663920708),(1036,13288275007135),(1041,8597655107217461),(1065,2226658904811106280068),(1071,10281332988987913),(1083,595841901650059670799327369),(1085,64345812),(1088,14593801921668),(1089,17549412349081),(1092,33070351017),(1095,1700312869611606403622),(1096,8670227448565957),(1098,8597929985077813),(1100,16524007542949),(1104,15969948371080),(1105,2253823700566001347110),(1110,2143142813759340562441),(1114,32943993001),(1115,14175572082191),(1119,2273100447004601445543),(1120,17549384244248),(1124,66968763),(1129,1755761610436258590773),(1142,2310156276534587522731),(1144,1163957006858768323521670),(1148,64072340),(1151,2996110820121608),(1160,13971298000521),(1170,32931924617),(1171,8599305179916812),(1172,24741235337),(1175,16039743163029),(1180,15691170269845),(1182,17475185946640),(1194,32807694520),(1198,34285650585),(1200,25953136799),(1208,9291426235685385),(1210,17001810571921),(1212,32132929679),(1213,7258927217579142),(1215,8597930794108981),(1218,25945780782),(1222,3826102569230699072),(1226,17209721459866),(1232,64346835),(1233,8316591373581357),(1234,8985096728695962),(1235,32267927636),(1236,8495681051632267),(1237,14864787777672),(1240,16934843550870),(1241,4403690879865155742),(1242,4403828994703911461),(1243,8848146066405549),(1244,16800215557785),(1245,12806566536857),(1261,6839056588160665),(1266,14869359047304),(1270,55918233),(1276,23129574025),(1277,1848031006371625574409),(1280,4439367835573112470),(1287,17209454072986),(1288,63037151),(1289,32939009701),(1290,16518493853352),(1293,1848139093323991232521),(1295,63250988),(1297,34129075216),(1312,32932974757),(1314,33737496207),(1316,13288409231001),(1320,3609646665553687049),(1321,7261196034015247),(1322,16246438725771),(1325,17480554676240),(1327,13763256029200),(1330,31327623305),(1337,34141720616),(1349,17281662946454),(1351,3465179634828864040),(1353,14937944845480),(1354,8989291306385038),(1358,12664957903493),(1360,3807312189445138980),(1363,34276210847),(1364,8949636804935208),(1365,66974910),(1368,4402949945386101284),(1398,4601777106941726887),(1402,8458288504265240),(1405,8460704581505189),(1410,12804953030294),(1411,6485626675287065),(1412,3429292679000839848),(1417,4168023892815326354),(1418,8423386415454379),(1419,64082119),(1422,29706755211),(1423,4258023999259302414),(1425,4403371605406804516),(1427,4402949392941738532),(1428,8811305308611754),(1429,17480556773400),(1435,14313687686277),(1461,1700095637231528856072),(1462,8319480007544877),(1463,4367980190407951522),(1468,16587346767513),(1473,32132906127),(1479,4331669437093847689),(1483,33743280836),(1484,8530448536653991),(1485,64056985),(1493,4331843912636899470),(1496,17555741061324),(1503,32261046842),(1504,14871911820953),(1512,16518485696542),(1516,32252133912),(1517,32677945038),(1519,1163919969255432826212502),(1520,537785035406545107214168102),(1523,3753903273618465805),(1526,8988401048061090),(1528,31859242155),(1529,8248834239844517),(1531,3356599552448143881),(1533,4440002117157089448),(1534,14868143219335),(1535,1163753641889579661873302),(1537,605626663521474650092150927),(1539,17475181249048),(1540,34139046454),(1541,32400839364),(1543,64082071),(1547,8707133160381090),(1549,595950589974333982390177942),(1554,2217886738614036551834),(1556,7825593401697430),(1557,300138674135202012910626620570),(1560,34291180239),(1564,34132754974),(1565,2253931998887926067253),(1566,153671001157223430222937863046298),(1568,1995749427243638925457),(1570,7826077123966635),(1575,4581578658210390537),(1577,8988608282337442),(1578,2263912680934764524181),(1585,595841864684408446962971286),(1586,8457467912577063),(1590,5586648824694726185),(1595,8458293872984109),(1596,12667513293465),(1605,3717730234682861615),(1609,4258025376601632813),(1619,1959036859198928617502),(1620,17488499274923),(1624,23380213656089),(1630,32138703060),(1640,25278107813),(1654,4512236459305571482),(1660,32274487341),(1661,3842321367702025),(1664,16520779501705),(1669,17482446314560),(1676,49367685),(1680,51726893),(1681,22591899693),(1682,32140284461),(1688,1804116892665793037),(1697,16868812359828),(1700,7825389253645962),(1715,25146769046),(1724,66682926),(1736,17555471321272),(1757,65903292),(1759,16999529140376),(1761,2263985301754173794961),(1785,17487961642190),(1786,6836922118378628),(1802,25810514064),(1808,3753621806042347573),(1809,31455794733),(1932,32265830476),(2058,7258857687505935),(2080,17555460282539),(2081,17556546607275),(2102,12530075127975)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156852204681f62678ae60fb82063888e2e8a598a22708b320738601270cae61188629267c20649481f6002828f026828e13184ce764404f00980322c88b2a07b81a607c808e01381621c6a9f1148c55a0208b3a25e886e15680821488b2207b81a625c81f64ba82be628aa01148c0260fb855a020886e25e899ea338ae65fe886600c93b608198f20029556310996e353838627089aa32b895e4d180ba07485221439e4d270c86e5fe82060fb98f200281f607c82ce4f28ab22af83daa40851e02e499f2b98b72256897226a92ea5fd497b156895721b8481125c0260ab849524be4c617e491f13184ce760490b0b7999632f998523ed51e1a2869e1a9958d22cc47aa3996d122bc7761da9791217cbdaa6b480b2019b026ee85d26e3480720195426ce480716d85ea6e847fb2b98e290bce57231f85a60bc466b19a9e061749dd519ac5b617a9de9180ca3a2428bda299860261244831e48481180caba5fd44830818642120a97e4d0846233d8c96324838e19a88ae180466b2b582060208b3229d996e00283d60918a722ae8b3e268a96a19a812a0e186a66c1466b444854e28b460308184620e385ba1908482a5f8ad60208b3229d8cf6326996e00288668e98c4211a85922a187da35145938459fae1739f29120c2061188cf63258c920e3996e0208e2215287921208592aa3904516ec92e255459315282061188cf63258c920208b3a0f582fe5078aae38944832ce85e2120454b2a692a9142c50a85185b684b450b17a85d28454347152800a1649d82142854a002855a0d1a0061339ff61c0879d142dffe7fe8556156854a07c8d8279585ba802a082142884e39e98d10becb3a0be450b1429fae14585227e1891e80245bb152800a164cc8a0d1cd8e7ff404721980450a4e502a0c94ed011c0260a4834620d8de2164a64a011aaa5164c66a0a4834620d855a4f48de21648d7e992434715682921548206002916618087fa0d185ba026877604447fb081800a19a809a1d7811119ac55a081800a0b8875e1d9a53a081800a1d7876656043475de997e52699ee0d1835656b43470d18eca0448ece40745bb1568ea23bd459300980461d5438f009890a33d8b8a32397d90b8c86602642931fea9c2201880a2198292081800a02693d21d98f2a22c95090a4c55a0ec428f81384c278a41c3164885d043c20635b4083081808221b897a0b8408300981c20b88032081800a8b7a526948801a007810e57a82e20818792948808294981c2a138206002886e35b960e12f82920a5828e75742930a4829a6fd41c31e480260b88206267a526948801a8b78032007810e02088fa8b8a84e00299062709c4e219aa8e107854e19a8d6e27c81c273581e677941c319a838e56995aa55281c10e3c5760e3959216e816a75b49f34e893aa94c93ad270c2061b4a2dd267c2e221b820625eea8e388490f2e09a85241c906243a186175a219243c90617b85ba87549077de9f4616f9f5923ec2e221b996e0818866aa39556388a5269fd46f31e4903119ed44e0d595750b8c6f200982e2081a84e14c97ea23e996e219867a21b80323ac955639b958285b8e0a0a69a0272f46f30b88206002a84e14c88fa344996e21993463ac95566478e469fd86f2a1da12523ec2e2219820665b894a1ee467b21b82e2081800aa13886665b8c8a0818d121ee42e31e482e2081a36219e48af29e9d1e8e746b72bc8b120c2467ba138206002886e32288660b886b617a85e622b848619e48af219820600288ae8d4aa2695c94929fd95560ec48af7cc84ae75c46b721b88661ad82060028c8a36e85ee19e887f21f9eed19ece223b3a87619ea4d22d98ca91adc20600288661ad821e9fd955622b88bf1f89fcd22be352a89a57252483b11adc6b621f84861f8487f7c184be75346b77bb84867f342e3a138032081800a0b8a126219886e4d18c8a18485b616e85be1ad887e1bc9fc675e9fce8f09fba25d88ae3ed82de5b894920d295e922bc02635a8cc23aa9fc22929a5521fc206a13800a19c9d9a21f816a22b8eb2526997e3aa828267b48af67982de525828224b487f6778eb267847e381884be76846b77bb9ef27bf9f061bc8673a0199de33099e10eccd460d2a9690b8c86e21986b621f82068ca88660b883b21ad8492733815a2d88b8267643b32af8aba19ca84e081800a4a29ab90b8c206973a6d221986b68caa84e002887e3a483b2153849273396120b88b622e08dd61f8932921fc2069738da6a9d995121ecb2e5078aae2f0a9e91adc8661ad485f5be8cc65b946b7081800a21ba5ce41183020bf86b6a9d8992388972a217838604a845e12489ba943485f21b8206a13800a558a9f28c287e34a29b810ecd7561ca83b20779d911adc206973886e8caaa761cb8a7a2ae99524ca46237f8a05216f9ffd144ddde77c85b676243b3081800aa1387927b79d461328d6e799437728080710cee45e26942ef009803266b40fb3788dea209403f0098f3a0bba809) (ReplayFast.packedGroup 6 0x6c8e6d0b4c2d241d41ab3a9906a4209941068e91a26b40bb00c82da9808b360c2803e2a98aca09f80ba068832650f41a31e485563648e3102ec0320098b360b6830a00f832e09f8aca2b18aa63cea60202981fa156855697c86de31a9a7a8d340a70b68f3a00c8b462868b3a8c480a61b38a7e068895e058932a1c6a8c1029c2da8c48a1a3ce855a50f855641a80a63628d761e7849e31f83da06a807e02e41ab00c8bc21e7849e0b6a31241aa50e33d81ea02ec38253940a70b6a31250f855641a855a00c8bc29438b3a28689ee269923a0ce895a32b81aa33d81ea1e7881a0ef80ba35f8d560298b5e23043bf0b6a31241a80322f0881a31f86de32288fa1a683be64584e10efc35a1a495190e4c3920d283525724393542835a5b34327156879d0bcc28208197b257142830a09506a5896020c985320bc95c62038fce3ed90ba1e486f208495aa15da11e55942f3a5896020a095060c9883a1e7881a0b69136127a57a3b581b24d28e9a0bc432702682d70a09506a5896021d382d657f87661dc95aa57187fe0e442d757f8206571876e14c42830a08352571428344f95aa3b195fe08187660d393ba0a082de55982d63fa87860c9819a57c809a02084820ef513fa58894a5804ec70a082de1f495fe08187661b8a962580809a37886d2218952e14c8ec6964838615d906a7f642830d393baa58828258051370d793b944bc6a65e3492f3a483d520fcece1219735002c83e00244a7129892d0bec4a60be5127129a3cd0e3c4a60e3437712983752a2c4a62a24df71298df52a0c4a62a0416f05b8009446c4a663c42070818009237c4a62374c131298c110e4c4a60e447bb12987b90d0c4a60d042331298231445c4a682150ff129a6f943cc4a683650eb12999a1190c4a619050e71299a9132accaa00250d31299849432c4a649f50af12997e5427c4a64fc50931299629423c4a65845083129a98535bc4a635b5077129a90141cc4a6582506f129925141ac4a6a3e505f129a37d297c4a62974a031298a0101cc4a601c505b129a7a9412d36e0025033129aa8d406c4a68b75013129aa79403c4a687c5003129a9f13fee8be0024fe3129a6d132bc4a632b4c5f1298c5d3f2c4a69484f97129a3e13dbc4a68c24f3f129a8493cac4a64004f1b9a680093c4c4a66ad4f0b129a5cd3bdc4a69314ed7129a66d3b2c4a65fa4eab129a5b93a9c4a6949499b12989991b0c4a61b04e9712992413a4c4a68ca4dcb1298dc90e8c4a60e84e87129a2f539ec4a63c444f313c800913ac4ea00244d71358009136c4da00243a712983a50eac4a60ea455f129855d158c4a615845671298565124c4a6124453f14f8009340c4a6340449b1298499339cce60024e7312990ad1e7c4a61e7453b14e8009122c48a0024e6f5ed82f1396c75e026483f14e86dd150c26e41786ca20f9632150456b129856938ae9ea4d0a939382c65e24e4dd31d787766794dcf0d3946935ed3ae54880de5684d4f9758cf5142c50a7ea9fce16f9fad351c4ae19a4d132e48e212dac206a0e8d2612646cf00c8b69009c0261b3431b0098319343c0266204cff009a5b10bac0260ba4c270098c25061c026061432b0098329193c026193458b009858932cc02632c4cfb009a5b52b8c0262b84cf70099be9333c0265f64cc3009985532fc02661e4cab009982d323c0265b747f700987f513dc02613d4c4f0098dd1310c0263824bef0098fe11d5c0261d54bcb00994192f0c026abf4ba7009a3bd2e6c026abe4b9700997c52e4c026aa94b8f0098d792e1c0268f14b7f009a8212dec026a524b730098c4d2dac0268b2424b00982492ccc02668e4a93009a2fd29fc026a024a7700990c9293c0269bb4a4b009a47d0bdc0260bd41ab00981a928ac02692149ff009983d271c0268c8499f0098f6d1e2c0261e24843009884125cc0264a846030099059148c0268b443ff009a2ed0f0c0268bc41cf0098b99013c6d601340b31dd87665d3404f009820602c81ce091824200c804e0f0a2d2939855a33f854e63c85fa7338b622e08dd63e5803700d83c73ac8531013c04e0f0cae65fe404f00981ce00c8f6e0c082fe090824608d82061568082120804e2578972507a48e07da949073c02654e82be03f855a0c1808200ca2fd02cc792a3780b2081854e15698f207383c604a41cf08185fa1568cfd02cc20600283ee15685220738ae61b5859a5fe8b5a0af83da0f089c627083fe081800a27184c212a860202c8ffa3269c021029db50ffc20600281ce1b58ae65fe82be16683ee0f68b5a0f0852227189c2156899e12d83fe326a3e23fe87f90ffdc5a7df83fe7eb49c327084c627f9cee0fc9ca527fc40a0fda0b5270c9fe27083fe247a005270c9c27e749ff71e89c3133899d0f0c3c249c499f6fe9d760ff9d81073c5227d281cd180c40e0fe9da502cc3ee7859d9677f84aa0fc8bca02c9dad073c1f6148855a081800a494899e11881ce9a3a5e5073c55a148899e0818ba6)) (q (ReplayFast.packedGroup 6 0x1a912a13c9fea05c850a3219ff2081904620180323bf8f068cb8eda4359fde2f4893a0bf8302415a2da07340071a0806a44a84f27fa809e05c850a0518c867fc8bb2411880602a82027fb8d7e33490b68de80061a88686462400735f82066818c0635f84f200181820bf88d6075805606990e2717409f411896e25d809d02adff22ec90463da8f728cb8eda33490d602a420311d847e7948f027e04173136912902ac96e027dfde497862101ad12a17a85b644f809e01a84da84b406b1a0866a44a84f24da820616d85ea02a9cda0808d5a2ee806a07da1cd01ac14601a820605c8efe61a823a8a24203075820108ec3ee15b4203356856e1178d6a44b40ab079814613c936a10290be3d0a37a44d409f1a0866a01a912a44f84f24da85b617a904620184da142814634a9eaa080809e736840a9a490bd027c5b617a809e117842a44b8bf6827409f02a81ea01f85b617aa8669ac82a20ac88ea0aea09e0fc809e5018c6a44b420316d85ea00c81d60bf8302079a1ce736807e02a891a267823a0a882b25c1a1da0e682ba9ac8202108439b0fb842a0e68506827491b16d85ea0498e7e117842a108c8ea44b809e827423b0758c8609981e68739cda0ac823a0fb83f20aea09d08ec07ea90a632870896e108891a08e8cfe2894d2b13c936a077814601a8bba461943e34a918f1a9868a462c2f25cd82dd461c20646186a61a7868a4ec973651b5187051806a2ee8d2944fc5b617a868219a84ca067a1d5351cd4617a85b66e94d476cf85be6bf466b19a913d067d2fe13c880a411918a0bf8d4606785be6bf91862c8888267c8996188419f35192fe13c904620282fe0c09b3e3af8882118819d351d2fe41184f246283021e7880a17a85b63519ba6622a12d462d2fe2208481461d2fe13c880a41183d6404888224e51836ef85d26c1517b1e7871a0f551777ad81de77e51736c59b9a16d9bad2a1ca8646951676e59baa16d9b11458e43e93c9909457cb428b6a481455e16e770897685a51532fa86291fec6da1fe514f388952638747eb6659a2e0ee87ea837514b011869e1a9965544fdd7e16f9da125cc9723b0513701a817110cc432163512f16d85ea8744a6700b80162998ae609450bb2a88aba16350837c685ce823507741d87ce303cc0e66547cf1f387ea67450771ed9811405cea25b443bf0ef8b511bdc0461d386f53fac8221e98ce9346d52a289447b1eb88b211e87a933acd1a33a4d2b9a4a2890cdc63e36a821634a83353edca964d08e1d3e3c2060f34f5744b82f13b7c5e22024ed7090899eaaf8bc9265c99674c45ef011a61ea8985e71799f0281485ee7ff45e71799f7617a9f55179c5e617fa20d3b1c07e9d8a5f13a6c4125394e6f0ff874938cca7e5e84dfb19186dd349c3526a84d1b346a03a1759fd9346c5fe173a1b533adf3e7bf85d27db4cdf337a0527f885d67c04cdf337a1ce1739f75337c5d217f9f4130ec3523ae97a12f0e40a09c834e5b14aeb7e99eea1759f812b8dc2e7174a7f0d282f127bc35a54041c363b835207049a72699fc21329dc5269c4b212f9d95259e13a88484be77f48db7909e561739e9d1e1ca7e40546e78c6860919de98219d467b3629c7d18ccebe2f78d01127e9be15743bf20b83b7a6f8de22d08ae600c86e609b86ca71f97361278d2609283b66314047011879201184e218c83be64e867a206ab0519ec04618c83be5c68aca911ab0918cc0461e4ab0a13880461e4993a097cde20d2957a3ac865e66c8ec214c988e64087a23428d36a6f825e64b9752066aa0a3e387863b78ae9011c67a18c80460c7869223c467b01184e219e47cb3ac99391bcc86e1d540471bc820618c80320d3834a1f2855a011a5011f2ccde01395823a895851bcc63214c86f23ac8f551d5d48240c8e211bcc04e14c86323aca54518cc0320ef86321bc855a1f246f31e7863250f84e2081867b0f1993918cc3be1388632081875518cc3be13886321d5425b346825918cc3be19e80323f381121dc8de247d880e9558e46392a5921bc86322598356518944a3ac85323138b96236942d259cde200c958255c8eb214c8c4e2e59182236c20a40688d91dcccde93f83563a8958119ec4e2644991e3ac85321dc855a19e4773138991233aaa3a01383be0d3944d138c7723ad84e1256c53e1b741b70938a3a29f8cf60308ae100fe3a68aa8ad63788b3628e82da2d180323ce802600f8a7e2068ac60cb879e06d895a0588b220028e8a185a375256c032009881a1e784d906dcb3628e8b4606da7f2259952a47644e304484e11dcc3520ef4757044957a1a6c35a1a646cf2b280fa8a7469b0d594511a4c79e50f43272068325138c35a560432795e8ed60c9449f37e8b4209b8032a6f8ae61b287569228d265cd8f220ed82ca5ff43bf12783be5a38eb214c855a0a4449f12780320ef968e34c8eb23a885325a48047a6fa79e1b592ba9d7901a0118bed127c2060efd6823ad968d0e0cba22ff840630e4327) (ReplayFast.packedGroup 6 0x1f794e919ac99e2b98101196e03678984c288941db076916e4f8465787a84be77b462323b91b20188ef1165e1fe89b840283a43ab68c83a9142c0ae04944fb4ff834e587437f2ce837d0acc2b264944e36f29ac61309b2d064c1925bb819659d42e32f88d010acc91e78084c2801425f32b90021658491063cd0658f40370ac818e01180361cd825e36c84f90a4cae63df425f01182b206380361cd84e28a3a85a09741d769183a6007a41900dc25e154850a0818036075886a0b8911a0a442e30b8825e21a82b2063850a1388036075804600c82922d682e62b9a9c6a808f7e31691620f042e309784e2154a6aa21a82e2063850a081803607580463a786561968622a8a465b063804636285f9195c3c614284e200d83ba3f94623976840e7df84b675d42e301180990acc046026825e081803614282b21d98f510acc0361428fed063c25e0ac86d6063825e0118871063c25e081855208c83c614284e200d86227118fe23c28f2a40088360b88e8a3418ac20638196a929685188c726097820615482320f182b2011aaa29398622123815219584623404657142825e0818036011809a341818e34c46230978206154823213890f214280360758046432849a2d88b823a7809a37589c238894ca0a342b30ac850b011825e00d811255381d61dc44e30978fce09786be0acc036075829102cc0b25d6425f00d81d61424037138865664e80365a08622011811202682b2ac140371388656188804600c993aac1825e64a834a55e831a00d9931097c4e219580460268622a31825d195c55a18845af95b8fce0b68206a7987fe16b827a304462351884e251480463a894661888206011944e1d98099188c2e639388028f488561d0a7ca00e8b69186c15243245eb2b788a916fc1125a3450b23c81121a6a74900dc036011809a15682b355e993a0d2968266a825f644876650f403701384e200d83c6011809a64e804e044968228d803239783b60ac990264b819a2548f2609799110f1c5be50b83c6556804e14245bf0d585bd0f1c3c60d6988d16fc3c6556850b044988e0d4965d0f1d89a0f1850a5978112556855a3e9450b0d3834a50b804e556414f6188b2234d98a605389e50acd8622c88d36283a926629814f05382b10cac96228e8ad28f68dfe37c832a2dc910911fce4a457447712b9a61112cde630543b719783b5070c082070433b2ce8339110cb62243442b1ed87cd0ddc37613c442301a906d102ca0213c40cf03f80cd0fccf9613c407301c84f10e6c10a03f837f14883110bac37e36a81cd0b7cb7e28a8852099a29e34386360c186fe0ba42bb50888d50acccb233e42a31a18a6d0a6cbe22f58d950a0cafe5944023006802200788a108bd85e08b9c6a744823b0fe9c9508bc51a1439c85076c1d6076a029080cc72110809224f41db45b96e9067d4a250d418311781ea15b417b0b7868e0bc4177243849905cd99a0d496a5050da22089965503de76ea64406f2a8a95501ac44a4274007351800616f806a01b40bb0bf827e0cc865652283d5027c9ca5a7406f1a0850a06787e100fd95229ea50d001c06e01a80061a0912a2199fda7fc8992388845e9b69f82067861a7fa8e625da86a656686229d78d9235940071a0904601b807e01a912a02781ea03d80068fe825202e803e24e400701a800601b809e03d8682411912a20183020508ad6943819e39ca125050c06a01b809e03d81ea1a08142734817223e845e4d941731a090dd050c68205c86a21a78686538814253c41731a094fa1a386a65a6961a050c45e5c540f707a868241180320ac81162e180f67f68b5273481422119619050c69e1a2969903dc68200c90460ac8b86371aa01027d12a1a090460c082fe001880615a8882849879e1c68f6d01bc06a1a086221a0904644a83020bf8806001806e01a9c5e05c809e363a12662290023db409f44a8682411829a794866a0768142015817a0679fea84981824b88eea3be817625b809e33189767f982827f7824241388ea03d41830fb942905ec866013a9f673482f23ac950905cdc5e44a8682794866a076817215a8866a7d9cd24f78eb24f841731a080ab3648e2101bc00601b815244a8682411880632b8e860f5406f1a0819e84940071a0866a01a9ff244a84f27fa868205c850a0019fe601b9fee3578bfa02a918e13c9fea2ec8c36425907a398a2ad02acbfa44a84f27fa8d5e7fc81462ec8682411943e14f8e628ab90aa42c90da426847e1968c327e0841671788ea5a5406f01a868201b8d82188406f01a9ff20019fe644a84f27fa868205c850a2ec806e02a9e521888206abb81f22d2878215b40ab08b9f821c39c5e10581da02a92e23ba8efa2d540ab081828a1a88f5614e94ad01bc06a0019fe644a84f235a9fe9001d12a13c81721a0850a01a9fea027800635681823589fee02a814605e9fde01b980905ecbd2245a33e14e845e28b9c5e275805679481da05e41831a0806a18840ab30180063568682))) (q (q (ReplayFast.packedGroup 6 0x68cb3a06847e32b89c2e73685fe70e47df27a83311f1cede01147b335191826e4472320a836261d470f2ce89ad14cc03614c45c333785c2710919266c905a1c08061170c5c27d085f27f845c317185c27c0413b04e91561c387220ee977215d97ce871472362c8576871908a86e470f665998a6639976254908638f903e40e8f4a1c8902d04ec13a5e146e34209f95113c44e417465710283f1018caee19584ca01844b312c9d55196ddd212c9e39195dd9278a84b2770463b2c58e29088d4b60d4822117dd5ba5af42d31c0870a1c582d115fc55e0e1834515ec83293c8fd9127d8a206943ab0ea8b0911bc46e7199c821729c5d11bc46e73685f6731446f17085d2742423b08e846d02dc0b60f394b615e82da51b80b61bc94b21b88ff21d882722cd8986026849e1e78959127cad628e94b6378913a2618d8611f8a7a0f9cf7e07340b751b849e521857652c876238f8ae652d8de20f98b42261a9be4fe868a026863a3e8a4de08786564f5826615f94323fd82c237083ba6d1a7f62b3986292080b6823465752d8de20c787c518ecfba3f7863a4f587d21bd463b8d787a26369431127d4b2127898652d877a3938de251b9862a6f919250c94a607293fa9b183ba79e8e6a7a18d727a0449f012898612794b50dfea0e0df457f15f803a51b94860b694b218e830a8fe802e0718afe95c8826618898518ec02e44e899e08f86f25148ff209c457f8aa94b515ed9aa52145732d08bda31390d1038cb222bf9b8606940cb03280e253080d657840e3032989e03886f112ec70e367803512dc0361da87cd0fdc4b681e83f672e44b710483fa721423b08ea0e60fd9d1108ec41208e447310483fa729446f80c9f8e1019c690f9c3e652c44031da877615c88ad0e8cc6a40d438b196838a13384c6762438b287a0110e0ce921ec41739a281710dacad69f183673879b7e38842973a8a6cd088c1064f941d700c87f61b2914d01dc0ee01d89a612f87e67df41672cd8a81052e4a64534147100841671540ef7e7a0561019c7901ddd9675d840605240637ef84be76440571bf879d004cc8a25980560048296534806276d84ba77b406312f84ce84c40130158146322801201884be81a841e0e98b5e8ce99f67a34063769841e0e9863a6914013015814601888762e88c8a0d98bfe0288bb601da62618380ee76d84ba32184fe11b9dee77c8046372801277540ef015814610188ee03b8d6a0e04147322814612f84ce84d86a284c41473229df676d86a212e865501dcf5a3ff8f4e40288ee46c8cc60e04057322a13e780836a12d814687a804653486a20a5a20a23b805621d8baa01da21a5208ea60fb841e7d6a0b602881d63d3816640282220e241d70288bfe0daa6262ef860e11c83a2861801315e857e004407712da1ea1a8a20a2ea804636e87de41a83a66919f5a2418b5e0058076075900618397f298983e282d47df23b83ee107a0b62ff8c3e03bc8ee42590a24028eee46c816a03b47cf1dda93d04bc12e7cd44ab10f84a91efc45e1ef4453114924a38b47731dc8d791e5c79667e876266e47971db8752675478390595551dcd3f65fb97751d0c1da1db94a51bcd27a1bc93b23ad93bd1bcd3a61bc8206203894a1ee8fce96489f11bccf8e1bc93b24e593a24ef874221987924eb87ba1f6846a3aca1620bc8d82a9d47434ef809a1dd93a51bcc83a0f345af8aa83cd108cad61b381b50f9cdba36f8795041ceae39d94b639d872a00d81060f9820616b80990f9ce761ca83e652fa4da1d08dda31a8ade041927a08180461e4855240883861a9944646d8fc63c78f5e443a8a203488aa1088c1eabd8e3a52643e739d872a1548e7604183e639d81061ca8206026803616bc75e1dd949a16b8f61108cea253143e701188ea49e8206408813603883861a983e621b9c610f9c6f2081410739d8ae61ca82c65e08e761ca85521d086d639d872a0a48206408842231a8f220418e22377a2960f9901a8a380364079445108ce7640887421ca86d608187822d6a2965a5842200d83861a287711e0d0221ca86d60a48ae6081a9c63898c5a4068036a7a83861a29b0699c87737e183ba51147433a8947d0b1c6d62b98246728a9128a5a4a20218f220b146bb1e485ad160c5826b046a369084e917bcb1e2c68a4229187421d1881216944c36f89ae21759b9d12ac44638b43ab1dc9fb613084a90b8c20667c83aa32682060b88f2a1e485ee1ae91263408bda1a846bb08183aa3ca85ee1e4887117bc3aa08190ca00e801a3ca82e61e4886a0c1831236d91262cda28e1ae82510b8c3aa32682e208143ab08183aa020879221b85523628d8e4498eaa1e080724d0a97e3258c922b58e2e2ae8dea0f585ed1e0c3aa0208d8a26f43ab08187822f883aa15499f11e0c20626299f11dccb0a12d84a91cdcb8a34044ab2c29dbe12a9d891c3c70e08392fe00d47271dd8f611a8c6a21c3427b09e8ef51c3ca8e00d46bf3d194991a8c0368ae92fd1a6d50e) (ReplayFast.packedGroup 6 0x5c41631e797362b980320b7882250f806d057d7361e98822040914e2ab8de242e813f08e94e5048c79e13a4117a80878e388410304086da714a405018c99a018410300c86da19a824609082360bf83022b9804604f8116534845e04887be71f8e222ab8aba378862a36ea43e91d846260881022cba87a1e4871a01287068498c8a8d78bc216d99fe05f80c6088816a1058981040c246090813e04886da1178e2291d830200c866a2b987be18a84626088b623788116040a8922899be6365808224e413f00c86da19a8ae626e8b5a3b9972a925aa3699284aa10b824209188c229a8b5a04f81020c083ee00c804643d8dd60fc8da66088b7a020815ea2481565ed8a223a281fa018a99a08881e2300406f24e8023a9d802634d99b23e780228d78de22d095562c681b21e780323138e46210a64a2b98e1e50f81ca2c88be62fa83b61e9a4961638b2a1368d82058a7f608d82420ab894608e88ee13e40230098f9e66c81b21e78572008943e66c95562c88afea9d8d82a30879e14f84ea00c8c4e391884234b806e92280e716b86dd01bd5562bf8de23618e4666c80e61ba88ba1cf86de00785aa01b40e72a999b25558e463788bf238580e65cc95d9039c04609d88fa87da29e1e94023555802600c8c4e3918842a9d875a2f98022360a959008c0263e78032313955639188421d68be62b78c4215c99b206c879e50faa7634d8de22ca8b1a2bf8b4202b843214f8d82039850a97589360078ac600842875558afe3788c4e361aa7666c828635f8d821ab8bf217e81ee354801a22e428737895563918b2a2bf99b2a9d83723138842361853e2fa8e1e4538ae60c5a8768b9a68201b41b308180325558e462bfaa7632781b229784f641aa7f506cd9b255580260818b1a2d08afe097aa7615c8d82018402706c802608185725558e46a9d8c9e0a1898e020428755581b2009820615c89a625941b3009820615c898a26f8965009c1b266c80f200982864d386f66729a261cc9736964891214c85768d78dbe86d87d25b2473306c86f603c802666c82864d382f225880990bcc2f268999ca0118ff2a6c834a8aa97a11c3cb321d642ef0d582f1009c0f206c95562ca82ee0098eb630ea35e270402700996ca9808a7d009c0f28d780261c382f10bbd556391934e37582ee1bdcc3a8d7835a5ec42ef06c85322fa8b5ea9d955639180f21bd8b1a37899b22d099ca1cc96ca38c8ae671fa64a1b6a5920bb89111ccda268d782f23fca2aaa6c470f0d589851bdcbce29342ef03a85761f4a672822a1ae0fe9fd906cc1b23e742875558afe3788d862fb86f906cea7666c8de25558b1a3918eb23ae899206c80466738afe3278b429fd9c9e0a196ce6b28892150a7c62b9aa020a9891265e8ace15d87d235289ce86a42875558e46a9d8c9e378a35e1cca2aa0bb41b30a1870e8f099b2087899236e8eba3ac99ce03c95563918e36a9d8fd6272934e3758a5a1df90523f781b22249aca5b385421f686f624441b38d7a9f606c889d272dca2572834a5b389c3009889d1c3e7f6555428766c89923ae8eb267380f215c95563918b22378aa762d0870e2f981ee18089fe3758fd63069a5a29c889a962936267e80260958285264c5725558e46a9d8c9e08189920818572555896626f89a7269820526fc37208195563918b2a2bfaa7632784f641a8315269cb2a2bf8ea60c34993020898a263cb22069a7f63178be6375498b5558e46a9d80320208b222bf886e3888a4e2f489ad25bc7525df45735558b2a2bf857213c8311258d9ca689876214c457366c8572555901202684b65558572404896115cea7669295562ca8b1a2bf803215c89be32882e125acce23134967a9d99b23c285f91d9c7ce644876664e49635559b7667c495b374853123bc8ee743492f01988ef89988ee89a491f081879224b48a736e91f221dc046238835221d8dbe22948e32389ac9246cb3e274490f011870a1ec890d13fdf9a80c84fe7f0490f011871a1c28cae411880a0f548e336fa62221d40770e180751e1c5560f3467f17d83520d694fd074c04613ba99e0d49509000c0022aa80c22cb8156074432b8b9a50e4bd424f09f8b4600c91f2093832a4d8440f2bfa3c9008c67e58985e216a8ace2e08db22398b2e25a8a12008432b2cd827e3fe832a98488e21e1414771d840e05146332638631241e21277f908a88148f32cea3122c982e6a5348d71b6855d221ca5a294821e221a575231c79e13c82da2d18b3a284a8c207b8b161b3980512fc8261578049105dd8e12f9fb9074c1d227692250addc7a8159b2e6cc83ee03b841680182b616348bf11e88c5175c5d622fa1d61739f7922fc5fe1749f45175e0627c185d67fa48a30799c7121dc9ee5b1486b0e18857349a71a5864847162813520ecb422d1a69620a9171083c20e1bfa7ca3a3483750f83cd201c04a1688db236b8d7e3a248030d8882a2a147ff09095391f9cb362e68ada43ea911196c8be19684ae132a175)) (q (ReplayFast.packedGroup 6 0x395802601d8e0601182ae9fd8e8a360811a3ad835e502944251f83ba1b8411b2b98b46001805a38182660b682ae0c28af62b388ca00986ca03f804a1b5a35e209a7f661893da3a2997a9ed84f243da3eaa8f8d829eb818a0408e563568dba011874e0f4813a1b8402701d805a1b5802503fc10201686d61578077055800604080762fa83a6012407703f81562b9803201d8d0e001805a3848e061b286d6040804601282e68c4a6029ca82c2395826a9fd811a3b0856236085c1046d0f6086989220c874a126801a37da476058410b72285ce7c7841270c40ff00c805a05580fe04282f6125807608681021b2a6aa0aa811a00186622b98d0e38186d60128a922e6904e1ada7f60c28af62b3816266c8ec21c089e258e416300c82f601188321d281ae0588386539416320c9af2031a02e7e4851679841572b9803201d8d0e001805a38186ca1b5879e9fda8ee04fd43e24e4077001805a1b286d60408ae600ca8f60ab82de01d882200886d61b287a6208800638481022b980ae395813d02bdbd66c58e9a6a24077001805a0bf80322b982de0ab8102a3d8e121b286d601280ae20c80762c3874a43c9a76539407701686d61b2800620c804a09183020bf82ae040a8f63848ae60118e56055988a1d28da6a5f80765394157a3d80462aaa9ea18e98aa2f994e60e180c66c640af01283020bf80322b982de0a982ae001810238186d62d08e4e3b080631588d8208b405b01680ae0188de2992803201381020128b92158406302b8de299280320018bce2fb805a0138ae60b7806220840af01681022b997fa02b815637a9c7e09ba6a219d415702b804a01687fe00c8ae60018102a1182de013804624e94e615f816201140af016804e24e804e1a4406301680322b982de01383be150405b00181022b981c2016855e012806209083020bf8236091a9ee02b8b468d7a3ea0998a6a1b3887a209815606140af040805a1578006070804a0188246a7b82fe0c0824205a94822b98f7e00c804608883be20b87a620e83de45985122cb81de53986ee48881562f24063040805a157804a05a800652081c22b9804621483be200405b0018102081901a05a8046016a406364a61d016c8668d78206001810205a82c643d8792711901a5bc81c22b98242016806218a84628498c8a4d1a5161848dce5a940632f38e023628f32a7a8d1602b405b08180060b190f61e49c462b98b5a01682ce99282e23b98d9201841c32b9816a922817300c8b9105ac102009814b1598205016c2ce2af805a2d682be00c87922cea9123b5a9ee2578b79009c10215b4007040804600982069d786d6152aa023888aae377905e05a904605284821e483020bf8382001414b00c80261b5aa023888c5a1fd80460818102417816a4118dde2ab854a9d78149001c006322416b00986d6a808dde5ca97368a38fd1052c7920c082fe0e080063af8c89045c3ba244406b2ba806a17f85ce827406b7c985d27c340275cd8102009804a05a906a045806a113814905ac0260b9804a5cd81022b9816a0c0823605c87128a3870a1bf995e0838dde8d78e260a982ae0708d8a19041c324e8d161578d9208b41730708172009804a0408ae601194e60e181d62ae8e1e3649b25075c046009804a0408172539838609d81d62b981c25c9816a09083020b9a7c65cd831638882ae622a87201d431700c8c5a31aaa720ff923632f8cc21c080c6105a04109dc1c205a830200982e601281022b980320118ab22ab8b062c6880a387855e36482ae0b7822f00081f9075cae6070817205a8242009804a9f1810201194e60e1822e0758aae3628fb508bd72600c8aba2c38e1e48d8c6aa9c8c8e0319b1d075c046009804a04081725398386070816a0c082e65cd8ae600c8ebe220855e3628d7636382ae395988a6bc82de07590ce20c8bde67f822e80f84fd084c10653741c324e8173009804a0408ae600c8b96158416b00982e60128ae600c804605c8212343a31205a8b965d881c2175416b2b9817200c802601282123438046411973604094e60e19646593858e6bc816a2ba4213040855d05cc02601281021578ae6040802601286fe66ca35e24ea7c65cd804623c94e60e1817206c801e042995e929809631a912106cc046539838605f90a622e80c680ba0422138cca29587ea6bc4173688804644985a6007a90a42980c680ba0462138dbe05c815f68b87ee5b340275cd81022b9879e0578026168937617882123708b662dd8b82377802e00781d606caa4624e943e3cc41b30408ae62d088062b3a5c231e4027048804605797360408ae600c81b22e580263fa804641180320b7a41506cc046048815e5cd81022b9803206c82de12fa35d06cc36220a8ce9057c1225cd81022b9804620f815e3b495965398722058c69e1a28171057c1225cd81020ab81624538de2565815d058c16220f97360408ae600ca70606c8b9615b41b320f81225cd810201195960d8882a5399af25c8816b0ee9812) (ReplayFast.packedGroup 6 0x1ac79200ac11a388806a00a815f1b18001046c06a012890e046845a000406b0128006040905e38880021b7402b1c687161c2870200c804648d806e00a811a3168c4a152880a411830232f402b1c099b202e804a1c2871a48d800600c804600a9af201a8ef609e8ca61fd81ce38786fa8c3a50e2ce82fa33a85d605f87b6332815d01ac702012870a1c692360018e221b7802a32b8a1666c80ba01181861238c9a109806a2b28aba45e90e6175817e5c681a7332839101ac70266c9af20128cae1c2804638786fa2a68ade45e90e633a806a22d80c6187851a86f41870018e221b780320738426112402b0618b622d7870266c80ba01280061c687161c2804632b9af2126802a05483ea069a50e1be8aba4ca41a733a806a18785161469ea5061cb622d7962e1c0806e01299b23609092355411b1c0810b00199b2a5c893902bc0060d9408b24e808a14f8369022c04a2b5800624e8a3a6bc808a209907602e853e13a94e601686de02b83ba5f040bb6048c0d022c93a0c8804a2cd8ad60018a3a18b8dea5398a3e38b80ae163808a192827e11e823a50f90ed02bd4e60128b362b5800624e8b46982882e6f59b1602b83fa43e9b4e50fa72d022cad637a8e2e2cd832224e862e28f94e613c80326bc804a0018a3a2b39402042808a365943e13690ee61780ba03b851e27a891a072840e29c81a605f811a1419fba25d9d79046dd7625d9f91042c2da747882e61440bb0fd9af20118506143811a08e882e18d80ba0428a72069817e06184721048976726418783c8976841411b6ff841276b40bb09f82da1f7408b3068789003c93a1e7800e0228dea38780463168c6aaa1863602e8af62c5811a22d80c6130411b364a8c102ee39609f82da0cc8dea2d1827e2b38e1e31a8c5a022803200180c29eb91e222d943e13a8cfe04d8095003c79e09fa29e18d8dea387800e24e808f13c83020228dea38780060118c6a02e8a462c5825202389ae0319b9e6c685d26f840bb001808a8b98dea3878c6a09f821e30b8b462b391e22328ffa688817e72d99fd022cdea387827e2d1803228e935a47c811a4d880ba30288fe1e7824e239802a108400f022800d05acf2a0ea41673ae87c9058c7761da9a25055cc6e18a8bea6104143157903210f915204041171e8a4421e94103111994101dc866158804a01d80263888006219804603e8e262b7813a040a70616888fa45180ea0458fd5040c076388886603e8e262b7813a1cb80265ca8006040a2e6a1d892904ecb662dd8c7901dc86600186de000864a37a800624e8b428aa8c3a04680763ac8391046ca3a2b5836a5ef9359018c00601886dd040c046337863617940ff24e806e207800602dc3923ac8e3101dc2f268640631e78003012879215880060008026012879231f865e011886a01287921578346016d14a539400301680460128792001855e31f88560e183921a082e61978dea000871a1c08cae018923a19f8cca6cc9b2e80d83d64ca884e0509f05018c466012879215782e6011874e32d8d8a36390ca18684d200a801a07e8f769918faa3878dba1b984e5000c7921979af20168046012800631f88560e180623628d7636380760009af66cd850e1419b1637e9aed01dc0062b58e1621da051000cdea3ed8cb6011804a0e186821e4855e31f82e61d38e1e1638dba0dda3122ce821e1828fae3d78f7a134800203481ea106851e1409e6d000c1fa617850e08e87061928001018c7921979af2016804601280061578c7e21583860e482e637a803201d8e62332867e8c48b3aa34923a28681ee4d4865a34598a20238b163848e1629d8d96240806101ddfc66cc9b2e01d8e1a35f858e81785067e740776cb9b32001885601d8e161639f9e03b850207a9e6901dc0061be8876818405b1e480060128c7e0e4865e48f906a520816640c94d236681a2229962e450867e33280c689f40271d584e9001c026016aad209b86ca71f8dea00181022b9803216687e6728892602182caa048675016c0060408026a8986fe66c804a1e4855ea898792012a43e007a84609886fe93c8daa0858032092a97e8c481b224e402700180260409481009c0fe012802601d805a1b286d62088022088835e0d382965b4402700980fe13c8076001805a3848e061b286d61a08dba0408ae600c80462d18266395804a4f6a35e8fa82da209818a04682c2087824208d830233f81568f081625458e8223298a6289813a02d835e67099c625f908666f40b702d8eb6526413b087804605a813a02d82723ad82a251f413b011835e04e8576663998aa05888504ec21e011874e181813a3ec97925e29062915416b011874e3c5816a94d41638f0821e1a08dba011874e3a28d829ee85823c5a536058816b15d94720d79985058d48e0d799bd055c3020b6a3ea03f804a0998b4600984f201d80060168e061b58ae6231863a6288ace06989e904edc8a0ad9d7e25d9fdd046c0fe012800601686ca1b5a35e2098ae60408b46)))) (q (q (q (ReplayFast.packedGroup 6 0x31a80d6027c136a66405f007800208180320178c6631b8c5601287c624e860233380be0ae809d02fc00214e80060819c29027c05e000845e31b820614e8986007893a3b48046a93a99a079924d017c01e388402f051802d016dffa82983fa87e402f71d802e5b59c6100bc412456401f0008206001809e50f853e032801e8f0802e0e88f2231a89f6378808900bc0ca007a3c2000809e14f943e00184f2081803204d802e2e4a48a00c809e000820613c800650f853e032801e8f0813600b8b9240a802239d804a12182fe0c0821e3568dba00a80462a58aa62b58a6611f805a8c9882223e832a26d8d3619380be2e7805e0389cee7389c0671881ce72b40e3011877252e819e0a880973ad9769017e85e6178bfa3208d1e43190c261a909a8cb907a30c8396025805e45640977389c062228895016c3e29a081b100bc186043817e01694e60359cee7388976701401f032809e000853e50f804a00182060118096a89a35237a802e0078f22049a3ba9db80e2061810e539853668840e3000800608185ad025c00214f943e356804a001820600c80e23c881360468b9216b800200181360388e2e2b586ea025811a00884f2081802a011882223e81d2164911e03e812a07f973a3ef890503ee396011803233f8a2698740e300082060118dea37880fa02e9af210a8a85032c09e00080ca9eb80e1074c3de9b181b32d79b21046c0020818046061810e01694e60358cba71885ce73040e300080e202740cb03280e3081800620d40cb0bf84f22cea93650f804a001820600c806a1b3a50e0ca8aa62e98e2e3648339027c00213c820600c893a03283020bf809e18e80e215b916a0468c42127411b0aea48101ac04a13c820629c94aa01a40e30c0863a0bf820624e8de22d084f2038a8ce92082ba5ed877e30686163758aa64d8409f0128486081806e24e800613ca3c278c809e14e811a91480b5046c0ea3f58046208891223e8f3a0ee83da769a0aa25da0b5027c30224e8de201b800600c898616b83ce244856e45a809e9208cce2c88c422f38d863b98a3240a89e60ca409f0bf83022d0800600c80463a0878a21ea50e8b989de027a38633d807e45d8546078a3b5032c002081893a378804a001802a00ca7f692080ca15b85ae0f3916aa89a7ae8e990f6352a6120468cf68be8aa638b87be31d9caa025412b00a804616488da140911d046c0464bca61d032c002081893a9fda4823f5806e0128006011853a03a80b6207aa2624488fa9b183ba4474003046879e032802a0118c8a000800604a815a66a878605ec1d23ac8179056c046061868e02e412b032811a001879e00a8c8a0008e0a18b87862a99acd000c006011800223e411b219802203288660568792046802a011812a3f3a35e32295521a286a656787d6562415b00a934504ac7920468866032812a156800600a804699593d23d88386056927a06c9fb611a8ea255b41b30d38699056c0460e1802a1a99fae11a8f3504ac02a011812a001a96a1a98c89046c8661548006153802224c41070d5a969032c0ca06c810624e84620e341071e780ca1558d8a3638d7622081060468a9a2ae8e2d046c10e00181860b980320118376102815a309858a67f80daa669642987410f52d8eb608441072f69b21032c0ca15880ca35d8106404a481041c0ca01194e615f800601640cb219897a0438d8a36382e200c896a3368ce20118792046838676480ca00c800621140cb011838600a80322288106511800616286f252780ca1a9846a72b411b001811a18a8aa68a7a655073c97611d41c300080ad06dc032012905a25c8d8e0b9879200aa97e2b587f608f8a72046a7c25cb815e06da43e16741b31548481056c40a2f6815a19541a700c83cea198d4d05dc0060f3415b046a9ad043c95615740af00186dd01cc00612880ad01ac032108403f3168e12a6b983500ac4da00f802a1e497e100ac03e1ce8c9a1e7871a00a8bda01c93420fc8b3a3628d8e0b48cae4328a9a2ae8ab6268801a0018e2e05786de11599a6628a39e230403f00f806a0439a423a98fca2fa801a05d410f32b810e00f871a1c587025558006056932a43d86c2126a50e00f871a32b87164ca80061c0870a0119af206b81a67daa61a791815e14586de1099f21069daf21c687021c281b26b582d22ce817ea7d81a506cc0460e184ca5399d6674e9d5a14585b67548426757415b001803e1c087161c68cae043955605690f6126a50e06b9a9a6b984ca6b6415b5558b4600180466e0893a06c815a6cc41b30018b462bca39e29c839221389ae33285f5056c3861e194e5043c79200fc0463a4879e21b886604381c200f9c46124900206c8b622e0815a073855242399da4a29171073c86e0208b3a60889aa50781ce6288309073cb62226891618a41c31e788661ee403f00f81b371184922e0803a533403f21b810e1f1804641187b2247800600f900d06bc0460019a2208981875958eae603411b00c8a7a2b583e5) (ReplayFast.packedGroup 6 0x83a9057c0025b6415b000a595051c0024bf4143000904904fc0022a3412f000812d04ac002a2041270009a95048c002979411b0008d21043c0020f0410b000a221040c00283040ff00085f903ec00285e40e70008311038c00273c40db0008745035c00221c40d300d996d02cc0b208180821dd8eb214c40b302c80d256b804e1af800202c80d256b991e0818fce4c2a3ea099997e41c80d65dea6ba0ee868a1b5aa29035c0d202c95ae0b6910615485b9034c0b203480d616f80023968205035c2060369581034c00202c8206034804e3969581034c34e00080e208140b30d280020a2820603580b20399a3239e9a462f586d235b8872154880e03440e7081968e5ac80db1d7808102cc002035820603680b2396968d02cc00203583560368cd6000820602c80e3396946102ccfce0818f3a156854e0f680821d7895a64383c602c8eca11a83ba81f834265b40db081991e5ac8fce65f80760d5949a3ce98ba156854e19c977a0f683860ee9f9d035c0020b880d633596b1035c0020b882063968002335968d034c002a5a906e3888ea62f140cb00094f63c4838902fc5b217681be7ea40b7000a4e502bc0020df40ab1018621029ce4637b409b00083060c48af60cf408f000aaa1022d0ae1354083000809901dc002335407335d8e8901ac002a3140631dd876a22b99fa0e1a04a80f9c7100ec00202687c2015401b018893a01b80f20008de22d085624458ef60098cae2378e82329801a00e932a1c7923629287fa440406300085fa0408561017e9065ae40571dd9ac9012c00213884c61339a9d011c0020c3402b1b588d5009cb022c782e609740170058e21007c0021f040170058002364828d005cc5a31b83a5004c00268c400f0008305001d94e0d286aa9884003001886e00084ea40c86a20098e221548ea602084820684007000800e001801224e85560188025004c122000400700084ea1e7865e00799aa0058006004401f000843e02b401300084ea40c839e003800213a903200a80460e9855605e8011005c00e00084ea2f88eaa155838d003c00213a800e00180a9003c00213a855e10f841e15a86a2534800e3cf8d8e0808006040a76e217810e050818667f81ae8c980da0569c3d003c00213a855e040802a00084ea40c855e10f801210786a23a98bea2eb8442001a76e0ba815a8c98141000c00221b800e007893a50f80621e7400f000886e007804a24e8d5a0438006061800e00580021a080461d3853e02b94e603583ceaa1a3a637e863668887e20898dba384a5d26fd9c322fd9c49012c79e007893a0b9804a015800200a8032157845a1098d7605da29e2a98ac62b2981e18f8c2a0828e6d012c0060f3801e003802a8e98049015c056000855e00786c606e800e00aa39e012c1ae0124057000855e015801e1b181ba003804624e8d8e20c8b468c48376337404b21f805e13284b1003c0b6007800624e804a000807600384f21e7815e000404b0038cb6087801e0008b460bf83020128862001806a204870624e80ae31b808e2cb80722a98ad62b79a2267f808a19b80a60ca408b253a3d605f4073000886220480ae007893a31b808e1c18072022408f2ab8fb5022c00202b801e24e8c6e00181862d184f2005803218c8d8e155893e1f7810e67f8ace0368de63818dde4d68c8e0319d1901cc002218881202b801e24e8c6e00181861c18b4613c80162ac8ac60cb981e18c8376250855626599fe04380da748879a7b4406b000804a2188666003404b000886e00384f21e7a29e2a98aca00380020828b460bf83022ac8ebeaa184f2007802a042893a340981e0cd874a39481b5003c006000886e007893a00a800e01c800221b801e01283ce22f806315581c1012c00221b801e0298061003c072000886e0c0801e012893a50f853ea4d80ae0f3827e0ca8ad601a800d01cc00221b801e01c893a50f83ce000886e01c801e24e853e02b804aaa186360228e12386808d022c00221b8072007893a14f80aeaa1864609f943e043818653980d6005808a0ca85ea007800221b817e005ab3a0319c1271b83fa7264073000886e007807224e4063018818501cc00221b801e061879e05780ae15580630d5810d005c0720008e1236e84560188002115886e00180d20078682011808a061893a688996250f8226419a5d604d8ee20a783ce06982560b68016021833260581c5018c00221b806101cc07202dc86e000407302d801e0018002115813601c8c6a24e40b7007813e000845601840ab0f399aa1e7401f0008022218800600780aa14f943e03940ab00780020088862001879e05799aa01dc78602b401f000801e0088862404856a92080061e7832602d405f7cb84ae75b401f0008022218800600780fe1b7401f14e8002008886200189860bb8eb222740030008206007805e02a80065ca943e01b807607ca2fa02d40ab0178002081856e000801e01780aa00c8d1102ac206011893a539810e0018e2202a8186)) (q (ReplayFast.packedGroup 6 0x2bf899e02b80fe0138e0201a8f22001404f00580fe011804e01b848a41f87a6208805a165869e242406f00581c21008081013c01650fa48a013406b00590f600c8bce375813a50f8b92013c1d2711404b05193728a3404700580965d9401b2b982dd004cb6e1cd400b02880a9001c0160018082013876a00287cd001c01624e8006004a4822ca80b5004c01600480063ac8eba00680765b3401b004800617780163ae8eb20c7893a01b8e820d3898603480160018b3a24e80f22b981ba026817a2de401300580120079a25004c0163ad808200185de258400b01a8007007801603380da6b2801600480821d9804e03699ce033893a0018de201b881e24484ee3f58576006800a1858fc26e3917ea85889e14e80e9002c0160028939006c01601380da00499ce24e806e207891215d80ce13b80d600197629208e46168800a8618d62862401300580da033893a01b881a6b24007005806e24e9e32006881a004804e2b58ade2b980822169aca238800604a8e6a89e8cee89d401b005804e2b58ade2b98aa6020896e2588eb2012934d004c0160138ade2b98aa6020aa4e288801225b89623aca81a6b24013005893a2b78a223788ec234e8046005893a2b78a223788ec234faa4e0478126004801a388853a31e4013005aa4e24e8ade2888de23b08d3e04781260b98d3a2b58ae603c8e0ea6b810e04b808a14e80123f2412f005804e24e8de23b0813e04ba50e06b8539049c016013893a3788ec201b881a1978ade2b981263838bea04f803a14e413f005893a3788ec219780ea9b181f600b41272d98e2231995f6051a28e04f411f005893a1978ae61b78e160068539011c01624e8cf22f6804611841072bf8b2a03940cf0358eb200580ce24e8ae637881065b3a3ea099809a0b381829924107005806e0c788921508821033c016033898624e806e206a6ce036ceb203540cf005893a3788ec21978e4e2b9976278c80f2020808e0b9997a01380ce3b4a64a1ff97fa45890f62f3971e8d189c60368d4a308848a44c877607098ee4c685da81040d7005893a37880d6041811e5ed877e0238dd6033aa01047c0160208962005893a01b881a38c4107005808224e8de204140d7005893a378808203581073b08961035c01624e806e3a080d6005896202040d7005806e2068e32005a482197806e20696ca0d389860208ae65d880d6013816214e40d70058ae634f80826898e6a378a6c6632a0fe28280ce5fd40d30059ac9002c0d2005806e02080d60d2835621689860418eb25b3881a207876600241070058105035c2d63ac80165ec95c9034c01624e80cf00586ca24486da03a809a3f583ba3788ec2342804601b8e4e0138dba1e886820b9a6024d380b203380da509885e03f40cf00586ca24486da03a8fd60ee806e1e8846614a40b30208f823e18c463c786261718a59026c0161b686ca0118e1601b80f220882de15b404700580b2020806e216804631d809a03386de2058eb225840cf005809a02c804631d808221680d201b409b00580b2386804631d80f21c3809a00586ca01b80f220882de1e0409b00580b2386804631d80f23188c523338de22d082e602d9762006804202689b22349abe03f4047005808221680d604786ca244804e02c8046673857600586da04e86ca16880ea2448e1a01b80f23f5882210d83ba0b7807628ca08d011c01602c80d61b68046020885a378806e03c8e4e66a8ec210d884a2248f2e57d8d4a033801a01080fe122899d047c01601386da1b280b2020806e3ac8e661dd89620b985de9808436632812a08aa0f5035c016020885a01b80d6041ce322068961035c0b21168016020885a01b8eb2034daca20786dd02cc0160138de23878ae61be981e1d68082216934e02c89623ac804b5729aca08982da01240b3005804e66a865e0f3803a002404f005816614c404b005808221689624d380b60599e321e58eb2233889e6b2a81a684401702c894a02c86ba005804a01383b1012c55a005c01602080b208186d625286ba1c980d1011cb62a9a401700580b201a82e1005c016081811e32b837a035808215480b225281aa4b082e62ce8126012804626b8a8a4398f6e063848e394810613da2c2628411f06a80fd041c1921ca40d7005855202c894a06a82061ca80d64448c76388922a04140d728c81a5005c14a02c81aa081801603582e21188cda362803200d87f69928e2e2b5a9ae04ba50e1268159035c20600581aa00d81da0a480d60479162070808217685b275f84ce7fa40bf32280be02041db020803602c92c21c98205064c1da3a88191005ce22362801506ac20606a800d056c1b60564003000828504cc00204c416b000816907bc00243a41e700084b9078c0021ac41df000846d075c00217b41d30008579073c0027d2418f000818d071c0020e241c300082b106fc0023e641bb000839906dc0020a0416f000816d06cc002a0041af00084a5069c0020a341a3000831905ec0022be4177) (ReplayFast.packedGroup 6 0x2cf8a0622a910a00480160d5807227e801a194923e1a283ba7e5a0ae17c82ae7c640130218ade37a8f8a71f8e1e01e8509002c042001800e0088c6a029800a0059c7e00a400b002808a009801201c40270038022009a7d5002c04200b835601c808e0d3800a2d1860e065800600d800e0088ade0098082099a35e27e8a621e8805600680761a283ba00c895200e805e39a8e6602c852611981d600f90862328ace32aa112381a0b500fd04225f8f1e171862500ec0523e4825900bc00600d800e00880821dd803a27e806d00ac35601c400f001800200a802e00282da020885a0098006010835601c93da8fa8112022818a00fa49200680de003824208d8cfe02991fe02d803100fe35e015a3ea2b98016001803e925a4a21b68da219aa28e055a97e14f815202f403f36ea35e1e8a3ea062808a09980422d188ea023801a03783ba1a280b21498466075803e381a2962d38b5900fc08a2b988ea3d98ace02b88ca00c809223d8f0e4fa402b00b800a2d1800637a827e019802a010835601c8ae65cd9c7e925803d00bc34e010802b0008005002d87200240270258eae3ad938d004c356010400b0288049000c01250f8556000800a01680460328d763628d8e05a829a00a400b50f8556009800a07b80fd002c02650f8002004855600d8232020801e0238776012805e1fc81c600b871e0029c7e1a5843a1664027004943e1558d8a363804e97e90ca32680263408bde00d808203090ce11881ce01840272ce80268fb404f1558d9a0008012013802e19e80c1013d43e020800200480361da8776013804a01787f205d402b3a590fe24b8029011c0aa0278099004d43e155800e41a801201181be2cd800e50f855603f837a3f886c228a8c7e2e090f601a81e5004c00e01d943e15580123aa8a2a01f40470318f3a155a2fa09f83da2b2a3ea041800e50f80ce3648ec63608e8a41a804600640cf8faa3fa00382da59b8119031cd8e07e8d8e362855607a81be3ce8076003a2fa8fa8b3697c8aa62b1836d01fcd8e50f80c607aa3fa0b6800e01f8119031c1fa98d8121030d43e0028035004cb6e2e2801250f8cf102ac5861ea8099010c04202a80bb0008005010ceb601040670b68b36039404308480c21bc80ba51f80669f7877a099949a0319462010868615d80fa3b38fd1031c0c603081ce1bc40c703086f201980022b9a7de137806629aa7dd030c35a01940bb8aaa7de019404301087521db9499005c01602e4063005806102ac01652d40a70059a15028c016405409f00588b1026c0161eb409700583c9024c016031408f0059af1022c0166884073005818501bc016157406b00586dd019c01652c405f0059a2d016c01620b40570058825013c016633404b00596cd00bc01620c402702d8b12690802600b404705781e201184c611c4047078815e03b84ce3509bf9010e8b6518403b005889d00cc01605f402f04c812100ac93e008c016001800267f401b00594e5002c01600e4003005800a197800212d8081000c016002800237880322e48e2e1b2943e16b400b0008de200c8b92387802e002804602390f650f80820108036008801a099a3ea66aaa3e00aa4822bf95168f281b2030899d00acd7603f401b005801e2248742072882239a8e4e3b080723609edd002c0160208032000802e0108de22e48e2e1b686823878dba00d802a1da87661dd88ae00681a200298ce3b09a1268796ce04583ba342819a02c852d011c0160008de200c8b9238b802e1b68e1e024a8f62fa84d6114a76e03da9ae4d58b7602982e604340430058de2618814e34d8b1a393aa76208aaba246a3e900bc0160008de200c8b9238b80361b7853e1558016227877602040030078ade2b98ad6378800266a8e4e3b09862342802e00583ce05b804217d821e011804a00595be39095c1012c0160d296c240996c5011c016017402f005800266a8ae600d8056020400300580021d98081000d43e00080322e38ade2b98a9e0118d8214faa769208136391814200b8d19011c01600c8b8e2b98de214f85ae453402f0058ae62b580363858dd6a648b5e14f80828ce802e22787625dc40030008ce60118e163838d766c8404700c80023398c4e50f8049000c01650f803600c8046000804b0058ade2b98de200d80322e4853e388914e067813618d806607740470058ade2b98e1614f819e027400b002801b00c8019002c01600299020d49679002c00e090828a011804a0ab804e41a83ae48fa38ea1fa8462d78b668a383de0028f1a13581b5002c0161e98822248800a17280e20408406042400b732a1a686b9dde822a1b225d8009013c04e001801605c80b9013c04e005914e37880b9013c00e01282ae2b98046384a4f2013805a0058ff602e405b00581e29e280ee39a8006665876a50f404f00382460128e06a5f8da6001801601c80b9012cae6003803209197fa02b888e012804ea5fa852449943d013c00e091824200c888e01290f62b997fa14880e6))) (ReplayFast.packedGroup 1 0x2e8006000801e0108006003802231a8ade023808200d800a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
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
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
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
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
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
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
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
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3462:=zb 14 1 (by decide)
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
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3530:=zb 21 2 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3538:=zb 22 1 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3568:=zb 25 3 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3577:=zb 26 3 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  intro h16 h48 h64 h70 h78 h87 h88 h90 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 (zu 47 0 [45,63,15] (by decide)) 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 (zu 47 0 [43,63,15] (by decide)) 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 (zu 47 0 [39,63,15] (by decide)) 16) 48) 64)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35080 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 11 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z998,(zp true [7,19,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1602,(zp true [21,26,31] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z175,(zb 61 4 (by decide)),(R (zp false [18,39,54] [] 0 0 (by decide)) u40 40),Z175⟩,⟨Z1160,(zp true [11,14,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1867,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1867,Z1867⟩,⟨(R Z2785 u126 126),(zp false [3,29,53] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(zp false [27,30,57] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1328,(zp true [11,55,62] [] 0 0 (by decide)),Z1328,Z1328⟩,⟨Z2079,(zp true [31,37,41] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u124 Z3080 124),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1494,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1494,Z1494⟩,⟨bk109.1.2.2.1.2,(zp false [17,27] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3378,(R (zp false [9,17,39] [] 0 0 (by decide)) u40 40),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 2 (by decide)),(zp false [17,33,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u88 Z1027 88),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u64 Z1629 64),(zp true [21,31,55] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2653 u60 60),(zp false [3,9,29] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,38] [32] 0 1 (by decide)),(zp false [20,27,54] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R u88 Z1241 88),(zp true [11,21,26] [] 0 0 (by decide)),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1887,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1887,Z1887⟩,⟨Z2834,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z496 78),(zp true [21,37] [16] 1 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u40 40),(R u78 Z496 78)⟩,⟨Z1390,(zp true [14,21,31] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [37,41,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,9,27] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z776,(zp true [31,62] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1516,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),Z1516,Z1516⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [18,20] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3495,(R (zp false [9,24,39] [] 0 0 (by decide)) u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 10 (by decide)),(zp false [18,24,27] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1067,(zp true [7,26,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,55,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,17,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u40 40),(R Z272 u14 14)⟩,⟨Z1275,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1275,Z1275⟩,⟨(R (R Z1969 u40 40) u46 46),(zp true [26,28,62] [] 0 0 (by decide)),(R (R Z1969 u40 40) u46 46),(R (R Z1969 u40 40) u46 46)⟩,⟨(R u88 Z2876 88),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(R (zp false [39,53,54] [] 0 0 (by decide)) u40 40),bk107.1.1.1.2.2.2⟩,⟨Z1413,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1413,Z1413⟩,⟨Z2206,(zp false [3,29] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3252,(R (zp false [6,18,39] [] 0 0 (by decide)) u40 40),Z3252,Z3252⟩⟩,⟨⟨Z883,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z883,Z883⟩,⟨(R Z1543 u14 14),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨bk113.1.2.1.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3538,(zp false [17,18,24] [] 0 0 (by decide)),Z3538,Z3538⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 54 1 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1112,(zp true [7,35,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1781,(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),Z1781,Z1781⟩,⟨Z2749,(zp false [3,24,27] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z348,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(zp false [24,33,57] [] 0 0 (by decide)),Z348⟩,⟨Z1312,(zp true [11,31,41] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R (R Z2020 u40 40) u47 47),(zp true [28,31,38] [] 0 0 (by decide)),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R Z2968 u60 60),(R (R (zp false [5,20,39] [] 0 0 (by decide)) u40 40) u70 70),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,(zp true [14,31,38] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,39] [40] 1 0 (by decide)) u40 40) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3319,(R (zp false [6,29,39] [] 0 0 (by decide)) u40 40),Z3319,Z3319⟩⟩,⟨⟨Z958,(zp true [7,11,62] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1580,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1580,Z1580⟩,⟨bk49.1.2.2.2.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3575,(zp false [17,20,51] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 3 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1005,(zp true [7,21,26] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1610,(zp true [21,26,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z182,(zb 62 3 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),Z182⟩,⟨Z1164,(zp true [11,19,21] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1874,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1874,Z1874⟩,⟨Z2796,(zp false [3,30,51] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [19,55] [32] 0 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1361,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1361,Z1361⟩,⟨Z2087,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z2087,Z2087⟩,⟨(R u124 Z3093 124),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u40 40) u70 70),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [31,35] [32] 0 1 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1499,(zp true [19,21,28] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk109.2.1.1.1.2,(zp false [17,30] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3413,(zp false [9,18,27] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,(zb 41 0 (by decide)),(R (zp false [17,39,57] [] 0 0 (by decide)) u40 40),Z35⟩,⟨Z1031,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),Z1031,Z1031⟩,⟨(R u16 Z1637 16),(zp true [21,35,55] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u124 Z2662 124),(zp false [3,9,57] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),(R (zp false [20,29,39] [] 0 0 (by decide)) u40 40),bk65.2.2.1.2.2.2⟩,⟨(R u88 Z1245 88),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨bk45.1.1.2.2.1,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2838 u87 87),(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [21,55] [32] 0 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R Z509 u90 90)⟩,⟨Z1395,(zp true [14,21,55] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R (R Z2176 u44 44) u46 46),(zp true [37,55,62] [] 0 0 (by decide)),(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(zp true [37,41] [32] 0 1 (by decide)),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1520,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1520,Z1520⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [18,39] [40] 1 0 (by decide)) u40 40),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3501,(zp false [9,27,30] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 51 0 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R Z1089 u87 87),(zp true [7,28,41] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),Z1755,Z1755⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z309,(zp true [11,38] [32] 0 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z309⟩,⟨Z1293,(zp true [11,26,37] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z1981,(zp true [26,31,55] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u88 Z2885 88),(R (R (zp false [5,17,39] [] 0 0 (by decide)) u40 40) u70 70),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1418,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1418,Z1418⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(R (zp false [3,39] [46] 0 1 (by decide)) u40 40),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R Z3261 u128 128),(zp false [6,20,29] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z906,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z906,Z906⟩,⟨(R u78 Z1548 78),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk113.1.2.1.1.2.1,(zp false [24,27] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3543,(zp false [17,18,33] [] 0 0 (by decide)),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,(zb 57 0 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),Z141⟩,⟨(R Z1117 u24 24),(zp true [7,41,62] [] 0 0 (by decide)),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2757,(zp false [3,24,51] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R Z352 u87 87),(zp true [14,31] [16] 1 0 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1316,(zp true [11,35,37] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2029,(zp true [28,31,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u124 Z2986 124),(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [26,38] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1457 124),(zp true [14,31,62] [] 0 0 (by decide)),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,39] [46] 0 1 (by decide)) u40 40),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3325,(R (zp false [6,33,39] [] 0 0 (by decide)) u40 40),Z3325,Z3325⟩⟩,⟨⟨Z971,(zp true [7,14,28] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1584,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1584,Z1584⟩,⟨bk113.1.2.1.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3582,(zp false [17,24,27] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 35 1 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1018,(zp true [7,21,55] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R Z1619 u87 87),(zp true [21,28,31] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z187,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R (zp false [20,24,39] [] 0 0 (by decide)) u40 40),Z187⟩,⟨Z1168,(zp true [11,19,28] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1878,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z1878,Z1878⟩,⟨Z2809,(R (zp false [3,39,51] [] 0 0 (by decide)) u40 40),Z2809,Z2809⟩⟩,⟨⟨Z469,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),(zp false [29,30,51] [] 0 0 (by decide)),Z469⟩,⟨Z1375,(zp true [14,19,38] [] 0 0 (by decide)),Z1375,Z1375⟩,⟨(R Z2096 u112 112),(zp true [31,41,62] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,38] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1504,(zp true [19,21,55] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,39] [40] 1 0 (by decide)) u40 40),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3439,(zp false [9,18,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 4 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1039,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1039,Z1039⟩,⟨Z1652,(zp true [21,37,41] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨(R u124 Z2668 124),(zp false [3,17,27] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z244 u70 70),(zp true [11,19] [32] 0 1 (by decide)),(R (zp false [20,30,39] [] 0 0 (by decide)) u40 40),(R Z244 u70 70)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u64 Z2842 64),(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [21,62] [32] 0 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1401,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1401,Z1401⟩,⟨Z2196,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2196,Z2196⟩,⟨(R u64 Z3169 64),(zp false [6,17,33] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [37,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1526,(zp true [19,26,28] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3517,(R (zp false [9,29,39] [] 0 0 (by decide)) u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 4 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R Z1094 u87 87),(zp true [7,31,35] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1770,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1770,Z1770⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z328,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(zp false [24,29,57] [] 0 0 (by decide)),Z328⟩,⟨(R Z1302 u90 90),(zp true [11,28,35] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z1991 u70 70),(zp true [26,37,41] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z593,(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),Z593,Z593⟩,⟨Z1425,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1425,Z1425⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 (R u48 Z3267 48) 64),(R (zp false [6,24,39] [] 0 0 (by decide)) u40 40),(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1572,(zp true [19,37,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.1.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3563,(zp false [17,18,54] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z161,(m.conC 2 (by decide)),(R (zp false [18,30,39] [] 0 0 (by decide)) u40 40),Z161⟩,⟨Z1128,(zp true [11,14,19] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2772,(zp false [3,27,33] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z358 16),(zp true [14,55] [32] 0 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u40 40),(R u16 Z358 16)⟩,⟨Z1320,(zp true [11,35,62] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2041,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z2041,Z2041⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (R (zp false [5,24,39] [] 0 0 (by decide)) u40 40) u70 70),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1466,(zp true [14,37,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,33] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3339,(R (zp false [6,39,54] [] 0 0 (by decide)) u40 40),Z3339,Z3339⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1588,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(zp false [33,57] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3591,(R (zp false [17,24,39] [] 0 0 (by decide)) u40 40),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 37 1 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1023,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z1023,Z1023⟩,⟨(R Z1623 u87 87),(zp true [21,31,35] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2649 u60 60),(zp false [3,9,18] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z191,(zp true [7,26] [32] 0 1 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),Z191⟩,⟨Z1174,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1174,Z1174⟩,⟨Z1882,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1882,Z1882⟩,⟨Z2819,(zp false [3,51,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z484 u14 14),(zp true [21,28] [16] 1 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1385,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1385,Z1385⟩,⟨(R Z2101 u112 112),(zp true [35,37,55] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [31,55] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1510,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1510,Z1510⟩,⟨bk109.2.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3488,(zp false [9,20,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 0 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1046,(zp true [7,26,37] [] 0 0 (by decide)),Z1046,Z1046⟩,⟨(R (R Z1674 u80 80) u128 128),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨Z2673,(R (zp false [3,17,39] [] 0 0 (by decide)) u40 40),Z2673,Z2673⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(zp false [20,53,54] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨(R u88 Z1253 88),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z1949,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1949,Z1949⟩,⟨Z2869,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z2869,Z2869⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(zp false [30,51,57] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1409,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1409,Z1409⟩,⟨Z2201,(zp false [3,17] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R Z3183 u46 46),(zp false [6,18,20] [] 0 0 (by decide)),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [41,55] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1534,(zp true [19,28,31] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,39] [40] 1 0 (by decide)) u40 40),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3525,(R (zp false [9,39,53] [] 0 0 (by decide)) u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 2 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1102,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z1102,Z1102⟩,⟨Z1775,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1775,Z1775⟩,⟨Z2731,(zp false [3,20,29] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z335,(zp true [14,21] [16] 1 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z335⟩,⟨Z1308,(zp true [11,28,62] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R Z1995 u70 70),(zp true [26,55,62] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z606,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),Z606,Z606⟩,⟨(R Z1437 u60 60),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 (R u48 Z3278 48) 64),(zp false [6,27,30] [] 0 0 (by decide)),(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨(R Z934 u90 90),(zp true [7,11,31] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1576,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1576,Z1576⟩,⟨bk49.1.2.2.2.1,(R (zp false [27,39] [40] 0 0 (by decide)) u40 40),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3569,(zp false [17,20,29] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z165,(zb 61 0 (by decide)),(zp false [18,33,51] [] 0 0 (by decide)),Z165⟩,⟨(R u88 Z1136 88),(zp true [11,14,26] [] 0 0 (by decide)),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z1858 u40 40) u44 44),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨(R Z2781 u126 126),(zp false [3,29,30] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u88 Z389 88),(zp true [19,21] [16] 1 0 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),(R u88 Z389 88)⟩,⟨Z1324,(zp true [11,38,55] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2047,(zp true [31,35,37] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1477,(zp true [14,41,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3359,(zp false [9,17,24] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z991,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z991,Z991⟩,⟨Z1592,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1592,Z1592⟩,⟨Z2574,(R (zp false [39,54] [46] 0 1 (by decide)) u40 40),Z2574,Z2574⟩,⟨Z3601,(zp false [17,24,57] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 0 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z999,(zp true [7,19,55] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1604,(zp true [21,26,35] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z176,(zb 61 5 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),Z176⟩,⟨Z1161,(zp true [11,14,55] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1869,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1869,Z1869⟩,⟨(R Z2786 u126 126),(zp false [3,29,54] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [19,31] [16] 1 0 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1330,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1330,Z1330⟩,⟨Z2081,(zp true [31,37,55] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨(R u124 Z3082 124),(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [28,62] [16] 1 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1496,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1496,Z1496⟩,⟨bk109.2.1.1.2.2.1,(zp false [17,27] [46] 0 1 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3380,(zp false [9,17,53] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 38 3 (by decide)),(zp false [17,33,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u88 Z1028 88),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u16 Z1631 16),(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2654 u60 60),(R (zp false [3,9,39] [] 0 0 (by decide)) u40 40),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,41] [16] 1 0 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R u88 Z1242 88),(zp true [11,21,28] [] 0 0 (by decide)),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1888,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1888,Z1888⟩,⟨(R Z2835 u87 87),(R (R (zp false [5,6,39] [] 0 0 (by decide)) u40 40) u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [21,37] [32] 0 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u40 40),(R u78 Z498 78)⟩,⟨Z1391,(zp true [14,21,35] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,9,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z782 16),(zp true [35,37] [16] 1 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1517,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1517,Z1517⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,24] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3496,(zp false [9,24,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 48 0 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1068,(zp true [7,28,31] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1731,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1731,Z1731⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zp true [11,31] [16] 1 0 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1276,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨Z1970,(zp true [26,31,37] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2878,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z559,(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),(R (zp false [39,53,57] [] 0 0 (by decide)) u40 40),Z559⟩,⟨Z1414,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1414,Z1414⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,29] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3255,(zp false [6,18,53] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨Z894,(zp true [55,62] [16] 1 0 (by decide)),Z894,Z894⟩,⟨(R Z1544 u14 14),(zp true [19,31,37] [] 0 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3539,(zp false [17,18,27] [] 0 0 (by decide)),Z3539,Z3539⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 2 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1113,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z1113,Z1113⟩,⟨Z1782,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1782,Z1782⟩,⟨Z2750,(zp false [3,24,29] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R Z349 u87 87),(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [24,39,53] [] 0 0 (by decide)) u40 40),(R Z349 u87 87)⟩,⟨Z1313,(zp true [11,31,55] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R (R Z2021 u40 40) u47 47),(zp true [28,31,41] [] 0 0 (by decide)),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R Z2970 u60 60),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [26,28] [16] 1 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1448 124),(zp true [14,31,41] [] 0 0 (by decide)),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3320,(zp false [6,29,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z959,(zp true [7,14,19] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1581,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1581,Z1581⟩,⟨bk49.1.2.1.1.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3577,(zp false [17,20,53] [] 0 0 (by decide)),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 4 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1009,(zp true [7,21,28] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1611,(zp true [21,26,55] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z184,(zp true [7,11] [32] 0 1 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),Z184⟩,⟨Z1165,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z1165,Z1165⟩,⟨Z1875,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1875,Z1875⟩,⟨Z2797,(zp false [3,30,57] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(zp false [27,51,54] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1362,(zp true [14,19,28] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2088,(zp true [31,38,62] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R u124 Z3094 124),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(zp true [31,37] [16] 1 0 (by decide)),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1500,(zp true [19,21,31] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3417,(zp false [9,18,29] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u88 Z1032 88),(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u64 Z1638 64),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u124 Z2663 124),(zp false [3,17,18] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(zp false [20,29,51] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R u88 Z1246 88),(zp true [11,21,62] [] 0 0 (by decide)),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨bk109.1.1.2.1.1,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2839 u87 87),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z512,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(zp false [29,51,54] [] 0 0 (by decide)),Z512⟩,⟨Z1397,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨(R (R Z2177 u44 44) u46 46),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨bk109.2.2.1.2.1,(zp false [6,17,27] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(zp true [37,55] [16] 1 0 (by decide)),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1521,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1521,Z1521⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [18,39] [46] 0 1 (by decide)) u40 40),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3505,(R (zp false [9,27,39] [] 0 0 (by decide)) u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 51 1 (by decide)),(zp false [18,24,53] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨(R Z1090 u87 87),(zp true [7,28,55] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1756,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1756,Z1756⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z310,(zp true [11,55] [16] 1 0 (by decide)),(R (zp false [24,29,39] [] 0 0 (by decide)) u40 40),Z310⟩,⟨Z1296,(zp true [11,26,55] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z1983,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1983,Z1983⟩,⟨(R Z2887 u128 128),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),Z579,Z579⟩,⟨Z1419,(zp true [14,26,28] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [6,20,39] [] 0 0 (by decide)) u40 40),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z907,(zp true [7,11,14] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u78 Z1553 78),(zp true [19,31,62] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk113.1.1.1.1.1,(zp false [24,30] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3553,(R (zp false [17,18,39] [] 0 0 (by decide)) u40 40),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,(zb 57 1 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z158⟩,⟨(R u88 Z1122 88),(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2759,(zp false [3,24,53] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z353,(zp true [14,31] [32] 0 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),Z353⟩,⟨Z1317,(zp true [11,35,41] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2032,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [26,55] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u124 Z1458 124),(zp true [14,35,37] [] 0 0 (by decide)),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [9,17] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3326,(zp false [6,33,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z982,(zp true [7,14,31] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1585,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1585,Z1585⟩,⟨bk113.1.2.1.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3585,(zp false [17,24,29] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 2 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u88 Z1020 88),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1620 u87 87),(zp true [21,28,55] [] 0 0 (by decide)),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,6,39] [] 0 0 (by decide)) u40 40),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z188,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(zp false [20,24,53] [] 0 0 (by decide)),Z188⟩,⟨(R Z1169 u24 24),(zp true [11,19,31] [] 0 0 (by decide)),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1879,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1879,Z1879⟩,⟨Z2815,(R (zp false [3,39,53] [] 0 0 (by decide)) u40 40),Z2815,Z2815⟩⟩,⟨⟨Z475,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),(zp false [29,30,53] [] 0 0 (by decide)),Z475⟩,⟨Z1381,(zp true [14,19,55] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R Z2097 u112 112),(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z750 u47 47),(zp true [31,41] [16] 1 0 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1506,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1506,Z1506⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,39] [46] 0 1 (by decide)) u40 40),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3462,(zp false [9,18,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 41 5 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1042,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1042,Z1042⟩,⟨(R u88 Z1653 88),(zp true [21,37,55] [] 0 0 (by decide)),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u124 Z2669 124),(zp false [3,17,29] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z251,(zp true [11,21] [16] 1 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z251⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u64 Z2845 64),(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90),(R (zp false [30,33,39] [] 0 0 (by decide)) u40 40),bk107.1.1.1.1.1⟩,⟨Z1403,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1403,Z1403⟩,⟨Z2197,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2197,Z2197⟩,⟨(R u64 Z3171 64),(R (zp false [6,17,39] [] 0 0 (by decide)) u40 40),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [38,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1528,(zp true [19,26,31] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3519,(zp false [9,29,57] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 5 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1095,(zp true [7,31,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1771,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1771,Z1771⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z330,(zp true [11,62] [16] 1 0 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),Z330⟩,⟨(R Z1304 u90 90),(zp true [11,28,37] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1992 u70 70),(zp true [26,37,55] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z594,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),Z594,Z594⟩,⟨Z1427,(zp true [14,26,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3268 64),(zp false [6,24,54] [] 0 0 (by decide)),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1573,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1573,Z1573⟩,⟨bk49.1.2.2.1.1,(zp false [24,57] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3564,(zp false [17,18,57] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z162,(m.conC 8 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),Z162⟩,⟨Z1130,(zp true [11,14,21] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1833,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z1833,Z1833⟩,⟨Z2773,(R (zp false [3,27,39] [] 0 0 (by decide)) u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(zp false [27,29,51] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1321,(zp true [11,37,41] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2043,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [26,62] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1467,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1467,Z1467⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [9,53] [46] 0 1 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3351,(zp false [6,51,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z986,(zp true [7,14,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1589,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1589,Z1589⟩,⟨bk113.2.1.1.1.1,(R (zp false [39,51] [40] 1 0 (by decide)) u40 40),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3593,(zp false [17,24,51] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 37 3 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1024,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z1024,Z1024⟩,⟨(R Z1624 u87 87),(zp true [21,31,37] [] 0 0 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2650 u60 60),(zp false [3,9,20] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z192,(zp true [7,28] [32] 0 1 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),Z192⟩,⟨(R u88 Z1238 88),(zp true [11,19,62] [] 0 0 (by decide)),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1884,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z1884,Z1884⟩,⟨Z2821,(zp false [3,51,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z486 78),(zp true [21,31] [16] 1 0 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1387,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1387,Z1387⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3105,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1513,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1513,Z1513⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,54] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3489,(zp false [9,24,27] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 44 1 (by decide)),(zp false [18,20,33] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1063,(zp true [7,26,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,41,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u124 Z2674 124),(zp false [3,17,51] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(zp false [20,53,57] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1255,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1255,Z1255⟩,⟨Z1962,(zp true [26,28,31] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u88 Z2870 88),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(R (zp false [33,39,53] [] 0 0 (by decide)) u40 40),bk107.1.1.2.1.2.1⟩,⟨Z1410,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1410,Z1410⟩,⟨Z2202,(zp false [3,17] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z3211,(zp false [6,18,24] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [41,55] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1537,(zp true [19,28,35] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk113.1.1.2.2.1,(R (zp false [20,39] [46] 0 1 (by decide)) u40 40),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3530,(R (zp false [9,39,57] [] 0 0 (by decide)) u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 4 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1103,(zp true [7,31,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1778,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z1778,Z1778⟩,⟨Z2734,(R (zp false [3,20,39] [] 0 0 (by decide)) u40 40),Z2734,Z2734⟩⟩,⟨⟨Z341,(zp true [14,21] [32] 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z341⟩,⟨Z1309,(zp true [11,31,35] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z1996,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1996,Z1996⟩,⟨Z2942,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2942,Z2942⟩⟩,⟨⟨Z607,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z607,Z607⟩,⟨(R Z1439 u60 60),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 (R u48 Z3280 48) 64),(R (zp false [6,27,39] [] 0 0 (by decide)) u40 40),(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩,⟨⟨Z936,(zp true [7,11,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1577,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [27,39] [40] 1 0 (by decide)) u40 40),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3570,(zp false [17,20,30] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z166,(zb 61 1 (by decide)),(zp false [18,33,57] [] 0 0 (by decide)),Z166⟩,⟨Z1139,(zp true [11,14,28] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨(R (R Z1859 u40 40) u44 44),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,⟨(R Z2782 u126 126),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u88 Z398 88),(zp true [19,21] [32] 0 1 (by decide)),(R (zp false [27,30,39] [] 0 0 (by decide)) u40 40),(R u88 Z398 88)⟩,⟨Z1325,(zp true [11,41,55] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2048,(zp true [31,35,55] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,38] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1489,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1489,Z1489⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3372,(zp false [9,17,27] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z992,(zp true [7,19,28] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1593,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1593,Z1593⟩,⟨Z2575,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z2575,Z2575⟩,⟨Z3602,(zp false [17,27,29] [] 0 0 (by decide)),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 1 (by decide)),(zp false [17,27,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1003,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1605,(zp true [21,26,37] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z178,(m.conC 6 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z178⟩,⟨Z1162,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1162,Z1162⟩,⟨Z1870,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1870,Z1870⟩,⟨Z2787,(zp false [3,29,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [19,38] [32] 0 1 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1333,(zp true [14,19,21] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2082,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2082,Z2082⟩,⟨(R u124 Z3087 124),(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [28,62] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1497,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1497,Z1497⟩,⟨bk109.2.1.1.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3382,(zp false [9,17,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 38 4 (by decide)),(R (zp false [17,39,51] [] 0 0 (by decide)) u40 40),bk65.1.2.1.1.1⟩,⟨Z1029,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z1029,Z1029⟩,⟨(R u64 Z1632 64),(zp true [21,31,62] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u124 Z2659 124),(zp false [3,9,51] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,41] [32] 0 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u88 Z1243 88),(zp true [11,21,31] [] 0 0 (by decide)),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1889,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1889,Z1889⟩,⟨(R Z2836 u87 87),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z500,(zp true [21,38] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u40 40),Z500⟩,⟨Z1392,(zp true [14,21,37] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2155,(zp true [37,41,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(zp true [35,55] [16] 1 0 (by decide)),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1518,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1518,Z1518⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3498,(zp false [9,24,57] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 1 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1076,(zp true [7,28,35] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1742,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z1742,Z1742⟩,⟨bk49.2.2.1.2.1,(zp false [3,18,24] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z300,(zp true [11,31] [32] 0 1 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),Z300⟩,⟨Z1278,(zp true [11,26,28] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z1972,(zp true [26,31,38] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R u88 Z2879 88),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z565,(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),Z565,Z565⟩,⟨Z1415,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1415,Z1415⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3258 u128 128),(zp false [6,18,54] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z904,(zp true [55,62] [32] 0 1 (by decide)),Z904,Z904⟩,⟨(R Z1545 u14 14),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3540,(zp false [17,18,29] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 3 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u40 40),bk65.2.1.1.1.2.2⟩,⟨Z1114,(zp true [7,41,55] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1784,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z1784,Z1784⟩,⟨Z2754,(zp false [3,24,30] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R Z350 u87 87),(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [24,39,54] [] 0 0 (by decide)) u40 40),(R Z350 u87 87)⟩,⟨Z1314,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1314,Z1314⟩,⟨Z2025,(zp true [28,31,55] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R Z2972 u60 60),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z615,(zp true [26,31] [16] 1 0 (by decide)),Z615,Z615⟩,⟨(R u124 Z1449 124),(zp true [14,31,55] [] 0 0 (by decide)),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3322,(zp false [6,29,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z960,(zp true [7,14,21] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1582,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1582,Z1582⟩,⟨bk113.1.2.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3578,(zp false [17,20,54] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 5 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u40 40),bk65.1.1.1.2.1⟩,⟨(R Z1010 u24 24),(zp true [7,21,31] [] 0 0 (by decide)),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1614,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1614,Z1614⟩,⟨bk113.2.1.1.2.1,(zp false [3,6,18] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z185,(zp true [7,14] [32] 0 1 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z185⟩,⟨Z1166,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1166,Z1166⟩,⟨Z1876,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z1876,Z1876⟩,⟨Z2807,(R (zp false [3,33,39] [] 0 0 (by decide)) u40 40),Z2807,Z2807⟩⟩,⟨⟨Z455,(zp true [19,62] [16] 1 0 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z455⟩,⟨Z1365,(zp true [14,19,31] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2091,(zp true [31,41,55] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨(R u124 Z3098 124),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [31,37] [32] 0 1 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1501,(zp true [19,21,37] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk109.1.2.2.1.1,(zp false [17,33] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3418,(R (zp false [9,18,39] [] 0 0 (by decide)) u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u88 Z1033 88),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u64 (R u16 Z1641 16) 64),(zp true [21,35,62] [] 0 0 (by decide)),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨(R u124 Z2665 124),(zp false [3,17,20] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,62] [32] 0 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R u88 Z1247 88),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2840,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z2840,Z2840⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(zp false [29,51,57] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1398,(zp true [14,21,62] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R (R Z2178 u44 44) u46 46),(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨(R Z3153 u126 126),(zp false [6,17,29] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(zp true [37,55] [32] 0 1 (by decide)),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1523,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1523,Z1523⟩,⟨(R u49 Z2505 49),(zp false [18,51] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(zp false [9,27,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,(zb 51 2 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),Z88⟩,⟨(R Z1091 u87 87),(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z1768,Z1768⟩,⟨bk113.2.2.1.1.1,(zp false [3,18,33] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z320,(zp true [11,55] [32] 0 1 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),Z320⟩,⟨Z1299,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1299,Z1299⟩,⟨Z1986,(zp true [26,31,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2893,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,(zp true [14,26,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3263,(zp false [6,20,54] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z908,(zp true [7,11,19] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R u78 Z1559 78),(zp true [19,35,41] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2521 113),(zp false [24,30] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3555,(zp false [17,18,51] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z159,(zb 57 2 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z159⟩,⟨(R u88 Z1123 88),(zp true [7,55,62] [] 0 0 (by decide)),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2763,(zp false [3,24,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z354,(zp true [14,37] [32] 0 1 (by decide)),(zp false [24,54,57] [] 0 0 (by decide)),Z354⟩,⟨Z1318,(zp true [11,35,55] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2035,(zp true [28,37,41] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [26,55] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 Z1459 124),(zp true [14,35,55] [] 0 0 (by decide)),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk107.2.1.2.1.1,(zp false [9,17] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3328,(R (zp false [6,39,51] [] 0 0 (by decide)) u40 40),Z3328,Z3328⟩⟩,⟨⟨(R Z983 u87 87),(zp true [7,14,41] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1586,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1586,Z1586⟩,⟨bk113.1.2.2.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3586,(zp false [17,24,30] [] 0 0 (by decide)),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 35 3 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u88 Z1021 88),(zp true [7,21,62] [] 0 0 (by decide)),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1621,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1621,Z1621⟩,⟨Z2626,(zp false [3,6,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z189,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(zp false [20,24,54] [] 0 0 (by decide)),Z189⟩,⟨(R Z1170 u24 24),(zp true [11,19,41] [] 0 0 (by decide)),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1880,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1880,Z1880⟩,⟨Z2816,(R (zp false [3,39,54] [] 0 0 (by decide)) u40 40),Z2816,Z2816⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [21,25] [16] 1 0 (by decide)) u90 90),(zp false [29,30,54] [] 0 0 (by decide)),(R Z480 u14 14)⟩,⟨Z1382,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1382,Z1382⟩,⟨(R Z2099 u112 112),(zp true [31,55,62] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3102 124),(R (R (zp false [5,39,53] [] 0 0 (by decide)) u40 40) u70 70),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z764,(zp true [31,41] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1507,(zp true [19,21,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.2.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3464,(zp false [9,20,27] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 42 3 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1044,(zp true [7,26,28] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u88 Z1656 88),(zp true [21,37,62] [] 0 0 (by decide)),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u124 Z2671 124),(zp false [3,17,30] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z263,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [20,33,39] [] 0 0 (by decide)) u40 40),Z263⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z1939,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1939,Z1939⟩,⟨(R u64 Z2851 64),(R (R (zp false [5,9,39] [] 0 0 (by decide)) u40 40) u70 70),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),(R (zp false [30,39,51] [] 0 0 (by decide)) u40 40),bk107.1.1.1.1.2.1⟩,⟨Z1407,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1407,Z1407⟩,⟨Z2198,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2198,Z2198⟩,⟨(R u64 Z3173 64),(zp false [6,17,53] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1530,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1530,Z1530⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3521,(zp false [9,30,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 53 0 (by decide)),(zp false [18,27,33] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1100,(zp true [7,31,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1772,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z1772,Z1772⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z331,(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [24,30,39] [] 0 0 (by decide)) u40 40),Z331⟩,⟨(R Z1305 u90 90),(zp true [11,28,55] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z1993 u70 70),(zp true [26,41,55] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z599,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z599,Z599⟩,⟨Z1434,(zp true [14,28,31] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 (R u48 Z3272 48) 64),(zp false [6,24,57] [] 0 0 (by decide)),(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨Z932,(zp true [7,11,26] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1574,(zp true [19,55,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk49.1.2.1.2.2.1,(zp false [27,30] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3566,(zp false [17,20,24] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z163,(m.conC 0 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),Z163⟩,⟨(R u88 Z1132 88),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1837,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1837,Z1837⟩,⟨Z2776,(zp false [3,27,51] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R u88 Z385 88),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(zp false [27,29,53] [] 0 0 (by decide)),(R u88 Z385 88)⟩,⟨Z1322,(zp true [11,37,55] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2044,(zp true [28,55,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1468,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1468,Z1468⟩,⟨bk45.1.2.1.2.1,(zp false [17,18] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3352,(zp false [9,17,18] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R Z988 u87 87),(zp true [7,19,21] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1590,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1590,Z1590⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [39,53] [40] 1 0 (by decide)) u40 40),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3595,(zp false [17,24,53] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 0 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1025,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z1025,Z1025⟩,⟨Z1625,(zp true [21,31,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2651,(zp false [3,9,24] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z193,(zp true [7,31] [16] 1 0 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),Z193⟩,⟨(R u88 Z1239 88),(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1885,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z1885,Z1885⟩,⟨Z2827,(R (zp false [5,6,9] [] 0 0 (by decide)) u70 70),Z2827,Z2827⟩⟩,⟨⟨Z489,(zp true [21,31] [32] 0 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z489⟩,⟨Z1388,(zp true [14,21,26] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1514,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1514,Z1514⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,57] [40] 1 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3491,(zp false [9,24,29] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 44 4 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1064,(zp true [7,26,55] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2677,(zp false [3,17,53] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z270,(zp true [11,26] [16] 1 0 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),Z270⟩,⟨Z1257,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1257,Z1257⟩,⟨(R (R Z1964 u40 40) u46 46),(zp true [26,28,55] [] 0 0 (by decide)),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,⟨Z2872,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R (zp false [33,39,57] [] 0 0 (by decide)) u40 40),bk107.1.1.1.2.1.2⟩,⟨Z1411,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1411,Z1411⟩,⟨Z2203,(zp false [3,18] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u64 Z3220 64),(zp false [6,18,29] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1540 u14 14),(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3531,(zp false [9,53,57] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 5 (by decide)),(zp false [18,27,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1104,(zp true [7,35,41] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1779,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u126 126),Z1779,Z1779⟩,⟨Z2744,(zp false [3,20,51] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z344,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R (zp false [24,33,39] [] 0 0 (by decide)) u40 40),Z344⟩,⟨Z1310,(zp true [11,31,37] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R (R Z2017 u40 40) u47 47),(zp true [28,31,35] [] 0 0 (by decide)),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2946,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z611,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z611,Z611⟩,⟨Z1445,(zp true [14,31,35] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 (R u48 Z3284 48) 64),(zp false [6,27,54] [] 0 0 (by decide)),(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩,⟨⟨Z941,(zp true [7,11,55] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1578,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk49.1.2.2.1.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3572,(zp false [17,20,33] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z167,(m.conC 7 (by decide)),(R (zp false [18,39,51] [] 0 0 (by decide)) u40 40),Z167⟩,⟨(R Z1146 u70 70),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z1862 u40 40) u44 44),(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨Z2783,(R (zp false [3,29,39] [] 0 0 (by decide)) u40 40),Z2783,Z2783⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),(zp false [27,30,51] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80)⟩,⟨Z1326,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1326,Z1326⟩,⟨Z2076,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2076,Z2076⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u40 40) u70 70),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,55] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1490,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1490,Z1490⟩,⟨bk109.1.2.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3373,(zp false [9,17,29] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z993,(zp true [7,19,31] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1599,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1599,Z1599⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3606,(zp false [17,27,30] [] 0 0 (by decide)),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 33 2 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1004,(zp true [7,19,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1608,(zp true [21,26,38] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [3,5,39] [] 0 0 (by decide)) u40 40) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z181,(zb 62 2 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),Z181⟩,⟨Z1163,(zp true [11,14,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1873,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1873,Z1873⟩,⟨Z2795,(R (zp false [3,30,39] [] 0 0 (by decide)) u40 40),Z2795,Z2795⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [19,55] [16] 1 0 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u40 40),bk65.2.2.2.2.1.2⟩,⟨Z1360,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1360,Z1360⟩,⟨Z2085,(zp true [31,37,62] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R u124 Z3092 124),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [31,35] [16] 1 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1498,(zp true [19,21,26] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,29] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3412,(zp false [9,18,24] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 38 5 (by decide)),(R (zp false [17,39,53] [] 0 0 (by decide)) u40 40),(R u65 Z34 65)⟩,⟨Z1030,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z1030,Z1030⟩,⟨(R u64 (R u16 Z1635 16) 64),(zp true [21,35,37] [] 0 0 (by decide)),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨Z2660,(zp false [3,9,53] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,55] [32] 0 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R u88 Z1244 88),(zp true [11,21,55] [] 0 0 (by decide)),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1890,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1890,Z1890⟩,⟨(R Z2837 u87 87),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [21,55] [16] 1 0 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u40 40),(R u78 Z503 78)⟩,⟨Z1394,(zp true [14,21,41] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2175,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z2175,Z2175⟩,⟨bk109.2.2.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(zp true [37,41] [16] 1 0 (by decide)),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1519,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1519,Z1519⟩,⟨bk49.1.1.1.2.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3500,(zp false [9,27,29] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 48 4 (by decide)),(R (zp false [18,24,39] [] 0 0 (by decide)) u40 40),bk65.1.2.2.2.1.1⟩,⟨Z1088,(zp true [7,28,37] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z1754,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90),Z1754,Z1754⟩,⟨bk113.2.2.1.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z308,(zp true [11,35] [32] 0 1 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z308⟩,⟨Z1292,(zp true [11,26,31] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z1975,(zp true [26,31,41] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u88 Z2882 88),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1416,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1416,Z1416⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,39] [40] 1 0 (by decide)) u40 40),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3260 u128 128),(zp false [6,20,27] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z905,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z905,Z905⟩,⟨Z1547,(zp true [19,31,55] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk113.1.2.1.1.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3542,(zp false [17,18,30] [] 0 0 (by decide)),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,(m.conC 9 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z139⟩,⟨Z1115,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1115,Z1115⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2756,(R (zp false [3,24,39] [] 0 0 (by decide)) u40 40),Z2756,Z2756⟩⟩,⟨⟨(R Z351 u87 87),(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [24,39,57] [] 0 0 (by decide)) u40 40),(R Z351 u87 87)⟩,⟨Z1315,(zp true [11,31,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2028,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z2028,Z2028⟩,⟨(R u124 Z2975 124),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [26,31] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1456,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1456,Z1456⟩,⟨(R u107 Z2241 107),(zp false [6,20] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3324,(zp false [6,29,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z962,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z962,Z962⟩,⟨Z1583,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1583,Z1583⟩,⟨bk113.1.2.2.1.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3581,(zp false [17,20,57] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 0 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u88 Z1016 88),(zp true [7,21,41] [] 0 0 (by decide)),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1617,(zp true [21,26,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z186,(zp true [7,21] [32] 0 1 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),Z186⟩,⟨Z1167,(zp true [11,19,26] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1877,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1877,Z1877⟩,⟨Z2808,(zp false [3,33,51] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨Z459,(zp true [19,62] [32] 0 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),Z459⟩,⟨Z1371,(zp true [14,19,35] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2094,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z2094,Z2094⟩,⟨(R (R u124 Z3099 124) u128 128),(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z724,(zp true [31,38] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1503,(zp true [19,21,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,33] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3433,(zp false [9,18,51] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 3 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u88 Z1034 88),(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u64 (R u16 Z1644 16) 64),(zp true [21,37,38] [] 0 0 (by decide)),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨Z2666,(zp false [3,17,24] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨bk109.1.1.2.1.2,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2841,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z2841,Z2841⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [21,62] [16] 1 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1400,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1400,Z1400⟩,⟨Z2195,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2195,Z2195⟩,⟨(R u64 Z3162 64),(zp false [6,17,30] [] 0 0 (by decide)),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1524,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1524,Z1524⟩,⟨bk113.1.1.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3512,(zp false [9,27,57] [] 0 0 (by decide)),Z3512,Z3512⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 3 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1093,(zp true [7,28,62] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1769,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1769,Z1769⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,18,39] [] 0 0 (by decide)) u40 40),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z326,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(zp false [24,29,53] [] 0 0 (by decide)),Z326⟩,⟨(R Z1301 u90 90),(zp true [11,26,62] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1990,(zp true [26,35,55] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z589 u44 44),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1424,(zp true [14,26,55] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3266 64),(zp false [6,24,27] [] 0 0 (by decide)),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z922,(zp true [7,11,21] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [19,35,62] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨Z2522,(zp false [24,33] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3557,(zp false [17,18,53] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z160,(zb 57 3 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),Z160⟩,⟨(R u88 Z1125 88),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2764,(zp false [3,27,29] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z355 16),(zp true [14,38] [32] 0 1 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1319,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1319,Z1319⟩,⟨Z2038,(zp true [28,37,55] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1460 u90 90),(zp true [14,37,41] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [9,20] [40] 1 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3337,(R (zp false [6,39,53] [] 0 0 (by decide)) u40 40),Z3337,Z3337⟩⟩,⟨⟨(R Z984 u87 87),(zp true [7,14,55] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1587,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1587,Z1587⟩,⟨bk113.1.2.2.2.1,(R (zp false [33,39] [40] 1 0 (by decide)) u40 40),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3589,(zp false [17,24,33] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 37 0 (by decide)),(zp false [17,30,33] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u88 Z1022 88),(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1622 u87 87),(zp true [21,28,62] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2628,(zp false [3,9,17] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z190,(zp true [7,26] [16] 1 0 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),Z190⟩,⟨(R Z1173 u24 24),(zp true [11,19,55] [] 0 0 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1881,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1881,Z1881⟩,⟨Z2818,(R (zp false [3,39,57] [] 0 0 (by decide)) u40 40),Z2818,Z2818⟩⟩,⟨⟨Z483,(zp true [21,26] [16] 1 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u40 40),Z483⟩,⟨Z1383,(zp true [14,19,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R Z2100 u112 112),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (zp false [5,39,57] [] 0 0 (by decide)) u40 40) u70 70),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z767,(zp true [31,55] [16] 1 0 (by decide)),Z767,Z767⟩,⟨Z1509,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1509,Z1509⟩,⟨(R u109 Z2328 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,(zp false [9,20,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 42 4 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1045,(zp true [7,26,31] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨(R u88 Z1662 88),(zp true [21,38,55] [] 0 0 (by decide)),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u124 Z2672 124),(zp false [3,17,33] [] 0 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z266,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R (zp false [20,39,53] [] 0 0 (by decide)) u40 40),Z266⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z1943,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z1943,Z1943⟩,⟨Z2867,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(zp false [30,51,53] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1408,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1408,Z1408⟩,⟨Z2199,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z2199,Z2199⟩,⟨Z3176,(zp false [6,17,54] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [38,62] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1532,(zp true [19,26,62] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3524,(zp false [9,30,57] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 1 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u40 40),bk65.2.1.1.2.2.2⟩,⟨Z1101,(zp true [7,31,55] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1774,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1774,Z1774⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z333,(zp true [14,19] [32] 0 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),Z333⟩,⟨Z1306,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨(R Z1994 u70 70),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z605,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),Z605,Z605⟩,⟨(R Z1435 u60 60),(zp true [14,28,55] [] 0 0 (by decide)),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 (R u48 Z3274 48) 64),(zp false [6,27,29] [] 0 0 (by decide)),(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩,⟨⟨(R Z933 u90 90),(zp true [7,11,28] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1575,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨bk49.1.2.1.2.1,(zp false [27,30] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3568,(zp false [17,20,27] [] 0 0 (by decide)),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z164,(m.conC 1 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),Z164⟩,⟨(R u88 Z1134 88),(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1853,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),Z1853,Z1853⟩,⟨Z2779,(zp false [3,27,53] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z386,(zp true [14,62] [32] 0 1 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),Z386⟩,⟨Z1323,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1323,Z1323⟩,⟨Z2046,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z2046,Z2046⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,31] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1471,(zp true [14,38,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(zp false [17,18] [46] 0 1 (by decide)),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3357,(zp false [9,17,20] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z989,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z989,Z989⟩,⟨Z1591,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),Z1591,Z1591⟩,⟨bk113.1.2.1.2.1,(R (zp false [39,54] [40] 1 0 (by decide)) u40 40),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3598,(zp false [17,24,54] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 1 (by decide)),(R (zp false [17,33,39] [] 0 0 (by decide)) u40 40),bk65.1.1.2.2.1.1⟩,⟨(R u88 Z1026 88),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1626,(zp true [21,31,41] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R Z2652 u60 60),(zp false [3,9,27] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z194,(zp true [7,31] [32] 0 1 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z194⟩,⟨(R u88 Z1240 88),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1886,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1886,Z1886⟩,⟨Z2830,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z492 78),(zp true [21,37] [16] 0 0 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1389,(zp true [14,21,28] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [37,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk45.2.2.2.1.1,(zp false [6,9,18] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z775 u80 80),(zp true [31,62] [16] 1 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1515,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1515,Z1515⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,57] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3493,(zp false [9,24,30] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 4 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1065,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2681,(zp false [3,17,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z271 u14 14),(zp true [11,26] [32] 0 1 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨Z1258,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1258,Z1258⟩,⟨(R (R Z1967 u40 40) u46 46),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,⟨(R u88 Z2873 88),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(zp false [33,53,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1412,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1412,Z1412⟩,⟨Z2204,(zp false [3,20] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R Z3237 u47 47),(zp false [6,18,30] [] 0 0 (by decide)),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [55,61] [32] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1541,(zp true [19,28,62] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨bk113.1.1.2.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3536,(zp false [17,18,20] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 54 0 (by decide)),(zp false [18,27,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1105,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨Z1780,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1780,Z1780⟩,⟨Z2748,(zp false [3,20,53] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(zp false [24,33,54] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1311,(zp true [11,31,38] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R (R Z2018 u40 40) u47 47),(zp true [28,31,37] [] 0 0 (by decide)),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2965,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1446 124),(zp true [14,31,37] [] 0 0 (by decide)),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3318,(zp false [6,29,33] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z957,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z957,Z957⟩,⟨Z1579,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1579,Z1579⟩,⟨bk49.1.2.2.2.2.2,(zp false [27,57] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3574,(R (zp false [17,20,39] [] 0 0 (by decide)) u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z172,(zb 61 2 (by decide)),(R (zp false [18,39,53] [] 0 0 (by decide)) u40 40),Z172⟩,⟨Z1159,(zp true [11,14,37] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1866,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1866,Z1866⟩,⟨(R Z2784 u126 126),(zp false [3,29,51] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z406,(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),(zp false [27,30,53] [] 0 0 (by decide)),Z406⟩,⟨Z1327,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1327,Z1327⟩,⟨Z2078,(zp true [31,35,62] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z703 78),(zp true [28,55] [32] 0 1 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1493,(zp true [14,55,62] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk109.2.1.1.1.1,(zp false [17,24] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3375,(zp false [9,17,30] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z997,(zp true [7,19,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1601,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1601,Z1601⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3613,(R (zp false [17,27,39] [] 0 0 (by decide)) u40 40),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
