import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s29309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 927841584031383580) (lf 15772016811) (lf 15772016811)) (node (lf 7969930299079227113608) (lf 130856044576816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 140750105313328) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13490004101) (lf 3211625) (lf 13490004101) (lf 13490004101)) (node (lf 3288719377) (lf 9298113863140357341214) (lf 3288719377) (lf 3288719377)) (node (lf 44535388905489) (lf 1153012773199069192) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090799) (lf 8781713142954398154832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436219409) (lf 113254932701212) (lf 5436219409) (lf 5436219409)) (node (lf 16577388723) (lf 1144026463994642508) (lf 16577388723) (lf 16577388723)) (node (lf 1630359) (lf 801722100888240148) (lf 1630359) (lf 1630359)) (lf 139104664576181)) (node (node (lf 253969) (lf 927820694518611984) (lf 253969) (lf 253969)) (node (lf 140200551768223) (lf 116009482977316) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990885) (lf 1153029267752779812) (lf 1990885) (lf 1990885)) (lf 9445872513900345131228))) (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 112156629106716) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052440094493458500) (lf 1071979319478042684) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943787) (lf 1062977062656868400) (lf 16040943787) (lf 16040943787))) (node (node (lf 11611021445) (lf 3457393) (lf 11611021445) (lf 11611021445)) (node (lf 11289920812058490978322) (lf 1144024264971190312) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132505178579145) (lf 7231970428395444469768) (lf 132505178579145) (lf 132505178579145)) (lf 9372026984762097385646)) (node (node (lf 46732801187861) (lf 89620801650718) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685041819) (lf 1004384089891045384) (lf 12685041819) (lf 12685041819)) (node (lf 1007699) (lf 9002947938064399990804) (lf 1007699) (lf 1007699)) (lf 16577880247)) (node (node (lf 88253503491431971867082756) (lf 86867861291036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 140752454975524) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1044926379994775590) (lf 7047258181) (lf 7047258181)) (lf 140204578889967))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 61027123601455) (lf 131948912312348) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523106831) (lf 1062972121565462608) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873069) (lf 8707908135768241799218) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81605370723245044590043142) (lf 3441021) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538661720085) (lf 819749696624312364) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 1153002877996924942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192107241)) (node (node (lf 1237127) (lf 138549404860512) (lf 1237127) (lf 1237127)) (node (lf 4094074925) (lf 140752454746120) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 8560054952304818077732) (lf 1663131) (lf 1663131)) (lf 17114833147)) (node (node (lf 88859811120682653817520134) (lf 139646432772124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 122606955397162) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1098971775351783466) (lf 16443547813) (lf 16443547813)) (lf 3260675))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 86869471985694) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 7674485120582419595272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 8781713131959281877052) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113811198828687) (lf 86863767650332) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443154597) (lf 8855392017465150701620) (lf 16443154597) (lf 16443154597)) (node (lf 974919) (lf 8781496933888400261134) (lf 974919) (lf 974919)) (lf 16577896691)) (node (node (lf 1302683) (lf 79172890492944) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 950349691261059092) (lf 8523341879) (lf 8523341879)) (node (lf 138553297895628) (lf 7674647265562168016932) (lf 138553297895628) (lf 138553297895628)) (lf 141304224768245)) (node (node (lf 26940786647049) (lf 95663954444316) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 1098994318964588586) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1153035865225297962) (lf 16577781927) (lf 16577781927)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 100063611633692) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443753096) (lf 17181597744) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 1062953972912341040) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3178861) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672361) (lf 1144001175227203614) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 8707628889501600137224) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 8781713156148537688168) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14026940553) (lf 6442737692) (lf 14026940553) (lf 14026940553)) (node (lf 12282290327) (lf 113257751511118) (lf 12282290327) (lf 12282290327)) (node (lf 6510288981) (lf 1062930883168043028) (lf 6510288981) (lf 6510288981)) (lf 134705544077493)) (node (node (lf 794641) (lf 79172891050000) (lf 794641) (lf 794641)) (node (lf 516145) (lf 950362886474530852) (lf 516145) (lf 516145)) (node (lf 1990887) (lf 1153035864822644772) (lf 1990887) (lf 1990887)) (lf 9335178535360133824700))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 15906218149) (lf 1144026463994478620) (lf 15906218149) (lf 15906218149)) (node (lf 13758980293) (lf 140752455172156) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 1071986461069115440) (lf 1941613) (lf 1941613))) (node (node (lf 94567664795780) (lf 3375481) (lf 94567664795780) (lf 94567664795780)) (node (lf 16308936883) (lf 113256140750888) (lf 16308936883) (lf 16308936883)) (node (lf 1080978823360118984) (lf 1153024867827154952) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129856946257)) (node (node (lf 10182981059645553156100) (lf 13087014952) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12819259563) (lf 1004396184519131144) (lf 12819259563) (lf 12819259563)) (node (lf 1827037) (lf 747687701318516772) (lf 1827037) (lf 1827037)) (lf 1144050111280365750)) (node (node (lf 88255274414894044026257412) (lf 1144001175226662940) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 950362886608748582) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 8781496947082539794470) (lf 7315693605) (lf 7315693605)) (lf 9445881518900173848766))) (node (node (node (lf 1105927) (lf 3408207) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 131949449314332) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 1099005866588143720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 8707718990081450033212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365063) (lf 3408255) (lf 87420906365063) (lf 87420906365063)) (node (lf 11363716799950764785684) (lf 94566053838892) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704738771093) (lf 1153012773601722382) (lf 134704738771093) (lf 134704738771093)) (lf 132507192074449)) (node (node (lf 10671546503) (lf 711647907975233552) (lf 10671546503) (lf 10671546503)) (node (lf 8389107757) (lf 1004396184921784334) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1153014974101405732) (lf 6510321749) (lf 6510321749)) (lf 17114816755)) (node (node (lf 127005875298439) (lf 918828887084204060) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 950363986388828202) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 7674692304856976687146) (lf 7449944167) (lf 7449944167)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 7822203200455068467230) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 6272631650169745866760) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1153055657642852412) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581174410) (lf 13086556188) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9002857884217955877012) (lf 1080962874669400116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777875) (lf 738671705970737172) (lf 1777875) (lf 1777875)) (lf 16577880243)) (node (node (lf 6241624093) (lf 6641539514444890226704) (lf 6241624093) (lf 6241624093)) (node (lf 34638307647519) (lf 116008409235476) (lf 34638307647519) (lf 34638307647519)) (node (lf 778271) (lf 7010609514903689986084) (lf 778271) (lf 778271)) (lf 139105067245757)) (node (node (lf 10920940892388331929636) (lf 1144009971319816220) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912455614601) (lf 122607492284464) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500754985) (lf 1153055656434892842) (lf 66527500754985) (lf 66527500754985)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 954873077803057180) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772262603) (lf 140751649783858) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 936856480001851440) (lf 7449960491) (lf 7449960491))) (node (node (lf 1400971) (lf 3342701) (lf 1400971) (lf 1400971)) (node (lf 3288670225) (lf 819750793317302312) (lf 3288670225) (lf 3288670225)) (node (lf 101553901283135817486237712) (lf 882780298319101960) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773485231) (lf 1153055660595642472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3422740499) (lf 131952334995484) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 116556286394452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 7674647256766074994708) (lf 8120967257) (lf 8120967257)) (lf 1103514964915290292)) (node (node (lf 417827) (lf 774706000279355420) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1004417077119418404) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1153051257985663012) (lf 1925315) (lf 1925315)) (lf 14093884496544902529118))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 113257751363612) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832771277) (lf 1062972120357503038) (lf 14832771277) (lf 14832771277)) (node (lf 68727060930605) (lf 140753863868464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112161729888388) (lf 3473785) (lf 112161729888388) (lf 112161729888388)) (node (lf 8929043885775664726162) (lf 1080980466318344232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080978823225868432) (lf 8560226073697495678984) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 62129856716849)) (node (node (lf 12147925125) (lf 107214061436974) (lf 12147925125) (lf 12147925125)) (node (lf 16845791403) (lf 1004406080123928584) (lf 16845791403) (lf 16845791403)) (node (lf 1810587) (lf 8707610890496253411364) (lf 1810587) (lf 1810587)) (lf 1693419988264484952)) (node (node (lf 1026915284114751620) (lf 109955994943516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 1004417077253636134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 801734195516145706) (lf 15906709733) (lf 15906709733)) (lf 141304291885296))) (node (node (node (lf 2617434119) (lf 3342673) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 139646433427484) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 1071986467847127148) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 8707746011679214305340) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124972175) (lf 3539327) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148170901) (lf 900815589428756526) (lf 12148170901) (lf 12148170901)) (node (lf 9003002018649834406084) (lf 846754799298150414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419347153)) (node (node (lf 1237129) (lf 810727101253779472) (lf 1237129) (lf 1237129)) (node (lf 12685058221) (lf 1004407180038225934) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 882795691481890852) (lf 6241820749) (lf 6241820749)) (lf 2056427)) (node (node (lf 1035927981061849222) (lf 1080958476085461020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 950373881993625642) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 9002857878166480322602) (lf 6912794663) (lf 6912794663)) (lf 3326217))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260750) (lf 900806793335734302) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 7674584199774221926408) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324271) (lf 1153049060707205182) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140973577) (lf 107214061027356) (lf 1140973577) (lf 1140973577)) (node (lf 34638307581975) (lf 100063611977782) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777815) (lf 8707601874500905631764) (lf 1777815) (lf 1777815)) (lf 66528306159701)) (node (node (lf 105014032031887) (lf 927820693310341136) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 1044957719029415956) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 8781496945983028166692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304224719037)) (node (node (lf 10994736874783114616866) (lf 954862082686615580) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 114912455598217) (lf 116011630624816) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 140749434142768) (lf 66527500509225) (lf 66527500509225)) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 1135017065582231580) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 1044951124644003900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 1044949469739221040) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3309935) (lf 13624500363) (lf 13624500363)) (node (lf 91882494582086001678942224) (lf 1080959575597105192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858316945) (lf 1098953083654111240) (lf 114912858316945) (lf 114912858316945)) (lf 9372026984762366017742)) (node (node (lf 12013723795) (lf 138551552344092) (lf 12013723795) (lf 12013723795)) (node (lf 12819341483) (lf 9372026969911710318676) (lf 12819341483) (lf 12819341483)) (node (lf 1777865) (lf 8707709960891962720276) (lf 1777865) (lf 1777865)) (lf 8121147447)) (node (node (lf 1466531) (lf 900806791724777500) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1071979317867429924) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1153014974235623462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304358985967))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994343) (lf 1080980466318344220) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480325) (lf 1044951125180874820) (lf 15906480325) (lf 15906480325)) (node (lf 110016382146554406048989228) (lf 1153025970157371442) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299827) (lf 139646433230888) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990867) (lf 1153049057083326472) (lf 1990867) (lf 1990867)) (lf 62129454063665)) (node (node (lf 1237015) (lf 113262784675918) (lf 1237015) (lf 1237015)) (node (lf 1126004373065121946) (lf 1004417075240370184) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1728715) (lf 6936741473815424745508) (lf 1728715) (lf 1728715)) (lf 8389615731)) (node (node (lf 30239724216359) (lf 6442778652) (lf 30239724216359) (lf 30239724216359)) (node (lf 6912811079) (lf 1071979318001647654) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 936842186350526506) (lf 16443613413) (lf 16443613413)) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3490133) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 900806791724859422) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 140753462091886) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 1153035866433257532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113811198697611) (lf 79171279937552) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058213) (lf 9371900848231422787630) (lf 12685058213) (lf 12685058213)) (node (lf 9003002017000365523092) (lf 1153019370671587342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153054011731837136)) (node (node (lf 118757323341960) (lf 927820693310242832) (lf 118757323341960) (lf 118757323341960)) (node (lf 138551150149804) (lf 1062972117136277518) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369885) (lf 1071946878650023972) (lf 8389369885) (lf 8389369885)) (lf 14020088513050675347516)) (node (node (lf 57727112241189) (lf 810743593928343580) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1062965521945559082) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 8707746001783609655338) (lf 15638257831) (lf 15638257831)) (lf 3178773))) (node (node (node (lf 110510650499207) (lf 3228003) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695688749) (lf 927828391100006430) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412305) (lf 747672308155727880) (lf 53331750412305) (lf 53331750412305)) (node (lf 110620845065368920025317422) (lf 9003074065242245660740) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44533509398543) (lf 112161125400604) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437512784544503480342) (lf 927851480844189768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827015) (lf 765693303735009300) (lf 1827015) (lf 1827015)) (lf 66528306045013)) (node (node (lf 999903581552459918) (lf 8855211853688846254096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 140752454844436) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 1153025969217847332) (lf 876647) (lf 876647)) (lf 139104664527069)) (node (node (lf 129204361732267) (lf 1135006070465789980) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013001) (lf 127557509644336) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 1044938474622779440) (lf 132506789388489) (lf 132506789388489)) (lf 3162411))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 954863182198259740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 130856849883184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957033582792) (lf 882809985133166640) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13490069641) (lf 3228009) (lf 13490069641) (lf 13490069641)) (node (lf 7583703087) (lf 1080950779504492574) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 765686706665242632) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 1153051260938453072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731956873) (lf 113262784528412) (lf 9731956873) (lf 9731956873)) (node (lf 12819292327) (lf 8855392031758801862734) (lf 12819292327) (lf 12819292327)) (node (lf 2023575) (lf 846758097833033748) (lf 2023575) (lf 2023575)) (lf 139104664461525)) (node (node (lf 794655) (lf 8855364976076177129488) (lf 794655) (lf 794655)) (node (lf 1144019320927797406) (lf 122606552743972) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876163) (lf 8560226089090658467876) (lf 1876163) (lf 1876163)) (lf 9445872513900345131196))) (node (node (node (lf 1597587) (lf 3326269) (lf 1597587) (lf 1597587)) (node (lf 12684992683) (lf 1080976068271767580) (lf 12684992683) (lf 12684992683)) (node (lf 12249124504285802504266) (lf 140750105501756) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250155) (lf 1071984262045827120) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758505093) (lf 3482023) (lf 13758505093) (lf 13758505093)) (node (lf 12282405043) (lf 927853678659469352) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 7674692286165279014920) (lf 114912724066449) (lf 114912724066449)) (lf 9372022478413690945710)) (node (node (lf 46732801122309) (lf 86867861594142) (lf 46732801122309) (lf 46732801122309)) (node (lf 16845873331) (lf 1004392885984198664) (lf 16845873331) (lf 16845873331)) (node (lf 1007691) (lf 1153035863748902932) (lf 1007691) (lf 1007691)) (lf 17114783975)) (node (node (lf 88255274414894044227608610) (lf 1080950779503951900) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907840344261) (lf 950352991003951142) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 140748628820006) (lf 7047258149) (lf 7047258149)) (lf 9445881521099734106334))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 8053850140) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 1062977069569114216) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 9003074055346641010738) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524299813) (lf 8855355984270085161004) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 6936714440123032567822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419363565)) (node (node (lf 1499287) (lf 138551552344160) (lf 1499287) (lf 1499287)) (node (lf 4094074909) (lf 950340894765252622) (lf 4094074909) (lf 4094074909)) (node (lf 2056347) (lf 8707628904894762926116) (lf 2056347) (lf 2056347)) (lf 16980599027)) (node (node (lf 100617059360903) (lf 783720896249823260) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165191) (lf 950357389318963242) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 140748897255466) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 105015105872015) (lf 1144001175226744862) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 1152999579059339272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368015970476) (lf 9003074060844199149628) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6420178585566483398790) (lf 89620801110044) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443154581) (lf 9298113875234985246772) (lf 16443154581) (lf 16443154581)) (node (lf 581655) (lf 1153024868229808142) (lf 581655) (lf 581655)) (lf 16846332147)) (node (node (lf 1269907) (lf 1134986279256293392) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 1004392886789505044) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 8707664933691781955620) (lf 794719) (lf 794719)) (lf 141304224768237)) (node (node (lf 57727649128485) (lf 1080959575597105180) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 1099000916034355242) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8707908131370195288106) (lf 15503777959) (lf 15503777959)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 1144014369366392860) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 17181696048) (lf 5302231115) (lf 5302231115)) (node (lf 8255283307) (lf 1071961172301299760) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033287691) (lf 3195245) (lf 5033287691) (lf 5033287691)) (node (lf 3288702993) (lf 1080950780041494558) (lf 3288702993) (lf 3288702993)) (node (lf 53331750363153) (lf 1153014972222357512) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735727) (lf 9003074085033454960744) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114358941237384) (lf 10939531292) (lf 114358941237384) (lf 114358941237384)) (node (lf 16577388711) (lf 1135020364117311566) (lf 16577388711) (lf 16577388711)) (node (lf 5973385289) (lf 1098959680723877908) (lf 5973385289) (lf 5973385289)) (lf 1135041812513980628)) (node (node (lf 303139) (lf 1134986279256850448) (lf 303139) (lf 303139)) (node (lf 499761) (lf 1004406082002976804) (lf 499761) (lf 499761)) (node (lf 1892547) (lf 8707908128071660404772) (lf 1892547) (lf 1892547)) (lf 9445872510601273245884))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 15906349229) (lf 954876376337989660) (lf 15906349229) (lf 15906349229)) (node (lf 15906480331) (lf 1004410481794383934) (lf 15906480331) (lf 15906480331)) (node (lf 62129722712141) (lf 1099008059235991600) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112159850840196) (lf 3408249) (lf 112159850840196) (lf 112159850840196)) (node (lf 12282388627) (lf 1080977167783411752) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 7674701293364533772296) (lf 941365585509941392) (lf 941365585509941392)) (lf 62129856946225)) (node (node (lf 12147925139) (lf 131954482479144) (lf 12147925139) (lf 12147925139)) (node (lf 12819194011) (lf 116007603929096) (lf 12819194011) (lf 12819194011)) (node (lf 1810643) (lf 6936723459416915230756) (lf 1810643) (lf 1810643)) (lf 13872496543863466164312)) (node (node (lf 125906229502117) (lf 94560953106460) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1004406082137194534) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1153024869840420902) (lf 7852564549) (lf 7852564549)) (lf 9408965512754617893054))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743823) (lf 1135039055815114780) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 1099005867393450088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 1153025970828460092) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363716799950764670996) (lf 1135001672419639340) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 121510330671253) (lf 765690005200125966) (lf 121510330671253) (lf 121510330671253)) (lf 141303419363537)) (node (node (lf 12282224791) (lf 79167521783824) (lf 12282224791) (lf 12282224791)) (node (lf 8389107741) (lf 122605076348942) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 801730896981262372) (lf 6510321741) (lf 6510321741)) (lf 17114816747)) (node (node (lf 819750800901554310) (lf 927836086473162780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 1004407181917274154) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 8560136020396645777450) (lf 7047274535) (lf 7047274535)) (lf 3211529))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780147877691534) (lf 783713203023888414) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 738665108900970504) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 1153035866567475262) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842271574581174406) (lf 94568939094044) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1499191) (lf 9298239976024551850036) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 6567779561946705330196) (lf 1827033) (lf 1827033)) (lf 16846315699)) (node (node (lf 1302559) (lf 711647912404434960) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 122605479002132) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827023) (lf 7674692301558441803812) (lf 1827023) (lf 1827023)) (lf 139105067180221)) (node (node (lf 10920940892388331929608) (lf 819754091852234780) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 128106595147913) (lf 116011093688368) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 855781789896425520) (lf 66528037642313) (lf 66528037642313)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 109957605818396) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 140752455090226) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 1044942872669356080) (lf 7181262891) (lf 7181262891))) (node (node (lf 1663115) (lf 3162479) (lf 1663115) (lf 1663115)) (node (lf 7583703081) (lf 918829986595848232) (lf 7583703081) (lf 7583703081)) (node (lf 101553901350691461298454544) (lf 936823494652854280) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773452495) (lf 1153052362329145452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 10939727900) (lf 10134659219) (lf 10134659219)) (node (lf 1499317) (lf 1144030862041153620) (lf 1499317) (lf 1499317)) (node (lf 8120901705) (lf 8707664924895688933396) (lf 8120901705) (lf 8120901705)) (lf 1135041811574325428)) (node (node (lf 1351843) (lf 783713199668314140) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1044957720103157796) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1153052357497307172) (lf 1925283) (lf 1925283)) (lf 14093884496544902398014))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994347) (lf 1135020364117164060) (lf 34637904994347) (lf 34637904994347)) (node (lf 15906513101) (lf 1071979319612260414) (lf 15906513101) (lf 15906513101)) (node (lf 62129722466349) (lf 8707709977384637136946) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112161729937540) (lf 3506553) (lf 112161729937540) (lf 112161729937540)) (node (lf 1482805) (lf 131948912312360) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 8707800026287440527368) (lf 696403) (lf 696403)) (lf 62129722695761)) (node (node (lf 14295408773) (lf 109964249792584) (lf 14295408773) (lf 14295408773)) (node (lf 855787295240175770) (lf 1004407179635572744) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827019) (lf 1153012775078117412) (lf 1827019) (lf 1827019)) (lf 1693419988130267224)) (node (node (lf 1026919682161262724) (lf 112155286634524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 1044957720237375526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 846770192460939306) (lf 16443580645) (lf 16443580645)) (lf 17249059068))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 1144052852273938460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 1099008065611399276) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 1153029269363392572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198713999) (lf 89619861569552) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154611) (lf 7822347324439237607470) (lf 16443154611) (lf 16443154611)) (node (lf 8117540287063797563540) (lf 936826793187737614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419314385)) (node (node (lf 1220745) (lf 819734300642738192) (lf 1220745) (lf 1220745)) (node (lf 16980091061) (lf 1004410478573158414) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 936838887815643172) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 8486322024707295297670) (lf 94566053412892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 1004417077522071594) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1153024870108856362) (lf 16040927463) (lf 16040927463)) (lf 3162383))) (node (node (node (lf 9740205152083120300038) (lf 3514795) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071961176664227982) (lf 8855337962174994251806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434569) (lf 8560027915313891016712) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291503) (lf 8781713133058793504830) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 26939175854089) (lf 98966985670684) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437260579116744491030) (lf 1144014369366736950) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728711) (lf 9002749779680795328532) (lf 1728711) (lf 1728711)) (lf 66528306159669)) (node (node (lf 105014031999119) (lf 79171279978512) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 1062965520469164052) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 9002857874867945439268) (lf 843877) (lf 843877)) (lf 141304224653533)) (node (node (lf 90068884478223274941366282) (lf 98962489376796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 122608700391472) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820840) (lf 855787287454646320) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309863)))) (node (node (node (node (lf 1204363) (lf 3522869) (lf 1204363) (lf 1204363)) (node (lf 11068532865974057410602) (lf 1144024264971190300) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1679437) (lf 1044957721713770556) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1062963868517138480) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611021451) (lf 3342703) (lf 11611021451) (lf 11611021451)) (node (lf 1466419) (lf 1144009971319816232) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 140746615554056) (lf 132505178595529) (lf 132505178595529)) (lf 9372026984762366017710)) (node (node (lf 12013756563) (lf 139648916504604) (lf 12013756563) (lf 12013756563)) (node (lf 12819341467) (lf 139646433427552) (lf 12819341467) (lf 12819341467)) (node (lf 761939) (lf 9002857866071852417044) (lf 761939) (lf 761939)) (lf 7986896951)) (node (node (lf 1351717) (lf 918821190502694940) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1098994318561935396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 846767993437683750) (lf 1876069) (lf 1876069)) (lf 141304358985919))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 116556286296092) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 1062972120760156228) (lf 15906611405) (lf 15906611405)) (node (lf 110016824881924623227781164) (lf 8707746006181656166450) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 29140480991253) (lf 131949449314344) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 9003074032256896827400) (lf 1728659) (lf 1728659)) (lf 13577312605488510992432)) (node (node (lf 3691241495) (lf 116561319559252) (lf 3691241495) (lf 3691241495)) (node (lf 1126003272882405530) (lf 1044957718224109576) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056403) (lf 7010528450110397169700) (lf 2056403) (lf 2056403)) (lf 8389615723)) (node (node (lf 88858040197222780681601030) (lf 131948911853596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893181639) (lf 1098994318696153126) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 1044928579018031146) (lf 15906676933) (lf 15906676933)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 3539285) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 954849988058611742) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 140753864646772) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 8707908141265799938108) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911367) (lf 89619862126608) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058197) (lf 95665565466670) (lf 12685058197) (lf 12685058197)) (node (lf 729159) (lf 7674692289463813898254) (lf 729159) (lf 729159)) (lf 1153054011731804368)) (node (node (lf 1269787) (lf 954842291477118992) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1071979316391034894) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1098968476816900132) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675216444)) (node (node (lf 26940786663433) (lf 900815587817930780) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877828) (lf 1062972119015325738) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 1153029268155433002) (lf 16577847527) (lf 16577847527)) (lf 3227925))) (node (node (node (lf 13490004103) (lf 3260771) (lf 13490004103) (lf 13490004103)) (node (lf 3288719401) (lf 927828392710619166) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434513) (lf 6936723444023752441864) (lf 62127843434513) (lf 62127843434513)) (node (lf 110621361574202983892762670) (lf 8707908152260916215888) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473609) (lf 112163272884252) (lf 3288473609) (lf 3288473609)) (node (lf 12819292339) (lf 1144024264971386952) (lf 12819292339) (lf 12819292339)) (node (lf 2023647) (lf 6936741465019331723284) (lf 2023647) (lf 2023647)) (lf 66528305913909)) (node (node (lf 999903581552427150) (lf 6715398548333900709904) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015642808479) (lf 1004393987374891044) (lf 105015642808479) (lf 105015642808479)) (node (lf 106994141370981130044981282) (lf 7674728330355460833316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139104664527037)) (node (node (lf 11611234443) (lf 1144013269854748700) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 127558314950704) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461640) (lf 1062952873400696880) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 100062001020956) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 134154579509296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957033566408) (lf 936853181466918960) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 900799099506311300) (lf 3309929) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695688721) (lf 86869472444446) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395921) (lf 6936741458422261956616) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058063) (lf 1153052360450097232) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940559) (lf 116559171977244) (lf 14026940559) (lf 14026940559)) (node (lf 12819292311) (lf 9371900865823608832078) (lf 12819292311) (lf 12819292311)) (node (lf 9076798002143725928598) (lf 855765297221992468) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664461493)) (node (node (lf 237585) (lf 954842292282884112) (lf 237585) (lf 237585)) (node (lf 4228358193) (lf 950357388916310052) (lf 4228358193) (lf 4228358193)) (node (lf 1876131) (lf 8707800041680603316260) (lf 1876131) (lf 1876131)) (lf 9445872513900345000124))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 112158239719452) (lf 15906218155) (lf 15906218155)) (node (lf 14027432139) (lf 140751649865788) (lf 14027432139) (lf 14027432139)) (node (lf 15772246187) (lf 1099005860212703280) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758734481) (lf 3506545) (lf 13758734481) (lf 13758734481)) (node (lf 100617462112403) (lf 112156629106728) (lf 100617462112403) (lf 100617462112403)) (node (lf 132505178579089) (lf 8560136001704948105224) (lf 132505178579089) (lf 132505178579089)) (lf 1974385)) (node (node (lf 10182836931262867980292) (lf 107212987695134) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12684976283) (lf 1004393985495842824) (lf 12684976283) (lf 12684976283)) (node (lf 1007643) (lf 9003074038853966594068) (lf 1007643) (lf 1007643)) (lf 17114783927)) (node (node (lf 88255274378863047984037892) (lf 86869471903772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 1004396186532397094) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 8560136018197622521894) (lf 7852630117) (lf 7852630117)) (lf 9445881521099733975230))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743847) (lf 138546787385372) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197523471) (lf 1062977070374420584) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 1153055656971763762) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325524299797) (lf 927836087681400876) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 1153011674090078222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192107217)) (node (node (lf 10671546515) (lf 139648916504672) (lf 10671546515) (lf 10671546515)) (node (lf 8389107765) (lf 1004393985898496014) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 8781415881189735350308) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980599019)) (node (node (lf 127005875364007) (lf 819749693805658140) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777927) (lf 950362886877184042) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 8707664936990316838954) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 774706003769131038) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092016033906830) (lf 7674512142180183867400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298226494919463764140) (lf 1153051259596275772) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7600770206283894702214) (lf 107212987154460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996881045) (lf 98964100350004) (lf 103915996881045) (lf 103915996881045)) (node (lf 974871) (lf 1153049057485979662) (lf 974871) (lf 974871)) (lf 16443662515)) (node (node (lf 1269899) (lf 1143993478645252112) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 950352989795991572) (lf 8523341871) (lf 8523341871)) (node (lf 778319) (lf 9002812838871671652388) (lf 778319) (lf 778319)) (lf 141304224768189)) (node (node (lf 57727112224777) (lf 95665565057052) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 140751649718314) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 9003074050948594499626) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 918844280247222300) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167996939) (lf 1004410480989077554) (lf 5167996939) (lf 5167996939)) (node (lf 7315742795) (lf 1098982770468175920) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171595) (lf 3244397) (lf 1171595) (lf 1171595)) (node (lf 7583703085) (lf 1134993975838441502) (lf 7583703085) (lf 7583703085)) (node (lf 62127843385361) (lf 846751500763267080) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191861423) (lf 1153051262549065832) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1812111379) (lf 6442999836) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322675) (lf 1144027563506270286) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 140747420860436) (lf 8120901717) (lf 8120901717)) (lf 1135041812513980596)) (node (node (lf 319523) (lf 1143993478645809168) (lf 319523) (lf 319523)) (node (lf 175926021685296) (lf 1004407181514620964) (lf 175926021685296) (lf 175926021685296)) (node (lf 1892515) (lf 1153049058962374692) (lf 1892515) (lf 1892515)) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674276) (lf 113256140750876) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 1004417078864248894) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722662989) (lf 140753326932016) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828891648376964) (lf 3424633) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 16308953267) (lf 1144027563506122792) (lf 16308953267) (lf 16308953267)) (node (lf 1080978823360118928) (lf 1153025967338799112) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 62129856913489)) (node (node (lf 14295408787) (lf 139651063988264) (lf 14295408787) (lf 14295408787)) (node (lf 16845889707) (lf 122604673695752) (lf 16845889707) (lf 16845889707)) (node (lf 1810635) (lf 7674593222366639472676) (lf 1810635) (lf 1810635)) (lf 1693419988264583272)) (node (node (lf 810742502000967812) (lf 95660598951964) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7822338331541218279556) (lf 1004407181648838694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1153025969352065062) (lf 7852564517) (lf 7852564517)) (lf 141304359002353))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585067) (lf 1144046255204073500) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 140753059340392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 7674728343549600366652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431687) (lf 3473791) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685058227) (lf 1144008871808598060) (lf 12685058227) (lf 12685058227)) (node (lf 134705007206549) (lf 6936741461720796839950) (lf 134705007206549) (lf 134705007206549)) (lf 141303419347177)) (node (node (lf 12282159239) (lf 774698303697944592) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810909) (lf 950362884998135822) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389402717) (lf 846766893926055972) (lf 8389402717) (lf 8389402717)) (lf 2089211)) (node (node (lf 1035927981531652258) (lf 954857684640038940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 950367284923760682) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 8707709972986590625834) (lf 7449927719) (lf 7449927719)) (lf 3227913))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 810734800788160542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 6936714436824497684488) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574767) (lf 8707908142365311565886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574514024582) (lf 107213926793244) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638307680295) (lf 927841585239539766) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 6936714443421567451156) (lf 1777863) (lf 1777863)) (lf 9224480056519836713138)) (node (node (lf 4228112399) (lf 783705503087001616) (lf 4228112399) (lf 4228112399)) (node (lf 69823216672799) (lf 1004410478975811604) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 8560136017098110894116) (lf 2089183) (lf 2089183)) (lf 141304224719085)) (node (node (lf 1400875) (lf 918833285130780700) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 122608163455024) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642281) (lf 1062947375842476080) (lf 66528037642281) (lf 66528037642281)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 1080973869248479260) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 1004407183125233724) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1062957271447273520) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3211631) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 927837185984806952) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858317001) (lf 1044909887320358920) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452463) (lf 1153055660864077932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 13087211548) (lf 10403094675) (lf 10403094675)) (node (lf 1491124) (lf 1080980466855444564) (lf 1491124) (lf 1491124)) (node (lf 14564368585) (lf 9002812830075578630164) (lf 14564368585) (lf 14564368585)) (lf 2023543)) (node (node (lf 1368227) (lf 810734797835190300) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1062965521542905892) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1153055656032239652) (lf 1990851) (lf 1990851)) (lf 14093884496544365527102))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (node (lf 26941189349391) (lf 1144027563506122780) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629957) (lf 140751649882174) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 9002857882564526833714) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 8053850152) (lf 33538661834789) (lf 33538661834789)) (node (lf 1745107) (lf 8781587002582412951560) (lf 1745107) (lf 1745107)) (lf 62129722695729)) (node (node (lf 14295670933) (lf 112163273048140) (lf 14295670933) (lf 14295670933)) (node (lf 1126004373065187498) (lf 1004410478170505224) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056415) (lf 765702099828031524) (lf 2056415) (lf 2056415)) (lf 2056315)) (node (node (lf 8412526040113556504708) (lf 113254932480028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1062965521677123622) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 855777391849898026) (lf 15638241477) (lf 15638241477)) (lf 17249059056))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 783713199668396062) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 1099008066416705644) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 8560226102284798001212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 79169333723152) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 954858784957300782) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 1062927584633159694) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153054011731837160)) (node (node (lf 1777813) (lf 900799095143366672) (lf 1777813) (lf 1777813)) (node (lf 16980091053) (lf 1004417075643023374) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1044925280483147812) (lf 6241820701) (lf 6241820701)) (lf 68727329366109)) (node (node (lf 26940786663461) (lf 1135001672419213340) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 1044951123436044330) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 8707718980185845383210) (lf 16577798375) (lf 16577798375)) (lf 3244303))) (node (node (node (lf 9740205152083120300036) (lf 3162467) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 26941189365801) (lf 900806794946347038) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523123217) (lf 8707601867903835865096) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438094895) (lf 1153055657777070142) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3288473615) (lf 100066497314844) (lf 3288473615) (lf 3288473615)) (node (lf 11437512784544503578662) (lf 7600977402648716738632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023635) (lf 1153011674492731412) (lf 2023635) (lf 2023635)) (lf 68727597867093)) (node (node (lf 999886538786652302) (lf 1080943082922639376) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1062972117538930708) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 1153024869706203172) (lf 876645) (lf 876645)) (lf 141304224653501)) (node (node (lf 11745468587) (lf 1080962874132037660) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 116012436029488) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 882808885621522480) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326247)))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 927853678659469340) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 1062965523153518652) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 1071971067906097200) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758505099) (lf 3375473) (lf 13758505099) (lf 13758505099)) (node (lf 11289650596080848748562) (lf 954873077803057192) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 114912858284177) (lf 7674647250169005228040) (lf 114912858284177) (lf 114912858284177)) (lf 8855513644349823500462)) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845889725) (lf 1135039055815180400) (lf 16845889725) (lf 16845889725)) (node (lf 761931) (lf 1153024868632461332) (lf 761931) (lf 761931)) (lf 8523800631)) (node (node (lf 29140078370853) (lf 927828389891653660) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 1099000915631702052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 855775192826642470) (lf 7315726437) (lf 7315726437)) (lf 141304358953151))) (node (node (node (lf 1220741) (lf 3408201) (lf 1220741) (lf 1220741)) (node (lf 61026184060967) (lf 1135023662652096540) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 1099000917779185732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 9002947954557074407474) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987412517) (lf 1144046255204073512) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1153051256106614792) (lf 1744981) (lf 1744981)) (lf 13577312605488242360368)) (node (node (lf 1237139) (lf 10939727968) (lf 1237139) (lf 1237139)) (node (lf 1126004372394033306) (lf 1062972116733624328) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1728667) (lf 7231889378995314442276) (lf 1728667) (lf 1728667)) (lf 8523833459)) (node (node (lf 88859811120685952419553314) (lf 8053391388) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503794375) (lf 140752454991910) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1062942977795948586) (lf 15906676901) (lf 15906676901)) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 105015105904783) (lf 86867861372958) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 140753864745076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167116) (lf 8781695117560772362300) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113810124955783) (lf 79171280199696) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443220149) (lf 1144009971320225838) (lf 16443220149) (lf 16443220149)) (node (lf 974937) (lf 8560136005003482988558) (lf 974937) (lf 974937)) (lf 1153054011597586640)) (node (node (lf 10671579283) (lf 79171279880208) (lf 10671579283) (lf 10671579283)) (node (lf 4228309039) (lf 1098994317085540366) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 140748494602276) (lf 16980353237) (lf 16980353237)) (lf 14020088513050138345532)) (node (node (lf 57727649128487) (lf 918829986595848220) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 1071972721200316458) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 8560226092389193351210) (lf 16040911047) (lf 16040911047)) (lf 3277077))) (node (node (node (lf 9731907717) (lf 3342691) (lf 9731907717) (lf 9731907717)) (node (lf 26941189333009) (lf 954849988864278558) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750395977) (lf 7674593206973476683784) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 8781695128555888640080) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435957257) (lf 113254932439068) (lf 5435957257) (lf 5435957257)) (node (lf 12282388647) (lf 927853679867445324) (lf 12282388647) (lf 12282388647)) (node (lf 1826967) (lf 8707628896098669903892) (lf 1826967) (lf 1826967)) (lf 68727329169461)) (node (node (lf 8191210140077751713934) (lf 783705506442493968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833775) (lf 950352990869733412) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892581) (lf 8560172045895129923620) (lf 1892581) (lf 1892581)) (lf 139104664395965)) (node (node (lf 15772000427) (lf 900819985864507420) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 129756532932656) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033582820) (lf 1071960072789655600) (lf 131957033582820) (lf 131957033582820)) (lf 3244331))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 1080963973643681820) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 134155384815664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 1044939574134423600) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 3288703017) (lf 1134993975838244894) (lf 3288703017) (lf 3288703017)) (node (lf 62127843418129) (lf 7674611221371986198536) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058031) (lf 1153055658985029712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114908697059465) (lf 116561319460892) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577454263) (lf 1080977167783559246) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 1044916484390125588) (lf 1777753) (lf 1777753)) (lf 139104664330421)) (node (node (lf 794653) (lf 1080943082923098128) (lf 794653) (lf 794653)) (node (lf 516157) (lf 1004400584444756004) (lf 516157) (lf 516157)) (node (lf 1925351) (lf 9002947946860493013028) (lf 1925351) (lf 1925351)) (lf 9445872513899808129212))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 12684992677) (lf 1135019264605519900) (lf 12684992677) (lf 12684992677)) (node (lf 130305886871749) (lf 140750105600060) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 140753058463792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758734469) (lf 3252619) (lf 13758734469) (lf 13758734469)) (node (lf 12148170899) (lf 1080976068271767592) (lf 12148170899) (lf 12148170899)) (node (lf 132505178546321) (lf 8707709954294892953608) (lf 132505178546321) (lf 132505178546321)) (lf 62129856946281)) (node (node (lf 83418980840616371454885892) (lf 10939531304) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16845873323) (lf 950352988990685192) (lf 16845873323) (lf 16845873323)) (node (lf 104576584825608356753915930) (lf 1153055654958497812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577781943)) (node (node (lf 88255274414891845003001860) (lf 1134993975837704220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 122606686961702) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 8707709970787567370278) (lf 7315693637) (lf 7315693637)) (lf 9445881521099197104318))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 139646433230876) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 1071984268823871592) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 8560145037491505184828) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987297813) (lf 8855364991469339918380) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 6936723447322287325198) (lf 119311307415701) (lf 119311307415701)) (lf 141303419363561)) (node (node (lf 12282159251) (lf 139651063988320) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 950352989393338382) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 9002776810074652622884) (lf 1810525) (lf 1810525)) (lf 2072827)) (node (node (lf 127005338427527) (lf 900814488306286620) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486430125394151096454) (lf 1004406082405629994) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7231970447087142141994) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 6641611579735509680158) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 1153052359107919932) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7600842263877932630150) (lf 10939072540) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322458773) (lf 1144013269855109172) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 6272631656766815633428) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846348531)) (node (node (lf 4093878293) (lf 711647908646338576) (lf 4093878293) (lf 4093878293)) (node (lf 8523341855) (lf 1004396185324437524) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 1153019372147982372) (lf 1040479) (lf 1040479)) (lf 139105067245805)) (node (node (lf 57727649128457) (lf 1135002771930857500) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 140752455024682) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1153051258388316202) (lf 1908841) (lf 1908841)) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 927851479636181020) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1062972119552196658) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 140750239547440) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269899) (lf 3309933) (lf 1269899) (lf 1269899)) (node (lf 62125695672337) (lf 94564442800168) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 855758700152225800) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485263) (lf 1153052362060709992) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 13087014940) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 1080980466318442580) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 6936777493816350752788) (lf 6510288969) (lf 6510288969)) (lf 1135041812513849524)) (node (node (lf 352291) (lf 86864103194652) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1004410480049553444) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9003074047650059616292) (lf 1990891) (lf 1990891)) (lf 69826975227967))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1080977167783411740) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 1044957721847988286) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930637) (lf 140753461166128) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112161729937546) (lf 3449251) (lf 112161729937546) (lf 112161729937546)) (node (lf 16308920467) (lf 116554675683368) (lf 16308920467) (lf 16308920467)) (node (lf 1080978823360086160) (lf 7674728314962298044424) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 62129856913457)) (node (node (lf 117110136283283) (lf 95668451147822) (lf 117110136283283) (lf 117110136283283)) (node (lf 12013887643) (lf 950362884595482632) (lf 12013887643) (lf 12013887643)) (node (lf 2056413) (lf 8560036937906308562980) (lf 2056413) (lf 2056413)) (lf 1693419988264583256)) (node (node (lf 1026919682631049378) (lf 98959536488476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 1004410480183771174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 8560226090190170095654) (lf 6778560549) (lf 6778560549)) (lf 141304291885296))) (node (node (node (lf 2617368583) (lf 3211601) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810447) (lf 138546787581980) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 140753059438696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 8560172059089269456956) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938927759) (lf 3506559) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170917) (lf 819750796135940142) (lf 12148170917) (lf 12148170917)) (node (lf 134704470204565) (lf 1153014972625010702) (lf 134704470204565) (lf 134704470204565)) (lf 132507057856721)) (node (node (lf 1237141) (lf 783705503086903312) (lf 1237141) (lf 1237141)) (node (lf 11658900734476825231388) (lf 1004406080526581774) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6510321693) (lf 855774093315014692) (lf 6510321693) (lf 6510321693)) (lf 2056435)) (node (node (lf 1035923583015338118) (lf 94564442800156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 1004410480452206634) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 8781496949281563050026) (lf 7986798631) (lf 7986798631)) (lf 3293449))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071952929991475342) (lf 819742000042917918) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523155985) (lf 7231862342004387381256) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856700463) (lf 8781695118660283990078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1187857) (lf 95668450738204) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1080963973644025910) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023641) (lf 7674584206371291693076) (lf 2023641) (lf 2023641)) (lf 2007157)) (node (node (lf 86441664369572064459407374) (lf 918813493921382416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 1044951121959649300) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 8707709969688055742500) (lf 1826975) (lf 1826975)) (lf 141304224719069)) (node (node (lf 10994466657705893576714) (lf 927840484519739420) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128107132035269) (lf 122608297689136) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 1098976173398310960) (lf 62129453998121) (lf 62129453998121)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 109959216431132) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 1004417078730031164) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 140750642249776) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 95663954444328) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595533) (lf 1062924286098276360) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773255855) (lf 1153055660998295662) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12013707411) (lf 138549404860444) (lf 12013707411) (lf 12013707411)) (node (lf 12819341491) (lf 9298239993616737894484) (lf 12819341491) (lf 12819341491)) (node (lf 1777877) (lf 1153019371074240532) (lf 1777877) (lf 1777877)) (lf 8523817079)) (node (node (lf 1400995) (lf 819741997224149020) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1062972118612672548) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 6936741474914936373286) (lf 1990819) (lf 1990819)) (lf 14093884494345342271550))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060971) (lf 116554675683356) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832738501) (lf 140752455188542) (lf 14832738501) (lf 14832738501)) (node (lf 110016824881924623630630956) (lf 1153024870645727282) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661834773) (lf 138546787385384) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728707) (lf 9002947931467330224136) (lf 1728707) (lf 1728707)) (lf 62129722499121)) (node (node (lf 954862087049461892) (lf 113260637192270) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004373065187482) (lf 950373879711924232) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1826971) (lf 6567806592340562624548) (lf 1826971) (lf 1826971)) (lf 8523849851)) (node (node (lf 1368103) (lf 116553870016540) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 1062972118746890278) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 882798990016774186) (lf 15638241445) (lf 15638241445)) (lf 17249042672))) (node (node (node (lf 10134560903) (lf 3473749) (lf 10134560903) (lf 10134560903)) (node (lf 105015105904807) (lf 819741997224230942) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532717255) (lf 140753327874156) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 8707800054874742849596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113810124955787) (lf 107212047613968) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573461) (lf 8855392014166615818286) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 140747018207246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085498367919587536)) (node (node (lf 1777801) (lf 918813493921284112) (lf 1777801) (lf 1777801)) (node (lf 139100905971885) (lf 1044957718626762766) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389369933) (lf 1062939679261065252) (lf 8389369933) (lf 8389369933)) (lf 68727329366077)) (node (node (lf 22542605918217) (lf 1144008871808172060) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1044957720505810986) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1153025969620500522) (lf 15638257863) (lf 15638257863)) (lf 3293455))) (node (node (node (lf 9731907719) (lf 3195235) (lf 9731907719) (lf 9731907719)) (node (lf 3288719405) (lf 918821191845249054) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 1153011673687425032) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 8707800059272789360708) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5435957263) (lf 109962102112284) (lf 5435957263) (lf 5435957263)) (node (lf 11437512784544503578646) (lf 918844281589432392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728663) (lf 8707610881700160389140) (lf 1728663) (lf 1728663)) (lf 68727597867061)) (node (node (lf 999903581552459926) (lf 774698307187736592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 140751649538068) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 8707718976887310499876) (lf 942181) (lf 942181)) (lf 141304224522429)) (node (node (lf 96218878664843) (lf 98964099989532) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107668971721) (lf 122609505796144) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 936852081955274800) (lf 132506789404873) (lf 132506789404873)) (lf 3457321)))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 954875276826345500) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947140) (lf 1062972120223285308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 140751447654448) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758734475) (lf 3441009) (lf 13758734475) (lf 13758734475)) (node (lf 11289920813158069854242) (lf 1080973869248479272) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 132505178595473) (lf 8707664918298619166728) (lf 132505178595473) (lf 132505178595473)) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 86867861331998) (lf 1220629) (lf 1220629)) (node (lf 12685041835) (lf 1004380791356112904) (lf 12685041835) (lf 12685041835)) (node (lf 1007709) (lf 1153025968144105492) (lf 1007709) (lf 1007709)) (lf 17114783987)) (node (node (lf 55528894308389) (lf 954849988058529820) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943859833552900) (lf 140751649669156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 936839987327270950) (lf 7852597349) (lf 7852597349)) (lf 141304358887615))) (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (node (lf 34637904994319) (lf 1144030862041055260) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 140752455237700) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 1153035865762168882) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81605370723245044590043146) (lf 3416479) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 64324987412501) (lf 783720899605282860) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1153055654153191432) (lf 64327135043605) (lf 64327135043605)) (lf 13577312604388730732592)) (node (node (lf 1302679) (lf 13087211616) (lf 1302679) (lf 1302679)) (node (lf 1548349) (lf 1099000913752653832) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 7674611236765148987428) (lf 2056395) (lf 2056395)) (lf 8523833451)) (node (node (lf 88859811084653856798556166) (lf 138546786926620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 116009885630506) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 1071950177184907306) (lf 16443547845) (lf 16443547845)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746027) (lf 1080950779504033822) (lf 131404458746027) (lf 131404458746027)) (node (lf 8191291231262545068174) (lf 6936615357632695353352) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 1153049060572987452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113811198697607) (lf 107212048171024) (lf 113811198697607) (lf 113811198697607)) (node (lf 12148056213) (lf 7822338320538517733428) (lf 12148056213) (lf 12148056213)) (node (lf 729111) (lf 8707709957593427836942) (lf 729111) (lf 729111)) (lf 7852679219)) (node (node (lf 10671579275) (lf 1080943082922541072) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 140752454795278) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 6936777502612443775012) (lf 16980353229) (lf 16980353229)) (lf 14020088509751603462204)) (node (node (lf 57727112241161) (lf 927837185984806940) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1071979318270083114) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 8707800044979138199594) (lf 16040911015) (lf 16040911015)) (lf 3359007))) (node (node (node (lf 110510650499205) (lf 3178857) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695688745) (lf 954849990474891294) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418185) (lf 8560036922513145774088) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 1153049061915164752) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398537) (lf 113260637044764) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388631) (lf 954875277631717452) (lf 12282388631) (lf 12282388631)) (node (lf 2023623) (lf 1153014973027663892) (lf 2023623) (lf 2023623)) (lf 139104664576213)) (node (node (lf 253981) (lf 819734303461523472) (lf 253981) (lf 253981)) (node (lf 140200551833759) (lf 1004396186398179364) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925349) (lf 8707745998485074772004) (lf 1925349) (lf 1925349)) (lf 139104127525053)) (node (node (lf 11745452171) (lf 918834384642424860) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 129757338239024) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 1098981670956531760) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p29309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d46308f538c22093c04481f28ff7013c123818b0ff606fc2b9857903463d147a847fb83161fb43f788b711721f843fd81a30aea3d46044824703e53ca612485cd1e513d3e03281ce8ed700f4058876b06b13d262a28e9f085202c27a2cee70fc120de43388369e8716c477e4f419e0a1f8279fc5b10cc23cb62c385fc9e3702c478cc42b08761512768c5d50b31299e3538f1a94bf0efc01247f9871e12fc1ce47bb99261e2c63887bb03aa31f417e819903c632c42ec81d100be318403180650032005c0e6822f03162cdc59c8a5f05620acc16882cd05a631946518cb7005e16b45338213190e06a410087e10b3222dc2d887f91e8a32ca533c18b040e02240f787fd114e1f940d44a5f8b021ba428285190c011eee64981990f760bf45338c8714be07443c58c710b12177c2ec8cb51962168c78c4a5f966e2ce4032806300be3b4463086e90dca141452f8cb694cf324c3dd8a6704ae3d0a533c2fd0332299c76881ca9e3306643c58c710316081c11b861103e21ff445387e503460694159802f1d3a3192768c2fd03321e2c638801700be0ac463082cd19463b443f088b70ff23c646438edb846a02247a04a6785fa066459b8b390b121ba437282a903a632dc032806300be14146308a5f190e0c7c194832f1e5a32ac0be823f02da299a52fc78b18e216b40c58235040e02240f787fd114e1f940d182c702aa3192126c61104991eee6498c7d0f76297c11c832919551eee63e8c9303321e2c638818b166e2ce476d88b70fc23b4465182cd1e923cfc0d280270002000c019802f195e31941c88117026e05540a784cb0f76160437586e91d3e141401283bf075e10a419085448f7706643c58c7103163a74175831f03761eec6434f3f859a1e2c63885ad196e1b9479f4f498f1631c41038f489e7f1e2c638859b0b5232cc3bd870c9da31e2c638818b067e084c7a68cb705a61b9479f8cb30b52068c0d28ed1006632bc2df84cf0e213cfe0cc86e51e7e0b4c3c58c7103162cdc59c85b9076606840d28ed10b5e168c74e8caf19620c041c88045099e3b2c1d843b38b721e2c6388027006600bc6578c650722133c1d94f4d831616b416181a29e9732cc65a8ea10c1218da7a4c31f190d3d1e3fc87ed03e207bc2bc8007037d3c661948f189e8b1e2c638818b1df23d1276dc7f919263d1c3c58c711e92084c1038eda9e931e2c638818b03e23d127a3c78b18e21fe43f68c7d1926062c2bc81bf000e3d047a2cc8706523d0e18f8cab070a328a7a0c18b040e07ba79fc2d305fe04641584f3d8d4a17f279dc5150a093ce62d885fc9e6f1b042ff4f358b5218da799c77b0e253cc603281d09e5f01147624f2d856606543c58c7119463b4415a82c3193a32dc17e86e51d39220e45388829e5705940b180249e53063c3f687f9037e001c0f947bb8fde1eec3fd81ee9e4f231c4544f258ffa1efc3ef47b98f720022791c25900be080c2c381d29e23174c3638f109df718840c9809504c23bea790c10f05410bb60c6822f037a06fc176804f195609746304f1f914e22323b5c77f0ed63a7a78ec391076710e41d94435871e16ac25f839e884f10d42138544902322dc4084f1b8c12172431b857b111222dc43a4f19870a32aa3c5cf0d19460e2c64947838f0614bc3c54f178bb217f278ac39107653c4e03285049e231e7c34d4f0f9e12222a786c2d9032600fc11381ac9e17017c0e74f099172202a783c5c103260b840d747c58f8a2242782c8b70fd93c060c982051e013c0e0c980470b8606ca780c03f03593bfe0c985c1007e06ca77ec5d30bf91efe3df87f090fb15ec3e2887c9df7087c1014edb9db6321a77cc60f03e13bde30b86190a893bd63f688b710113bce0c9803f03693bc63b8870c9ddf1fbc40ac8b90ff50a76087829c8f871f0c40a4eed8722011c2e183ae9dd71e7c3da4ee98722011c2e183b09dcf22dc3fc4ee5914e20d2771c193008e170c0d84ee1807e02a276fc8a70fc93b762d4802f03513b6e18f8ca290f31efc43c857a9db3025476bc62104053b5631c86678ff222dc44446638cc615fc33347df831e013c12381be81d7231c3ef40e981d200540754ed38dca0b543884ed198e2328c1608c64951701342e581be94eb02642a24a738dca16cc3854a618bbe18543514a59915a22bc41546058c0a296453a85ed14e52106451884094bf31f46498231190d18163028a610bd6297a302c5ef0be22a2a301c6050afa180a767c1dd03aa31ca75bc56b1d6d3b3612d8ec89d970fcc1f185049d93188434e4bf397e62fc428246238c46080a5c6c56d07062e32373c5050a8a1b9c2cc874b0e513b1e3a8874f0b313ab6756817d0813057c0124403881213b42014ec58722133c2df83b29d871e743da461d8c3e18742a24ec190d63afe45f8854909b102c21047c78f8e213275ec56b0776103c24a845e9d7707d41384eb98e8e07d41aa83389d6f0eec2314eb58e9a1e9a759c7470f113ac6207843c8d4315b4392874d0f56098419c469f8d42161c34f484f8c4a151219ac8331172213a199c3350a860cca757c5c90c2219e2756c14502ba05f2755c26703a53aa62d985fa9d4f190c32a85989d4b191432b85989d4705840bb4ea1996a32cc3558c929d3f023c0498544849b063c12681f09d3b045c1584e9b8316069274cc03d0155) (ReplayFast.packedGroup 6 0x1af20d7c193035d3fa60dc8d9a9fcf32ac1c647458a2617c439847438e8a1d0c2cc4fe58a62150c3c4483f915e20fa7f1c6490c7a16627f0c4a71f853f7e09f8faf810605627b5c17f1f5d2316462827b1ed53f7639888a91fb7231c2b388c50f25204e45388129fb304fc2b780cf021605d403b807d02ba10227b0c56f077612747b04fd78e321cc21efc5f100d60e641ef4f7f8a2e3dfa59bc56f06fe2cda7eac0a30049130e25984c29fa717b47134fd1876e0f727e7c6bf115a22bc44f4ac182fe2b027e4c7471f913dfe3838f7e89ab12d42ae84d49f9b020c7e5c4a702153f261bb8fb29f8f129c36d4c618ada31827e2c15902860c527e1c5190106042c04680b1008200f42008fc18a0205627d8c7310cd63ec4458485990e62162423c8c7108d3efe3a383531ea925e6149829112f13ef601a80a89f73159c38b8fb89e97065c7a54fbb86d62b127dcc66d0d7a1e5c799889c9f6715b47d94fb789be137417c4fb58966143409086fb0aaa13127adc4b51eb531f625a8c7c9f671eb434587a69f631af4450c8a311413eae2af878095832b046438fae89a30e9426846a18e4a1a847b14c8786f215b46434ac195823eaa7d7c18714c93eb62b78c869d4715bc7514fab830e2b227bfc4b50aba3dfa7d4c55f0f0d2b06560818715992b064d5871715812b160dc82f89583159c0c2818714ca25dc2b78161196e04fc643817515820d6c1ba80b501a22afc562827b037219d43cb82551f4f2334403c8a3100d3e96327855f0f113e5e25a8f7e9db31cbc45ecf9711791a863a6837302c23e8419c86a11db13e8e7c9872e9f4315bc0a5816102f93e7e2ae87889f3b103c2a24f9b8d161eda7ccc6ff0b313e5e45f88aa9f2b12cc37a84c4996f15bc65b4c6186e631827c9cebf11553e4603e807700493e3e37d872e9f1b1c5c65a4f8b89660e64260436d8e6e0db27c4c03501592076463881c8d231a447c24f279e4e20727c3cf3311512176463885d09cd3e1638f87230b31135628b84d4905f20c44174f83919a212e451884a951f1bdc397411185ea0be408882a0935726ac0c38a8e9f0315bc1bc8ea29eff04d426a4f7d8a2617ac3984f759d8e3dd27bdc50f091215c27bcc0d11d793dde25c85449eeb0dbc19b8339055a3b5a7b9ce9f00493dc624f84629edf13841ee41af8b6e06ba7b6c2c31acd207e457881e9ed7231c7b54cab995623127b5c82707193da63a587490b313d9e25c87490dd93d961278dfc9ec715b43a683790f553d86068845e9ebf12d42ad84d49ebb12d426a4f5b874213427acc4b509a121c643988709e6f174c2d88f369eaf1a4434a85989eab0a8c19b4f4f8cfa1a0c2cc4cb382be030c0ba4855996621527a5c61b04053d1e4348f33918e2312798c7471e53157c32787869e430d2c64e4f098ace1c741b0879286db159c38e836d0f253b5e10085989d8b1c741b08cb49d4322fc45e4cb786e2052c7514cb58ace1cdc64e8793117a32ce45f88c89963174c3d14caf90e221cc4594cab918e209a64ec7370eb5321e09f8ea2834b00cc0d24c7d8ab60e842694c718122096c76b47ed80de178e3f688b70f9117862f185e10a093196310869a98c31d3459bc7250f4922460ca85e31e611fc60ca8315061614142f18f4e8fcb00f405847bb812202a23c5c03d1d3e02a2010cc9300420e24655476b90221f82176c5b30bf902ce2da8ecb0c0100863c58c710042321c7ac80b2804300843c58c7104ae324c0ea8c7c816700843c58c71031602cc45387fd1926075463e826504c63d52059c0b310261f94010878b18e2062c64981d518fa0c0c1328263196a31847a98801104a22441768cb31e961dac65b831505660b8c76e8c648ed71eec64e878b18e2062c15e87571dba328c63282db06290bb63dd8c9d0f1631c40c582ed196e0af436f81a9000a0a821d9c22b0ed50bb6181878b18e2062c1d981a9033f0acc18a40b3902600843dd8c9d0f1631c40c58577033e02cc7908c6481671e2c63885ad196e16a465985af195e011478440218f7632743c58c710316008463e825704ca098c6498c87196a318410386111ea61ff440088a7104a1f944488f5705660aec15e82b518ca32dc65180b30b3616bc2d48caf1966133c79940b38f7632743c58c711eae0af465b82bb18ca062c0d2802700660ecc6578cb31d423b1420d8638804308bc3dd8c9d0f1631c41768c87016632cc1078f2905660aec15e8c65196e1e2c638820f0b52062c59b8b391df23d1c3fe88b7114e1f843f881a5004e000401981bf037632bc2e385cb05d60e442df84cf1d8a10dc65883b1085204dc1f983e3029e008408a86e681670bb4643878b18e23d647ad8ca3063a0c6c1768c87045e1eec64e878b18e2062c7948f4705760af445b8c65196e1f8405983b303493d6e1768c870f7632743c58c71056a0834794c2ed190e1e2c6388f570ff61f8463088b704d23ca465a4f59840e324a176c7bb193a1e2c638825f192632d42e682ed0fda22dc3f08f5b04263d627adc7bb193a1e2c6388f57056a3d6618c8ca29eaf1e2c638818b0342068c0138033005e16a42d68caf18ca32cc65b8f0988723b12213cf090fc502ce3c58c71166e2ce421340af815e003405944278b5e16a46578cb3008a109c762430d8baa1ba4186879d0e513ca63088f289eab)) (q (ReplayFast.packedGroup 6 0x2c143378ad8a0f341e439848198b1e1982164c4c510320b22743ce871c7e0af46c4475d8c6a1d7286bc207042a084c6e650d5841a083c6fd50d38b121c42868c043219f17040da50cd8ca208b2865c0451e294326069810aa18f1e5c7c38730a18b1e5c7a3856287ef0fdc1f38504a187175c2ea8504a183152426250938b66424a85fc18f040e0692854c20d0426370a7b6d0a9217e3db471b50bf85720af46ba50a99b2a42a473450bd8c9e194405650bb8e3a3f6e7ed8562a17316f411481b4a16f152482050b58df6154482050b398ae1d5c62e50018dee1e4e39b90010f2542c63978caf995e158a857c7170e322bca856c2251e9542ae5d08c29056a304a854c2b51c89429e0fe8598a14b143437a85532081206642c8818a147205440550a18e0a1e0a84fc7c50c7142763278eb09fb73f6c434509b8abe193c21e50998dea1cba84bc66d0f2d425604a8024910f025444350938b621e0a848c0e108c9423e1548598a11b0244101508b8d163ad2844c68908b9421e1cc8e4c9f7f05847df50858e2e1cba841c6150b3142060d4907f90721faa347c6930d1e166283ec5bb075d057e0af80d702e941ee1e38504a0f31f04459436d82760db438e885f90be232a83bc5890e1941d6371870ca0e7023405450718e9a1eaa837c4ff080d41b624e906b87761172834c5230845419e1308ec8a0cb13bc2818158a0c701041d650618082417e2df83b0a0bb0edc767505b819a009206dc17d01ab035406d80248acb017c2b250598be23f5a82bc74706a61e22758c4971d6141563148780a0a70ab437650518b863c52827c84b10dd41362358ecea0970eec07250498c2a1982823c3970dde3d62822c37f02ed410e32784a1087a14fc3c450419f46131281fc041075d40f604680aca077140c0bb50398e4a0dfc3d5503786f240d63a687a4a0671d0c2a25031807a02a2817c5230f2140b60ff8338a057105433f845c90ef18242ce85f50c7221dc44050138e6e1c5c3c84147828e404a7fbcff7098140a638b8792a04f0eec22f5025876e1122811c8611101408601d83aca03f10442a2501d811a02c245bc14d116d3b0676084c0a03721ac2b147c78f8e229280cc1450049405e38b87370f2540560b08174a0270a9408e50118b7e0eba7c9cf930981403e207845ca01b0edc226471385c61c3e38985810e1d3fc620584489f77168c74d4f7b828a04727b8c61d0d393d463a087a69e4716d41d74ef9812202c2395cef90e553c8602385c303693be627083da9dbb1d043d14ecf8816111a756c847088d3aae02283ae971b103c22f4a8b8cda0dac3cb497987760ffa463c0370076134a45fc14d1173016c28248b7828e0092457c56f1d5922b628c8ff087bf142c1ef48a785263f4a451c71d1f75226e2b78b8c912f0a1c4bc48938ad63dc20d2c5af0349222e2ac8f20910f065c791487b831a3d4214ec1db1d9d06460c8829c90e7077c5454831831e3be22b8c18b1db906ee0c681ba8acb0654755429f83220a7a150c191054106fe0c681be837b06340de41f3831e07ca0f7c18f03dd07c60c781f087370e3c1cd439d871e0e721cfc38f073d068e0c581a28353062c0d444498aca1122262c4b30989130625984c08ac7158c2b847938ace1e4a0b7c56902dd1e562b387948f23159c3c8444f8aca113a226c5650899111e2b284468897159422541a78316069a0d0c18b0341206e418881a8f8321cc3e047bd914e1ef23edc8a70fb51f3645387cc90c322e44304833917220ca3f1c8b90fc521de45c888a908b228c42247f791461fda42fc8af10bd21d645788ac908722fc4214803917e200a293c8c70a4d20164638804904b209444d4867904a221a428c82510a120e641288388faf219c3eb47cf90ce1f3a3eec8970fb9218e45b88628f7322dc3dc4865916e224a3e9c8b70fa515ee43d857a90c721d42bd486190ee15ea293c8650a4d139e43084e690bf217c27347c190c6139a004c7c100111ef63de8008838306340e04ef18ac63dea17fc5b31de1046616986e502320bfc1584f5b8a2a156c7ad47978ace1e5a268c55d09a132c62b68cb09fbf14647ef4fb38e823eca21ac03108693d4e0c78f529e1706547854c71832e31c2769c5c11da53b362ef8ecc8c47065c3114eb58ada3ad20dac193036906ce0c981b287630e441d846ed89721bb208ec4bb023906c60c981b0835b064c0d641d1832a07420e9c19503a5073e0ca81ce839b06540e641cb832a072a26cc4b509b1134e25a84d289af12d426b4419872a10621d6c3910759402e0478e98875f0e441d7445f8ad6117a1e3c393078d080e0cb820288c315ac230445d8ad61172231c56b08c511962b584648f5715b43d547a38ada1e8a3d3c56d0f4d0ac60cc82b09d3b066474e417b8ade05ea0bac56f02e905de2b781768f4b15b43d247a98ada1ea27d0c3711f413d9e38f8f66a01304f40ac43df89020f7a0bec56f02f9401e1de8504a00b033c801c16106ea05e62b78178a0033e1c3974fff8b661c2c7fec5890bf9134625a870309a132c63918cb09ff717543004ff98ad60eec2824cb38ade32ca7fbc39708013c7e25f8c04906b18e478f88349feb16dc2ff4ff3818603240124ff1894e020c0ac8501080d3fbe38c872e869b1c5c39b8559069a1bdc76c875a9fdb29641c64feb8912) (ReplayFast.packedGroup 6 0x2f4c59c86111ea607cc5aa80871697040c8c04aa596420f241cd841b16ce2a9430881f0954b2ca45eb83fb17a61ac414c848515492c865908611179d15de00282b3008210e42dd83af07922d2c5ba8576800b0acc0d08005034515de5b385bb008210e41d785770c221f8477381f3010e02ac07782990d622d4c1c58c1a96a7452c1f78b3896972d9c15983c916ea15dc308802b16963d140d0457797ae2d4c2bb4b758b461abc2e4910103452d2e1e48b67056600ac0d087e90fd61f3c4338b4b0b462dc63578b6d8b9217d25b3c56b0ade08bc11b823d04862e945a4805f011a03b25a5cb4b17ae2d4e1f78bd30d6203fc14c4b4b879201040f98087000e01bc59fc0ef01552c862b5856f179e08dc7a981f3049a2d4c0438007185646645d7881380be098c076457796520fd45eb40058b5a168c2d785770aea166c159802700060014015802f169608dc0f987fd10262c845b68c3d05ae0a846064b2188720ebc5908f2f1896452c59f4b2196420fd45b84a918316081440688091dbe3b9c0d281a10346000c015802f0b3615d42d185ad0b522a441128b4b046e07ca5a5cbcf16ce2f8c21c84cf21952a465ba8c4494af0c0c1c14a55809e09448cc429f8ada15bc8c48382832329548c7917d040a0acc2b5856f17da2fbc0c8822d17822fcc3f087eb1e0a3b9c433829f14ae300c7a98b4b011a03b402f8049174e09248cc4a578ad615b42b7919b0c2a1a7c53086a317f61a943628ba70b8e168c2fa8bf70ff60f645a58b2d020603a214fc29f180609941348ba70ff62d2a14fc22f0c223d4c0f98b4b000e098c8cc8ba6832329545f7918f040a0acc1128bff0b52068c3f08f05032208bc12e825704be2d2c5d38c03009e46620c8c2b317fe16a40d187e110222fbc2b6856f07060bac1948be903220a7c5b586df05c6301a52ac5370a6a0d6c19c833703ea0a8c52b8a9106be15bc52a4a578ada15bc52b836b06d2298a52bc56f06c6295a5f9c18b09f213ec27e84eb034a06847a68bf3005e301c21c8f2f16d52dd659e8b7518aa30ec267915ca33b013c0df519b8ba615ac2b686150d821a628ccc5cd037d4656044916ea3230d4419c518fa2fa463c8c89194a32f191c2cc5195a2fa2e5c2b68ba10f66464e32887b4a32318a48c883511715464619f822ca31f45f48c7518d8ad615b48c6518f9706088c1c58b8aa31b18842ef86a2a31715ac2b686210ba61a8a552c56b155211bc552517f8ad625c44b9917f08ee194c4ba51898a6e14d4151833a816f15ac2b78a55016e2a528c3c06f0f9a20328c2c1bf0bea460e43387f4a3030154072517f8ad625cc4b8846b12dd45f68be9181071645fa8c0c21f178145fe8be82d9043e2f1a8bec1ed0a6e14d41a8917b859e0cea8bcc5df1e1513962b5856f012a0bd602f80ec85e70bd427282f2a2ef025412c8202a2eb081c8b9c02b1d3545c6032805f08bd45be30882370532428c0f9516b809e45aa8b6c261040545ae2e58ef584760a6477a81bea2d315cc2bc8638a2cf01bc8b2c8390fa1458e33a879488930edc2388448a24b00d4081912495eb120c57a4af788da11cc57b4af588ee122457a51618c2a19728afc68507821172819c55f206545761fa85b500760ec28adc50107d605628acc083115a05642fc85011e2a10028abc50f08e2158a8aac24304a2367a533c59d14cd454e24f86d6a2a3017c88d514f919a233c4258871088e136c2b1514d8a2e01f40998158a29700ec2da83f5075d452610f803f0161444e38b9112a28f228443751458aba157c78a51438b7616fc3c1501b942a17b44d84dc588fa406a63cc9bb0bd626c2633cc7903c607740f38c6698f337140f281d918f137166e28c6aa28317041708710a27f35046e58d6d040e37e26a0d13f0412084c6a0513f9aaa08346dd513d8c42423289dc1d903ba353289cc6c11e7135a689c913b1aee085c6b4513b8426085472451399a9e382410c8df29bdb16f40d8485b8b823bca165c6fb0595206e84985fc85973ed4090885b10360b2a6a3cd471b1e082c6ad4d27857a349a657ccaf0e6137160ef8d289a6f34dc6e28ded040e358a6e2c20b041e352a6d8c01b026d34de6e28db1042a34da89bce9f221202a289ac5bd1de544ce01e81368acb177c2b251318baa1ca2897c55d0c921c0c3c0512d8a96158a895c54b0906158a894c54b08fa158a06bc0dd01ae0092893c041224b02340555123812202aa811d0230be944862f390faa23f010c02384d2a23b15fc34e511b83a61c8c2ef87aaa2331a5c75a51178a5e14c419c511583ea08b2889c72f1f0e1e42888c5010292117c887c417004931f628a8c7ca21b186420c510b8a2a101a884c03d0082134a883d0f11fe64416878817b02f205242045103818a032c01250b9807e42e23d3c08d01cd1a467b487a50d221e9a880c5f510ce1faa80dc3990a922134421901a907b0edc1ed883d1086213287fc53f087943f60b08178a1f713c42808404a1f3128c20150f78786033422f4d3b842a34ea87ac58f0e2143ce38b90b6a1e305740a28176a1df1c7417b50eda0fe0e6a7bdc15d1ef543ae39788bd0ebd43a62af865b0f0d439e2fa806f21cb1f3c44250e388aa12b2870c0350155437e205844aa1bb19443c350db83ea0cca86cc747066d40660a49018960b1c6438b8a0a95b3))) (q (q (ReplayFast.packedGroup 6 0x16a42b886090fd61f1431b4b558bbe07325a8c2e117052d3e02f81ca969715b43d98c0a96932c945d38b2d03ae2e0a592cb2503aa076c5914b25964a07845bd429f8c1218e2110c29f0a6e14d411083389663110c757422184421d4c2b687b284430a7c002822116622d1629b85351ea90a7e3a980050ada15bc1c1829f06061ecc1108bbd181607545d04b3d97162fb40ea8baa94c717645314b3980b2073a599c1cd0396176402c8b3a9663302c5d081d503c22ef45a08aad80b2072a110c22115592ca602c8b218bb2073a556cc2905c242ca530ca61045a462c8c68a9a94c315ac2b6919b14c22a6e54d8aad16f6078c5d94aad83ba07545c94a9b97062fec0ec8ba6952b15ac2b68a95153615ac2b68a950cde2ab254ac66d0cd62a5254cc56b0ada2af454c867515552c7e7a08a54960f061c0c2896a95fb26840c4894895ef06040bf818312b92bd62b78aa58ff6204a548c5370a6a0cda531c1cf00321662409c98f030e29723fdc17f09cb060c4dc41f1809a46620e0c5df039d00161a88004834706140c489a083231f8c05bc80b053100161028191000a02dc159918f005606843f08f050fc6202c8be8ee70fd21f3c0d1822503e208bc2b5856d0ade1394310918d0d46171c3fd8813186e0e0c1758bbd009a0702409c621045e15ac2b686a30b8e1a7c352918b044a0acc102802b03421fac43386cb102630c46178c2d0b520f642fa4813845e15b42b7831307051fee2b6856f06ca0d8c53144e5832200143fd424d8ada1ed20f8c56d01f60a6435284e50f6a31620d1c02b0316081411681a315222a940f8919b15ea09340798b5710e62d12126c615233615ac2b682990d4a1a642e3824d10e6204a57ad19b00d208142b584f909d62c1c14c86a515fa02940828407163e2bd457b8aa8963f0e2c60b4afda2fe2bf2583c56b0ade03bc07f80e904d22bf43628c2d070a305a57ec56f0ad6023407280490c2a15b434c85c7037e2ec421990e283e32ee402681bf0af207c2552c56b0ade2a94046805f01da099c1318c21070a30ca552caa51db62d6a552c56b0ada18542ef86990d4a1b1414c80f301fe2d52548c56b0ada2f1c5ef919b17ae21cc5d28a6104ca0e145e541a38ad615bc1178a91011a03b4074804901de01b205bc0050322463c8be82b30ad615bc05b822d034608bc548808d0aee03b4594805f04622c92548c22f0ad615b45488a61154a2d241188b44954b08d411d8ba495232f7c11a8b5a834708140d187fb871630822bbc56b0ade2bf20d1c56b0ade466c0d18bd7167615dc57e8b568aef466c3fd8bb30aee20247738eda8347168c0d187e10fc63b9c4058a9116522cc45528edb163d2a962b5856d154a1a9435c869f004210cc08290e2954b15ac2b78299070a03bc599826901d12a462d181a30fc6202c2b5856f0aee2a945488afd811a2d2a552c56b08661b1408484ac9523168c0d187e310162bf414c86b917a62d543fd8bb08aef18542b5856d14c2099c2ef86990d4a1b1457e8298816f08940028191231e024405b838b045e15ac2b78c21166246345d5823b169e015407644e58d4a15ac2b686210d3e3b3434c82610b8e174c12686b516b246745db424d976646745ab40b7840a0acc2b5856d0ade0e2405b838b183e308460a85a90c424634351838303462eac2e382eb0fc23c140de40b787120e2c610825f182900160c8918f040a0acc2b5856f152200141128091049a2a9427280b701d2039412e805516660e1459840b7800a07d405b44e581de15dc14c86ab167902de102918f03220acc5488005044a093455280b70aee13941c58c1f169e16a452a8f4103452bf61c58b4f01f2305a2bbc0ef021215dc14c44e5840a0644159918f15220014112824d154a139405bcb1f167a1aac05b829889cb08148c7819105662a440028225154a2bf4272829895fb15ac35286ab0d5e15dc25783fb188913960c8800501ea2d3c1c284e4849b0934552c22f047a090c12084e58ada15bc2728b4514ae2d42272c4e510270e2c5d5424d844a0acc54882050ad615bc1268577053203bc07980ff16aa305c074838504ba30b22bbc6b10d563102126c2b3040a00ac0d087e90f9e02441128a91049a0f24409857701de041414c806f0d56012c5ac45778ad615dc2564813805608142b5856f014a03ec14c806f0d56012402580e516b10936102856b049a029425785778d4a03ec14c424d8ad612ac58384a8800b0acc8c78191152245f4102822d16ce00143f087e91e0a3b9c41b87cf0aee2c842d78033154a2bf45ba83d1049a10cc59c424d8ad615bc5e986111ea609340f98b55185a021c003919910262ec25bacb670ad615bc1cd841b16722dd407780f301fe2d5404680e50092017c8cc8bb096eb0a6403786b1000e2f4c5a9c61103e52ce62b584a9179e2c1e35280ef05312bf6034856b09f213ac1e48401080a10cc36784ad01de0414037804b07162d3a552c205164200cc2d78a9115fa0f245ba8aa495fb2d9c1028baf07362bf43588b530866029459c4afd840a2ebc5b3856b053203bc5e78b3908ea122c583865315f92f3e2b5843309552ce62b5856f16712ebe5b3856b0ade106c5a9829901de12ac5d78b3997a62ce43088f5303e62d540439180975f15ac242846f09022be25a9cb670ad615bc35286b10952) (ReplayFast.packedGroup 6 0xe2c72750d19bea354410c8e14a16b050403350b38a32020c7e250ad893e43227e0cdf51bfe12fc68144ed89da3f0261ec3bf00cd30be0418c3d185d3fde20384011f6316d478a4f8f80aa00d4042475f86ee1d7c7cd9070920f14347c74905920a241c0124ead8cd63ec435e84db1d5a22727d8c7171f6101d628686fb216a1cbc08f88ab02b23afc2808ff680e701cc00080748e5b1cb426e8732996b1c5c2ab86f7068a32d284dc7971f06437a7c9cf930e65423e28686f509821ccc1cb9120a113050403d815898ff144c2a883990df631fa843c3751d45411638b83671969410e37a850d0e2e0d9c3c95027893a409a7dfc7250e3e0ac27d1c557073232727aac14b06f605ea7a6c0d30d2e118a531c19514c53d1e0ee916a9e8b14448794a998abe410a54aca9515313cee2d98efc95171c745454f35828a05d278ec1e122e93bd6276915a9db7081c86a4bc78a922f1a76cc7371e1139f62e991389cf702448a44ded829641120d2c3711f7d062e0c581a49bbf0b9c86844d18a2a13426e2c2a91ecd368623184610786443a697c4b51e75327637a8c7f9f461302633c471076e111a62ac7171db23272625c1610ade1d1c2af85449883377c70d82091cad30f62c585830c022fdc2fe4c0f981e2e5c15e8c54987739ec70c86ab1cf930c634d84649837150c3c34bf7894e306a14ecc6717ee0a7469781e118fd30be1c883930a321012195c32b0a8930ae2b684b707262f8e3928be29843125c1c883952135306e1c88393010614642004c03893e300a60bc469210d301e28c915898070e541c9908897ef319c64a8d5503ae36825f1c1430a09105e063841708bd2f2e8b0865d0c2e1e8a5e3c5090ac51d7e1bb90348eb31d6428f875e97830254310916c8f2b158c7a3879497732ee45e08bc704262dfa5e0c209185d2ee65f68b83041a2f025d7c01501512e466108b91042608645ff4b919706085c5cb4b8f808216ec78e4b8b974230a41098c0a96a32e3c5c84b4b8d0e1a042cc4b25812242b2591c199032e0cea54ecb8317fe083c5e04873809e3bd2013c18d10e500165928a9d0ada009c002835305b61ecc6058ba116f20a1c0178bb8800b2c9454e8027000a2cd416882a3054e2cb45a58bed17062f5c106803516462f025a5c28717ad2cb627e84eb02b12c8e0ca84fd09d602445a58b2d03a201640ac4221964608825a5c1cd0b0e080a59ac5370a6a15b42b7833706760c0c5d74a9d800a14dc29a82d9007e0b3c0d88337067615fc04882570405009e00289ab164a0acc27c856d0a5213ac5a587b50f662e2c35283530016009c8848035008200f45a886cd0eda1b4420382e9054607442e38a9d180e069c3f58867171e2cd45fd821318352cd659a85f4971f2fdc1098c16966b0f641e78b34953b2e745c98b63171e2e4425f83cf15392c9600284f909f615b45928011002600d401f803d169226ac5a587b50f660d4c5a8863d0d861b343b686490bca423c1744b51984230ac5a84b4b98162f2c5d0821318512cf608480a8964b2c945a58b8b167a2f8c6148bcb97960b6416d8ba1005e2de25f1c347069226fa59ecb25167a2e2e2b687b50f660d4c6018be317163084615c21704262e5a5c5c353000a193c1c58b8b040e3be45e34be3980600145f68b8316a208343278ef917812d2e592856d050e2d2c3da87b306a62fb46018b510d9a2a6a5a5c00518752cf61a98c2a964b00142b689ab164a0d4c3d98c3a964b00144d582b30a6e14d4299856d0a5230ac3da87b30ea62b046018a9b167a1b34369834f0f12208c16987070f8a0cec5a58091164a45745f14c03859e0b7c1708c3096971a9454d8b8316961b346018bff0c123cd261dcbbd181607540ed81dd17422d045d88c4e9863001429a85290f120ba432481b0985f081c5c54c2d802202c2615cc290716302a610cc1f17da08545c54c15807e37b2606c57f03612d4629a852917fe1e2410c8b50980f166c2d785ad0b5230f462a80411e392fce2db803f03612fbe5d08be7040e302a5f4cba118ae08546054be3887a02c25efc17f15112f5e2b78f6b17a726440c189ce979f0c0c2ec81cc85431b7c1504bcb85660b6416d82cd05ba2e845bc8c1318ba1b7c08785ad05421dac0d34bb985660b6c16682dd16f2304c62e810f0dbe16b40d487e110220a825dbcf41037524a62d98600924f24a44938f909767144c6e24bb18b6e2eb25d7c25707052eb601c81b0975701bc5d3c7cf0fd12e962c3866096771f4c05e4b2396462cec0f08b929647078c5914b7b8bb22daa5bac5df03a12dae3668f3896af0fec0424b4b8d8e0932596c58b038e0092110cb83165a07945fd40058a6e14d41a8822103ea0cec16982cf05a208b48c480050ada13f4275815916ae1ecc2bb8b4b16d6313c0f18ba096d7466c5ac826f16cf17640e84b5b83a209ba5acc05900aa09ba5abc5350ada14a45a2c78523261e22599c7e11dce3d4a530c5d9113701640e845718c1e07ca110c3510a6e14d411082cf043e0cea110c313000a08842b88b3d0ada15bc44d81d507060e145d6489b800a08842b88b3d070a226a2b8c571039a072c2ec805914c22e4c591c1e7164529860f181e1166515c61818b44844308840028205056614d42b6852918161ed43d986a50ca21e245ff82e105c629845c18b6b1806)) (q (ReplayFast.packedGroup 6 0x100287cc17f030601d428b813513720a1c13d89cf21f2278282cc51320b148ce1898074a243058c8905231885e418a606c03f0122087c6068202a45b01dc8b05229823e3e5451b51898ebe0ddc7c282d305ba45fe1008332a1f30ddc88b917f21f1445e1bb91168f4b1c941be87a4a2ff0b4c7ae511786a2445a44bc897231245fc4ba520b86ee43e284cc50d213143e61a890daa0d34424055505d88d24172800cf5723f101d603a90689f2b154c7ca407580ea410a28dc183148901d603a86f702fe060c28d8b172002232c43a872d0bce2bdc289850d146e288450983a1010643e228dc18302fe146c523500186ce400228dd069030605fc28d8a44a2fb11cc35e451b8a362bda7bec4f30a89146e905851b22fa1bdc0c1817f146e2814286835f1fde3df405289cea417060c0bf80751441146e57b807502fe060c510851b094a45f437b8a0506be02944e78f7d1fde1cb428985e724593df61a288b5105e0e3413b8f7d13c1146e8be851b0dee1edc387818302fe2814520835f1cea38c41bb8e6b8506278228dcaf700ea05fc0c18a210f6e45f428b83450dee060c0bf8569140a290438c835f0276146c73591fd0ff539ae45588b51d4220bc3ac9229071a278435b83771cd5146e2ad84670932128c5168a130a2617ac1db83db20f22304290851b231545f637b818302fe45f4387920aa45f3fb4396517d8dee45f2916ca13074248ae0418402a2fb060c3c6917ca4530d8c141838ca44f3cac2a252258b3218fc911c4110402189a83ac70f0a7e14bc83a83a90b7210f2910c8250fd5487e2a690b18a2242c2907cc61241e1eda90ec68b23f1486e37d872c8f8f1af43e3844c83871c940e1521983fe0cf203ac07520d305fc0c189f2a08b18d4834875c80eb410c2ab86f7068a411403a817f0306291a90ac4a70db901d60c19043068a155c37b904500ea0c548bec17f0a2e05ac57e856d096a0dcc3928c61028641c43af87b7229a1fec90a89e10d8e46bc1b1827b1a9e381c3f881d91b39443e4d68291129d410e0c1917c9efb443c3af43db8bd6144c43a83db09c23df203ac183208601d40bf92190dea05fc5098f930ff5486650c89f90df63e4c4df5217872e100a03ac075208705fc51b40758e1e45f40bf89f302fe05ac82183450dea1544286851915fa2814041871900ea43ac253862f1481410e821817f0dea4856523920b93721d341b987250f4a482c4f0517d82fe291288bc1f5222d3fc62358ff0912b1a24906467b87324852316c34522f918ae315862d112a19ea90ac50d0aa21302909c1412389401e3939006a423087c8d8520f8f661b2c906c72506e641c2395c5130e55482e1b1827b1c19482638c90eaa40f0a1c7f35205850e25ca3aec55706921d7271cce391a3e0aec6bc52038e0a1c042cc52019f4e094a422c845083d47fe3468460a3c308b4314842290833bb48f083ae8e57130442b8ebf108222ac39551fd8bda1cb28fdc74d14ea0ce4845c62508312c5e1b3901695d70ddc8454ae1962e2b845754a5f8726297a8f0c5bb0459411e3a191e08e67009c08843db90ea20fc399904707b547e6392837d0f5547de34686d6a3eb081c6ba51f38b6217ea8f8c36706be2bca3adc6f50eb547be54b827713553e6e38287011ead1e963d28f9b0f5547b63818f5ca3d71c943af51e98e06195c3c451e78f5a31828f2c7030c921e2275bc49d1d6d478e2f5847f0d7943763a087ad21b947863c387850dfe3a9283bc57d20ed2c5e57086fb162d477e2f081d0a37b15f48de51dd8b16165439491749863162c1c98591072a30c28edc5850b1a17f28ecc50d2081475e04691d580aa038a828c04720a132c6658881a9e5b15fc79651d385be474602181b2a39f0fec30151cd811a038a8e5c7270e423a927e7c47f1f9d4726370870d0afa1ca28e3c1cb039a018c2f04e2b9cc638ac1098d8ea38b0efc69748198b0220628e1c2131b21470679990289e470fbc79141c383860c42168c11705a20ac27cac50d1f2946fe2298544a327151430e9192a37b161c32e51bb8eae3a328dcc0411e2913ae2758544a36f16e42dd84d8a36b102c2358675229e1e5a8d9c46b225906d62de81b4a3630244056505b818e416a0fdc1fb067146be2e081b2a0031c5c80051ad9ba6370c1098d48a3570f0c23251a98d1a034c23051a78ad60eec69751a583ea09b27c9c5f10aa20e647c940df81be0092210c84308413b06288854b0df63b028d1c6410b31468639b8fdaa33f16ec86544178776105a760c47d07323b042b1519d86660bf413651938d2e106253ac56d0e9a29d419c4ae18dea1bdc57050f58afe43d28c7c6fb098946364638158a3170d1437b875aa313225c14589aa9f9f3f3c398517f85260a344d550698a3e41a28bec6f70c5e1d62316c62d0c5621826decd571db636f2628cbfd18861abc6285175872612dc282501ba2b611ac5074c79a03617c463c516d8ada12d42ae87411d3d45ae4728183121d458604d80a10049402628b812d2011456e234847d14594566485818311c53e4e2868f9295fb2bdc57e5149a292389c3678e2ca2931b4c3688e20a2730f0c2544c3d8196070c61e5121854e43ca887c7250629379627484f702b1351e6a38dc19b8208541038de49b8338ac1078dc0a20315fc2c38600a1e704f408e50d59c26) (ReplayFast.packedGroup 6 0x128421e42ab855643ca7eec0d31f9712647dcc40f08c13ed632d87889f3b1bec7f74f938a92463a7bbc54909813dce145829113553ac62b58f9c87570eac26940df8ad6103c24b915f1d62192c31f8c2a81b3036406f4f4d838a09ca794c83311013c9e14a806b19293aee207849520d530f62b5915f185716647638f7687830f044494c078776423a45ac5f70805228e37d8fb51d7e22ac396482189ee05047b947fb84fe3ee23e3c3c10a091f0686185fc8d770114200462b8df63d122b4c54b2369155e795902d004914962f68fd68a4304f40958158899f1d043d68f2889673a7c05844418dde42121decf5d09b2145477643b98b763c520e4c37706aa436a0e1c4a5016105be41287f482b717ac7f5413b89a640447ae40c58ff605fc06240eb86de3aea062c1c3018a0f24075860303061ed44538a4081d7070c06285f10a2615a40ad81c90306291c85783690e62149429088a901d63ccc3cb8669140a04ec83c816f076a0edc05a8893145907260c191f082b7155c0e180c50be2144c0b58183148e1c5c1b38731115222d4799882f0f2e19a48b5915907720e340ad8205062648ca0adc33f139e0c4c0ad80a51441056e328874713e6056c3c481430792106c63f8a37096a145c8a691e50dfe46bc808822d09a6026c0fe812d1f2216640128727078a07245a48504877309ec14389e1139e0dbc1aa81f523390da638b8fdc838705fc2ab80c503060da41dc83150306070c52083c90c061d042f883730e4a1eac703866903060d8c0b689e10d2e0ef451643b98aae060c062836903860ee21b4c5f10a26479c7e48a0513c21c647eb8f2706d10ee62ab890d121229043c685f10a2615a47bf8a3709660c4c502813b0e323f5c83c88a911620ed41db83b9103a228451683690c56278451084991e990ef61db84730f8d056e2ae855f146e288437d8f92818b48dc0c1815b02fe020c28c83bd1f8a047c2ab8a4713e61c5c1b380c5146e143437d8907208222a428f91c0818b26e4617874709a215747e781b3018a278413d84cf08820c52267ca470e2e29043da866d0bda1e5c46588cd10ea22848fe86bb0dde4152220c90b094e1464041814302b215747e79009096a1d1c7e6808d004a297c02f8401080e2d241d084cf1d963f0c8e583550f110316268855d1f9e06cc041900913e626e46178315121630f41b780251e56031475c8fcb139e1ed40ce8d78877b155c7bf83bd02fe020c28c8313215e15a452389b9146e28144f084b30a1a04ec4518821103a207c3e088a911960ed47eb8a8b0bce11021dec31323e2155c7bf817f088a0c4c8578c2f1216291c4dc8a37140a143409d83bd148217b47eb88a901d63ccc81487970a4a19a4335816f145a02d475b43bd8106129c7e583bd018a032c7ea8fc2888b04ac89043bd81063f2c06584a7014a4584050812b180d056e0bf8183246e155c0ad8557077a0c520adc3bd140a14640418f7f06a628dc259850d0ff61c6409d856902b627841b48821103a1f0445483b51fae179c2f68441880e129c520415b86be1c6409d87470ad23f241bb8a410bda3f5c83c88a9116203ac40e88a105ee0a6c19b815b0a8205bc05a9027145a11042229216877b1464041874702860c4c8f383bd02b230ac899523b83ea09aa7e7c519221130ae39284bb022a045c7fc8fce877b050c1b98725247241c428c8c2b23ce15b43a384b509a2157469791c5229a3fe41de8f2b0c3a3f3c156859888af050c3928373247241c42b68747096a157428b8c2b0a0a3cac2ee83c708ae151291cc199032a0c4291bc17f0306284a91ac64f094a1b62829c6ff20a548ce4f98341139d48be0ed81f0a4530a4c2f6922e8387290414989b8829b05340e152178bda0a4c35e51e387763d3261ec14d187946260cc8197066543e68a18f14a1d71bfc8004f9f8e0e3e7a847c0d30d1a224a821d0f71e553f3e392837320e20c44766833c9f4709c4562c05f03a10da609d836915892e362dd85b91eb12c5e37b8fee8fb331f41718f5a8f7312645c6475d8cde094a317d217098518ae2f68f930c5e0edc8f186f10c551c2602a80248aaf410c03acaf70aae2c5c4648ebf030605fc03a816b22d64564384813524511c2658b88cb10ea23247508ebf13720c4c502905914261464041908902b204f43848a2118fa28dc2a9908e8e131cdc3ae9161139d18be2898fce8aaf48cc0c1817f00ea0acc2b4816b15fa45ac8ac8a0512122434523871906be04ec2ab8a37096614342a986f5214a32747f7811f006222a440e885d13720be417b80530372043c4f0812522421d7c3ec90650f72021c7c8455782fe060c2ab8a2102760d7c38c816b22b245ac03a8517026a31f44dc8f5f14261c2482c88a9103a0be40dc918913c1155e09d835f0e3205fc0b58afd0306155c51b850d0dea3e8c8528fef1426047c4548083103a26e483282f90ebe06e44f045578aae04ec1af871902fe05ac8ac916b15fa060c03a8517026a26e4317838d0692273c89090eb103a22a482c8a1321124582875c2f905ee06e414d920b13c118be0bf818300ea05ac57e89b9026a04ec1af8719104e20ac40e887505f241640dc8a1313c2020c832875e8aaf155c38c817f02d62bf40c1838b21f228dc28686f51f46429464e90eb1426047c1cb862f0a32020c52084ed094e)))) (q (q (q (ReplayFast.packedGroup 6 0x4b2e0689288a5932334425905ca4fb1a7c71746a19f420584906874d0d422f0493e8358a58f150421e4acb826a135a2b3c6fb0e32159a4eac9d5030e2b2a962c13f210d482628686f524114b0e38e8796a583447c867523d9e2648f295fc3fb0961213e427833ca13b157c84e42d78dca0b5a76bced704e14af60468e98a39700b48e546278cfa189a123cd9b19a2091c6d952bb86062d5295cc1531e5e101295bc155029e141295ac1cd16aa1c8c76e52b38b121802958c5b10d82197a957c31b063a3c623efc247009e1f7c05d87d70fe54ab62178f229e9301047a452ab8b6a40fa954c5050616477a953c5cb0bea460c3ef52a590ca19e2951c5171eb11fe601887f8a30b07642e5804f23090a8608782a0a0ff22143e78070960300ec83e4a299452061c580439d8b5e0e7481cd07f031537b66f6854320714a8680c8504a5070edc23a844ca3e347c45e34fdb8a464a0a224c51108e23f6c2248847109621a446685630a3e40a27edc5110e2e148c28e8fda8f271bd438b8792988f1aac35a8c46a53f2fac3ab8c04a3ab015401a91d4a05f455c33a8869108e3ccc8178c66a4ff157c32d927ea53b3e0c767529b82c21512577c55d0a89281e503818715dd4a661b285688c3f187c20c512789fe10023e0c42f224d17062db87c085cf170417351cb8b42472a94bc1610e9a0de419c52958e2e1e5a949c5f10e2e32ba863c3650cea1c5c86352918ab60e8421e42499cce374c1248daaa51f0e0407087ab0a7e150c232850102f9464e38b8be29f1b154c37a8f8c80eb1d4c03a4be38df64762546c199032e0cf2540c13f02e9025e04b80e694ff2a0454686fd14fd2a0637b86fb15012c767038e0b0d4e382258ac56d17c522e60a088b895d306540cb826e95c32b8458e8ae90dfa2c52410c13d10411e662b687992325241e38b8906a37f05c48df528d891a17ac70c51bb8baa3b2c3014edba376435c76d8db2a37735346b7820b1a713a468dd8e90a10300cc840839a99631d0465841fb804a3cac0fd50a18c92428233fc67f20d541ee03b808302a241ea3f8d1c706121fc273bce771b0a169c6bd4e778b5e16a473b528b847a19e2944c13f20294a1e4238f331d9e13843c85285806e04da61acc35238e36b275cc1611d712cde59b85431bd94a0e270844ea03f407c2cc4eb986ea3ae28c8c1f52321261603281ce92b726140c3895aa50312e428251f1a3e221a293fc74706aa1e1a93ec2a3067949ee3258598918f231c09d51b7813e029c0124f25a4661c948bc831090f73c9443d44d9a36e13647ae84390a2a40fa93cc79f04d21a7a93bc2590bb23c2a93ac5b50761498e20e83d1073538d630185b302320b4c37285fd218614543884d65840a1982687c4f10612343a6afc5b52371346e41286789a2b1764687c89103a2018c2824cf387ea498a58fcb1f034d33b62e681d510e533ae0548b07811e05d2161ca85030e269215ccaf7160e2bf215bc015001a021215ac2b71c6a343c16182b51a290ade15c82b71ae60afc6af42b7856e0b146b242b999d633b415c8cf29a1f38d468782bd1a3538d616382c1057638d2939c6ab053d49c6354829ea4df1b8437482e8a4db0c2c530526b8b5a0b1c01781a6974f00b45d3806ea4d302247a980bd0fae1ffa933c7f5100206fc00381f2a4cb449c8928400a4c716d4300525f8a32297c012807b08012ad692f8ab4a25f034424f912ea4c301543d3525f830e26f292ec141019205d27e7c0830a32156c1d08c7d09463f3c200812d013a297a92dc10f024949660eb81e11b45495e92b925919ea0adc6b3525985820ad468b52579aea347415d8e36a4ab32a41eb8e529d3b16fc81f42d785ae3a72929c6af0d6a3a4a928c00b002e04dc84451bda37a3ce22a7c5490a96153c50f4ba7974e062a927c5e70e6132be2888caea49b3c0c90fc1b30b6e10128f7c6f7243d45968f7827b050e2afa81ac37902c240d475a8503178205f2777c5a107ae01cc8b2839a83df07bc77781bc9ce3230443a9098995b383c6d681dd03b607547388cad1af2492e01c92498b6e06ca8e8c4bb096a04da73fce7f1c4e1ab470f4e7f8d621abc73f518d8a2e04cc8c6512f827e32cc0ba810b02ba3e427ccc55d225e3e643c042e785ce4742923c59d0b960f6435985f4a2a31684013911b873620cc3f74149a23645440a4817c9f2f145c7cb51d5820602340128f7b23a930468da8c10a48b033c7d051f1908e3ccc8f8524383720952920c2e1235d48fe027823b037d2b7e25f82c715bd48f62f0907a92f312544bc523786ca425a919c7250f5547c6226844b09c240ba8f2c50102e93f763468fdc8f471d343d151e38b6641dc30051cb87ae0e6a89bc08903dd44463128202a183142486042ab82c60aaa7bbc5091eed3e3e0818f8ea11314648444f3b8d8e3cea79ac15d1e6942de25a9136828b051488845678a1a42da1b6c56706d9436e36d842d0da932662088626987b1d5c64c40df881e1d1c591864f092e436c06f87890b7e30f28e0c37720e146d625d84b90561463e279845ea243103c8d550db8ea219fc7bec56b081e125c7be900e9f2714447c950af8e4a0df491c90009eeb0dbc7a68f74a0f312748f14417893a105a820c5f92081415601f9210a08317dc2cc502d8e061e22813ce631ba2082c6ff4feb8c9e) (ReplayFast.packedGroup 6 0x78493187e90f9e12d42e98abb210606540088ba3009a01bc1e483d124ea2f3255dcb270bfe2f4401581e124c61fa43e7883717b2414c8eb8bcc8bff2c9c01581e124c61fa43e785ff168e2ace02580f300d917fe5938ab323f62f542ff86c907921e3e22a8105095d17fe5938ab323f62f541e4802b03c2498c3f08f0517ba48bc9418ba301e617645a385ff0f1e1aac5ec4ab3964e078401592630fd21f3c8ee8b470fc23c1408292bb17aa4ac4966878f15631b24871478f97aa119c593802b03c2498c3f08f050a7612d45ee922f17462f942ec805f16ce073c3698ab1060647e45598abd157615245e4878f195d4b3635290e317ba48bc3558ba317ca2dec5ec52b1834e081495852bb83c200ac93187e90f9e47745a387eb10ce1f8478285a316e22f748a88ba3009a172c013806f050a17d2958c41b085e1d2c5e652859a4e2f72941c02b03c2498c3f1880b0fc23c140d38205245e2e8c2ec85ff17b21aac14c822f04863c2c5a345ff8b621b3c2ff522f847a48ba934c0ff03c24b32931c1a7040a3a6c0d085ad0b460acc5f0881117a947ee25a91faa46312d425d82db25093bbe1eb8eeea2f30dd419e4811897212d48bc41a7896a2efc93181a717c20b745f287710e1d069e5df9283042a2f640d381e303aa07845ea8ba3164e06542ec8a61167213ac841830304e1069e0d382b3058e1c245b241a7a46216b493181a70fc22044934870916ca0a845e18389062e2f22934c2cd05b649a45e15283977e4a0c4d5528f85b61c22941c1e303aa07845ea8ba3164e29841818389179149a61508b64a4c7498c5ea81e3178a084c4d55263978a084c9318ba303aa26aa931cbc5042614f429d89ab03c22c9c53083030671420e25c84b70b62420a918c4b500662e3c5e651fb87920f5c1ec8bcd24622f428eec04b01e601ba8ebc4b5008249d495683c917a2474607f80728e1300f48e844eb806a12dc25d808d0e11124627484ea866b0e6c19a849094ab173452a816f0cf146762be857f0d35038e00c801f01c53e2e2858f8a88b315ac27984590a8945e62d98710865b1efc446432b865a0caa768c7211da124c61e7874a8cf71bd433d48f19262061c4785151811a041422a805f25b5343e2818d0ea28f093c9344eef805a45426d7c02d1ddd037e2af80de993b154c64e474b806636ba313c74b0c4d0e76019839ca0a7169c931439f8b5e0e7a4a1c20b12851fe613292ba85430afc15047c18c2a4ac23a7c1050f8119fe08191d6882b105433f45ab8b561fe21bec74f20a505361be814c986330c4011508b8072490260ac2291829026604c908aa22302648884c039806008a610cc2100453dd612c8f0b0b0e45da574cae91ee9442e29691fa81bf308406f50ed86de467264ec50d193929d60b28a749f3b14347ce4feb8abe3faa829c72120a50e7e019839e9f073e0c9414ffd8d7a451c5e34ecf827e45348834e97806a41ca59ec03501222cf26d7c5af21da062a021c04305be06b25dbc00700062edc74d4d2d80822e3c21c910b20f9349e133917899eb16a474d4943846a02242b8493b8642187249cc2bb057e36521d5c55b075524d649a89391aa607746c1493983b2075470c49359b5e367c0f18d2c9267349c67a49198b5245ca48ac51901020562482c2c71c61240e53e8a870dea2a1247dc5811ff9164634b928e8047008c0b5817f22d5141e06282b880471644767813f004615bc48a8903072a12dc4a38717196e4b147d691dd12620d6c28385170a324bcc33a893b126623343c9884b1286417449a4591990e3b3a011cecf0046321c2b7813f0a2e32dc8ee4023a5ce321c48a8903002616442ca8023003e162c2c1801911f61ecc3858939030e246448286f525e208bc33a86a31d2d4bc627892f0a5e719d41b2879691f70e5425b8c4b25ce321c49c88fb122a1c5c481929909e2061c978d08711e14b9e643856f196e4b9a81dc37902c240ec3af5287a50e3d8a977d037250f140c7c04ecf91ca061c4924e7186ca3e32445c6f50e2e39c44454935989624d226ec46b0a9613742708563209e3b3a8a7c0b525113f4603485e71fa11e462a5840b229e4a1c3c8886909ba158a48ac915030e24fa976c4bf1a3136fe438912a9a8b373c6df82131a8934fe6e48db9042634fa975c18512b54ba628c8b14a5cf04fc8ee52e5819e2a02971cdd31c02082c73248fb830e23ea970c4b70726145c58a52df8a2e157426952dd8942194c94846f38de6299a96dc26701cd4b66149838c9273061c48e49039272061c48152d78a2e134a565c51715954b5629d85350a094b4e30d9176983714c460d52d189f613d431283250a894b3e2ae8f58a34719348d14825904a2002172c04305ca06b2966c3d900e547c621780aa98bf32344e2c0f518bd136e63681db1a5513062af8eb0889b275c226836106ca271492289c2889b13044e78cb7138a40144e18a8b0cda23344259289016a03444e58477089a112c26d85230a3a42ea2b4c4770cd647c2260c56913aa273c4e884c10e5f32dc18a44c193ae274c327855f20ae1c1c4e685490dde1c5c28884a511d623b47ec89c306260b8c39790b1138a26ac7ef88ab116206e413d89c71d7e1fdc2f884c107a207aa2b4c9d30ad232dc4e24f6182ea15047b045698e32273c4eb89c9200a270c1b585691396)) (q (ReplayFast.packedGroup 6 0x19d43358ad6a5f714fc2a083369f0719d405c8f82a5f31cdc1b447af8d4a1eba06ad0f101aa05ea97bc4a51fb149ee31f927aa5eb083c716511386aa444a978ccab15154b9e5928d42a5b70a8c3a68f24a5673b4c1164fd5813a3f5257fc50102f5287e50f818715fd3c2e1318f0aa5370264195503986160c2491e4459864e0c9404c8544812f0184279854508b2025a1cfd039073d46d62bc81f28dd715bc15891b50dd64a6a1e0c685078149a601f9248a3eb0a7469a89aaa3cb00d4085489196aa224444950f7a1ee103c86b51ad81a2127c23088930a82479283dd2b122653b6e298833a9bdf38c46ca81e1197d36f638c8cae918f145c0a988c69a7f34fc6f7820d1b7937be76d8d6a973b1b843944b9b82ae41ea5c3c0910fc92e161638dee96c32d845c282bf17352d8e5c38b63057e2e72873c581256534b66968402a1af002c00a80b0a15301342e590e69baf32341068c829b9f373c1218ccc9b5b0cec2a092691e5536663a3833a8cf30e549344239847236b41198d98847308c411c8dd68ae715cc2ba86789db734fc1048d529b7b37241038df69a8746b46a191f51c01350e85482091ab911761c9839508ba008a69acedb1b7a34d410482171a8534d66ab82111a6936f676d90d7043236f2942c6870bee1b6a937c09125090aa63a382a90e0249bc3764f8b8aa23e2a966d2bb0db14b0636c85d30db949a61c9926900454aee3468023169530b63289114803b007461652b18036003c05851fba3f633a2942c0350161365e11d8d9695df12d4577528383c2389a93ccdc3042a379a93acd491b223572934c49f08bd498e00b800b026d496e06a91049b6b145c7ac4d3b9a7636d2675c0351d2e33aa918c5110ac5457e207915e9eb3157479092c1259d3c6e9608f589b23081c1058d909b6b36d46a7411b801e046c78d51fb99ce082c6784e09a18618026eac01b001e02a26dace09041e36d26d8c00d1b6134ee69d8d77040e375269dc20b1a7533f61078d0899cf33f467c821519cd47b62db85fc8d2b1a5439191c0a3af37b4693817a8e931d2437087aaa2f7178459c51138e8e3ed62af8fb4954f2a9c4ba848312dd2a9e2478485154d42c638b85112162147c88950bb86c242ea851c74d0679420e101911102ca151282fc11506a604da74dce9f0fc925360c381891299300e2ae91ec97cb09ec1c640db82960dec06d4be184c2015422a81070bc50a7e353829e90ef1a9c43b45e3812a039a0f8c06d0bc607c25eec5a303ca3a6a5d2c57d17492f662b6856b0d3d0c1618285048d23008c34e86910d312f5610580f3046a250c851829897a3449465442c982420b225a9cb5318f511960a1923d0621038e1c980231806038c3448464979b16d42d98f5897932f244f98995830626525e4c18702fe29b25e2c995030e29b2542c17f15092f0e03a89a096a72d4c6d24bbf9f220562542c18715092e8e6cd82511bf9146e28d89a696fb06244b14b6583be37e25a9c1e51a552d1e1ba80da911f08f44474b2784860a6257bc757189109060ee8240957b18542dc876d0cbd25a622a86cb24f1259e1818263169d223e2e681bc8e2308dc5a941a7906e223c44291690be900460088b7d1e1a069a25bc53d096d069e29e81a700222df425bc53b22f5069e29e853b097212ec19c833b05f60ac20bec4b509e613a42028407085e4142094c4bf15c500460088abd16c900460948bd50b4600440d3853d096e12ec27b802f02fa2d1c0ba8bbf03c603d401a92630fc21fac782886704822e8c0ca8059004a458415b8967079205b45b88bc90ff22f72120c5cb247d05f64b4817d17c200440d3819b097212d457b82dd04821c4257bc22d086644924b4c9690252004427984e907fe00d4008810315bf01540424969802205f45f0802f096a00ec82f83c902522f542d18bbf03c6498c3f5896910ce2e8c5b89284886b00ec1dc417d82fa069c102802f02522f542d182c703521fa441b8011086a2f342d583cf02122f4221ac011034e12dc25d89691746065402c916082fb069c102802f02522f542d182c7035210d45e6817d174625a60948bd50b960764008803b0fd6219c3f08f05096a2efc91f8b4704820ec41e483f10bfe1ae45e842418b0a13aa0bec0110076065402c808507e22f440be80f7048105f625b84bb002200ec0ca8059004a069c25a84eb013e3c542be801100b214f427b81d1060605f41898af712d117fe2d181d90b9617d221ac1a7040a00bc0948bd50b460b1c0d487e9106e10d400841298022069c10284b522ba2f3401985af0bfe2af45b2812910222f8416381a90fd220dc21ac4350b56106c1e482b721c1204616e8810957b054c0084129978a004425a915d179a16bc01981a7040a0b040d487e70fba059c92d8129178612fc5f082d3102117fe00881a7014a04245df8bd10bfe08ac1c58bc4957712fc21a85ab08fa28da2ffc011096a45745e685af0066069c102819b17b208b420e923116ca17fc15982dd03522f843f48837086917fe00884b522ba2f344088adf17c109062758b4680232efc593802b034e08140f092630fc21fac3f18f0510ce202c2ff8bd101fe00445ee86b1245e0a645d1822f04822f245e78bd50b460f645b84011964e17fc5e8802b03c2498c3f487cf002249a45ea4011964e17fc5e880ff0056) (ReplayFast.packedGroup 6 0x956397835102d224f4313872f02d24a2405a9197030a25144138be5124e2adc4458aae82d3189c0c2897f0e5e25dc1a888dd11b211148cb82b30e2e04fc39d89730372405405a8b4f1fd20d2c0b4816713163dfc4ad850d23b21bc437c8255246e21e44c3425583721c5c46588cd10ea207c4038fd7022209542f487c30ce215ea43cc9771316194435288db11ba237c46c8717027e4a5497986710ce6260443c8b0f111a04c431b8cf6928b211c7998fdb202e2c2c965898a854b04ac1528f7a88d305845a342cba58a061c1658acc82df06fc0b786768597321c4c692cb161a251c4a2816124ba04fc659862715720b2c2228025229a04c45898fdf0aaa2bec2348fd514510b2e4c68cb725122d3c6438ab90c4e0d1c5738add033a0b2c589498d830a321c4c650b784ee0a2c4be483d815e156c85b44698a1a17c41cc84691079249e28b813f026a05647ef8cb3124e05747c78174a0471bd49124fb7859a3dea5e6c4b5238a44e42824acd830a061c09f8c87202a2b344a28947131a0324397844522c10b262aa86270a1a0b2258bd0c30eb32f342fe473ba1ba4a2c4be4739905621d44148ea1104e207437b918b162e1d64396873b0e72144c7db859d0b96408a945c28104f625ca916c4a50c9e1b5a164c6fb0591086e319821a94d348b40854a5b8696189c4458a6914b60d94935c27b1fce405a52cc52514b24b627f6cfed20b1491e1ad8faca44b3fb47f74be38aaa04845f14ead8bda0a4c7565223850648dc1b28fe6a41317ac7135201850648dc3369200a3e3429c19c479188d61e4283fc62320fd46fe02091f0a30b17349454ff98a823fe26d0c45d1b413f6616c8fd8a2fb1d4491142a986a60aa2869c57d21a50a7e2ce829e9117222c313424f8d5a093a3c9c50d0f25343e27b8d0ea2b3077c923510ba60e456216cc39305b1116e130845aa1231d349854b8784462e1a5eec02b17b93a5e0818e96957b1b0c55e5053805a414a1d5c517075530de02092ac8cfb1a0c33e86890046166261acc371869155e8c48556a0ff4b4410150698aa64822017c02f20fd40960aa92b8904313f4410501f8ad646fa7fcc53922150ece38483b28fbf02243ef4b318b464612127c24f166121de2e4887685bb0b747cb4fa394be101a7a6ce9f20d132ae95d8f4d19552d2e7638b4b2449110643a84409c1b19d496492f29be70a9c7bd45fb979a17ea6f5c12d055503560a1837b01a9353e32784a116364a42682cf7b0b052efe2ec8b488f8f15ac39387c694eb156c28b84b50ada1d341b9920d18c21c9453a8f7d231219f434186c3055a080c2cc833907524b1a20ac49b082a13442cc4b1b882631f41d084a1025a497a2cac40b1635160e09f8cb3177d0b662c1859521210a866f98d9d05ba0b6416682db037238346a78deb1a0a0a843b5926a9efb050c3f8831098071d042ae8c0321d63d72579c4b50a2e2c5439281431ff2115e1e1845695bb04fc8a68cb3030e05846438fad24ba251456e894715ce2ae4579802504f60d0c0968f7d1ef523161ae88c49efb0c5c6cd4ed786aa07d497e4caba5763b5a5a2c1f51f452c6e2349024875704cc1d54b098cde45f2351c25b0d4503861ba80e115fe117a546c16106ea2a345a34af19ece3d5a22dc06108b6178a572cec7203d2b6e33a92c922c5137633a84dd25312a1609690f29313117c011493f832a065c13547a39dee197a32cc0232205189e0c38a850cb22b943d18b1b127e0d941a18185196e262457892cb0e3a2c2497988d1105e189a564c55f1ef924fe0c38adb258a2a1232cc1870cb1150e2988543168924f63a3816116464b2c011930c8cb319645428cab068e2b2449e893f261932ae1898caaa35b19a48d64cab830e06144c48a85261e2bc41b0871d258a4b2c9888adb19562c22988d2c50c4e2b6a987c7a3030e2c6a986c44502c24bc692e9160a5b7032c8b0525b8cea29e2905c36506ce29aa8d2c36106ce29ba8cbc36506c22b3a848d2bb072a4244011497b86ca0d844bd50dd85220a0454b4af395e62ae40dc8adc9fb70d9433a92f31fb6458a850c38d195732ac9794f4f86ca0a0c7a75037830a25f27a7d2f10719261628285e11309306e3eb80ba918b231476c47a3990e2a1232cc1851311189e5f28ab486af19648cb40e39b8a0d5c3a080e321ba1944850852d18363d3c31387a29b8b1c046e24fa39f464692350c37f0e4a052c91c82a324b6482c3504eb5a06e3ad43918ec8a4b7052c96d8fa08b230e042c890f10046496a2c8c3810b22038498652b38e4a0dfc3d4511d8ba6447477e47a98f524acc3d54f6599a23d946d94eb586f23ad25d1cba319a14c36281817aa6170de40b0833ca61313dc74f5307830e05fc4904c1b98362c8a982c42508621512981d26904594bf677f822c81c70e540714f578d2e008c7ab52eb8a7a05d27e5c0d11f951ee606887b8a32319bc6334b118e9a29ac5368a6506ee4642587c15f01ba0092313cf8503fa189a569cad3030e2c3a56ac18716212b4e0c392eb25fa2b54141817f14fa4a2464380d10f6a1a7c5698e2ea6031c5c91b52ff8192019a97ec17f030e4b1453e52b38e821eda8d4c37921f9448e78280268ff717b43fd4b19a5663aca581d12304592b66046810a95af127c8d44ad395b22b5c581866d15a52b6656c8b1895af))) (q (q (ReplayFast.packedGroup 6 0xf6c07d8bd087b738044ae80f519c50e0e92a8e5e869b0d34335866d13bd0be607c80ff05f10da64cd89990732267a1a6ca4d13d219bc51a434b98f2285a1a3c9a10687061452142f997a2338a179c79312c10b268fd8ce7040e33f213fc2052061086e0ed8d3283d3081405741c99e423c6a0e1c499081e410c7584187822e44ca0c2c16b0a0d05fe25a8f4c82d33b1c8f8416784fe490a0b2c67508de02e484d41118e0643aa071c1d51ae901f60c3817f02ce0c4c0b3862702d22974071807d0e2e1e34536834317c629f40c281110aba145c25a8a6d028629746f5816515061ed414985ed038629947ac819d1b1a2e8458b41c386aa38020b2c7470aba145c25a8a6d14ba2494490816514ca3d64143819d170635746a68771259e3d74022815322063a7c0e1810a830b189c3c68a870f66156439b834d0dee462c28988bb118229c47998875202647f439686691506179c0c28fc712d5059e313816914ba038c11789251242248c48f807d0e2e1e348d28a6f062a072419f834b068e2a1c5328f7f088a07d453e850d0aaa0ae496d81e915061ed414985ed114e370c66b816706d2206c89b91d90e7e1cf42e388010df221f20f4c1f50e8e1e340f441c98c4e038c0b4807d039206144b58f7f14fa143452c8a83056608bc491891f0e2e1e341a9821b14ca0a1c1c69225104e20ac37c86f1103a3ccc43a8f09252a41647eb873f0b9229c4430887d01061fbc40b87331919086e3a3835303ea07a661682cf05c2150c19d41c98c4e05a4492892100fa2a1c2ac8ec51db20ae43778903119623447cb813510ea20bc2ad905925b229c454180831fc242248049160822305a415c40e382d2297407183db02d201f49058a6b02222a1c31380e302862494490871706862f8c5f2922314fa209c4158a83096a145c1be8f3310ea4bcc3a28a7914e21f1c20a41118c4e0d2c93540e382d201f407183151efe189c9058a6b14de297453e850d03522a0c13d878d07060614088896a83531c5c84b8f870a4904465358a6f14ba06e46ce8b55169e224492d8e0a81c705a45358a6f14ba06e403e878d0706482c54387b314b6145c61a407d82fe01f41a1834b030a05a44b58a8714da3dfc189862715120d2c543834314da0d1c53280e3150629f42868a6f1b8a0cfc52e82930a4a17b445888a102221a540e481f5222e0be458c411194ba189c2868a8906962a1c1a18a6d068e29940718a8314de149445887f711563afc454881d0bda0a4c38c8555123e29ac1ae81b902ce0bcc0f581e9098a130c36f802d0b5a06a43b5811081c71eb47e480e280fb05fc03e41658ca23b5c165407d82ca01f40c281690c4e2a244b58741043648745418a5d0bda0b2453e88a307b70c4c53642c994ba1d0490e8a8323f21a5c53c8669124a248425a85170aba300c58a812d02660b24538916d14bd0b2623983db113e485a10dc31302d229ac52e862714da479c54185ed114629f40a185170e4a15b425a8985162a15742f68373241a0c442ee8759229a2bcc34e8ec91276372c72382451b4905960bf816483ff371434a855f1d4e415c7cd917d240505960b48a5d0c4e01f418a8f7f14fa14341598a89030a25ac0ff822f14de1d04492892106ee1a546e2816506a619c42f68525115622c440188a105920be47f290570672157c0f68a7704362c4217cc925124218a475386bf14ee11fc2368a7120f229e2164c35305a645fc90141ff8c4e05a418a8f7f14fa14345378a6b06ba297413d81b914b22a0c3d692b506a6366a090cdf10576357203ec121062605fc03e41658d2a0ddc52e82c905261a2c541407d82d206144b58a8905f204843af850309de11143a683770c4e05a45378719150e249449081ff14fa429408f815900fa05920ffc4450e9a0ddc09a914d02b205967c8807702ca07fc2ab82cd21450be6090831305f205fc0b4862d14d50be60bf812102d22a1c0b48a6f14d605a40c2896b14ba05a4313871906ba0e344158875213229f409a8517104e20740dc905905f229c409c8fae824306140908678859329745a2828714c904863a681210f4a0c52090c17f09be05a44b58a6b0c5a31843db816914da2a1c630920d241e189c37b892502421b0c7b583591bf618d46ff8a7714ea1c3a090c62702d229b454386f7124a2484392856d241e0dcc39c8a7d0e1e0b240908c050536342c0aa8f7c8e73050c25a85171bd61414534806122c1137e0b4862702fe29b44b58a8714d629bc2ac871917c629f426f862d84f6297226fc71906ba1bdc4908923123e0e3491288271052137c289881d1d4229c417c8fcf037229dc31687388cf305a45ef467195123f245414169830e05a22f4c55f0c9e427475d90610f110b2e1aa86511d6505a696282cb02d232dc8cb8347040a189c3c6813f02c20c5422285e919664b2c12a925d0ce224bc5678025026224548b28a971fda2b42338c2770e2e0e342bd882b15522bb449b887520b2009457c8131122917a681b90b7062a465c1a38627027e0e344138f33202e06144bf898b12e60d4c0dc8d9b169e40522bdc277214105a6165872f062605a212ac02301a219e461841698e5e06140b0844502d223c455f892f25e225f20b4cac102d24b2c011816124ba1cbc222835104aa15ec3a38b2322c115ee1a592cb0046058492e894122c1) (ReplayFast.packedGroup 6 0x394c9228303083a392c0b6899a878339947008e590d6e0f0436e89ba8783452c729841d13650926043912519c600d47008e6500b602bc05580910126374c116823504920f0472c82f90d6e255c4a7895f08d647fc4ac40879c02399402d8ca9095639ec01f8dd3010e15e472c86b70c26397c36e81e71375184e7328e0100b632a42558e7b1ba600fc04385790b6e1b140ed92491b560acc16791d31c6e347408780290c26338c4a187fd0fb60492309cd270c251b167328e0100b632a42558e7b1ba64b8c01f80870af2396435b80ef17aa338c3098d271b56013411886f105320f2440688090f9a3b9c03780030ae1184e7328e011cb21adc02d8e670db208dc51189e308d6034c517457981de0414671804b1286022411a87ff0fae060c05d40878156021c0468ce301e6012c4a182350ffe1f5c05d816b15f912ae6548e011cca35d401581e1042a24643f487cf095603bc30980ef0af20f240394613820a338c025806c895732a47328e011aea08540f089190fd6219c3f487cf106e00ac057822d012202ac0208e5320a639642558e670c26397c35a92550bfe47746d5915119c5184e3648ab10962338c1e491dc895732a410a81e112321f8c40587eb10ce1f8478285a90d5648bc33c8dab19c649dc72f92550ae902de1128dd3040a452c72980b71cfa399a05bcc2518521ac411b84ab07920fac1fe80b703aa36ac93681510a0902de85f874b0fc6121405b44ab806a0e740ea808500b236aa1ced0bf0fc23b9c7a98f8f19c502b66ba8e01006a18a423381090eaa397c0f18613236202b46e98d43010e02342558ce31cce08d436290490962198c8a183c90739184e08487551cbe078c2338629040a08946e984ab1cce1b1487184b119c60f241f8823501120e7672990bf073a1d2c3f08549178e3b9c43581f31086184c21144ab8eaa397c2d181e309560f241f88b711ca622043f190be895708dc3aa8e5f0d5e078c2558b01087e394c7579221217d1d5636792be8e8b110c52a473b805a16848ee90e516e11b7e2d88e590ab2198482486191cce41ac35886de8e7335d42d18ca9009638040f0802b1ca649548ee8ba70f921f446a18f0510ce09045b886859b5631c4733466b9aea38042d886cf186e19848248e530c36399c2d78dd31a862ccc78e45598792078401586a50d82399c4d582251ba608dc8b78299000e461a1edc5a303c200ac3f487eb0f9e219c8ee8b7119c60f6c73345579aea168c6548e0103c200ac25886c51cce0db4729925516e221fc44088851e0a1f8c3e7818b23ba08146a18ce325a648bc6d5440d9aea38042d886cf081a0814335440d986e394c2d786cf09620f2423381e1005618a48b9839d0e961f843f48549178e3c1477387cf10d647744218ce308460f6c2068e670e2248bc6e98dab04b22c92262c30b0a0912b61cd80311a390f0601a8c25185204249088dd30782397c0ee8dab00b210860a8808507d20fe495443c18c1e04241fd8733096212ac7c780590d4a1b2421f8ce31b56399c4a18825230909261248e59006a48446e983c10dba2a9a1e0ce591c0239948a58e53154e107436c896f084211e4549868d1545092670080351cca04249088dd325c609241e483fb095a397c67186b5011203d42ac4249806a04249088dd31c02399425884ab087e0f0467182491286397c36a87fd0d0a1a343df8b39098909263528bb10e661b2410f80591cce09242ab4733806a04245ab46f19dda1afc729802d22ce414a36fcac308d62b1a256ce651cbe167470086b5007e023408280ad043e374c30786971b56454473386d516e2172411b84ad10fe10fc95246978462172c2fa886724cd19e60798b268af3380472c86bf23a115d63538b6c8ab345bc73384210532203440488831dce07cc2ba85790be9108611a82310ab2338a1edc6c521c5041e0838084878300e456f40eb8ba63fd203fc3671c95016e1ed890f1442242c700867900b603ac03c807f020626e479583c1182a35d40f181d51cbe36ac2fb85f90d8229845748b388783129c72c8e65242a10748a58e5281d7380465480eb137230540f08d7481d732a433c83db00b6129c72c8e011442399490a86d9083a26e472981e103b601041f983e31aea36ac9268e7b0ff20b3c199405b8cf2242c510890f07b6284c0758109020600d472c915b0782108483e8e53079e397c2d886c11d8e224c6d0805b256208948d182af1b59108672c8e650dba107434b40eb942619e465486bf1cb203ac3678e5f24aa0db62dd903e81d732a47008e6506da03ac4e792e3042a39ec6ba436d9cca28841ed8679142632a435f8e59093e28b42058e5f0daa49541eb8669207e3a7482e91431cd221245228755084103ae1ed80a1142619e435f8e59093e28b41db810519c638045108c2325561b247298e6707320f541218a3713c22bac0759003222a291c50289a106da145c5229241259d1afe1ec83d11cbe1a5e9558e528cf338041ed8a410cf2396435b86b90d62399472f8f431ccd19e670081050cf2400c4d080c5148519e67358a408ce3110c517466b8cc2186c6a1462d92aa0e644ad4627846a374a2e8ce670ab3349c6d545579b56182452a45559ee648144bb4543917a462a283c3c90955137e7c6895a80a7174402981be898b09046d5441588aa419a1edc95d1c02)) (q (ReplayFast.packedGroup 6 0x64c01c85b700b602940868dab046208147328e670d5602b472c86d9037502b67008e670d56374c013805b08360fec399842f1f1e2d647298ce313c6169c7a986670159043602c808b0bb2298459c808507d60ff40a185050bfa1c8496640539aea38040928e5f03c6014c36e8e651cb21adc10a802700b6106c0868dab0492338c08181ba83a7183c118909f24cd06ee080895e821b35d4700812500a61b747328e590d6e009c01a821500b206ec08685df0c42096c0e98c610d3506ee01380591c02397c0f18e590d6e085402d841b1cce03fc43b8103034f0f2404241259cca38040298e590d6e009c02d80351aea08542d4841b024a36ac0ea81a71cce092467181bb1ba6183c1188639111222347738edf0ae2000c67a41bb83762f02124c6b701f208ec43982991e1e45a20ddc05b014a188404881971c0207540138c251852015422d82610cfe05440ab88e913763e3c28280252082054c3748f7a834f075410a85a924e208f4444888d1e0a3b7c8cc800119e904967328e0100a6396435b8d75042a16a4013805b0836176459c81251a4e096c6718dd30343183c76a8942824b009c59c8e651c02014c72c86b71aea085436c80ff04b2043611689d081ff399c72c805b016f338c7dc867080a739947008d75042a16a4013805b0836308c613842f1ca600cc0298e5f0d6a078c67a839f0fce1fac25e87dd0f8a219c8b4863b0c7217cc3a985530c16183437a875b1cd222ec461870f0a4e21641598f95021a0492029cd750066399470082150b52179c0458dab03aa33d43a5839f0fc21fac2858f050f8a49cc7338053045a26aa029c46700d2308c6138be119c608ec027923f00a606ec2e783dd1076217417882ef1c960ca471b408b80b21cca013c08b182a009a057c2650d2101fe219805a804f39940458ca91c0201fc10292e3016e3964057913d18e208bc6d58bf31cbe009c8c19158815f399c77180ae816f32a402d841b085e394c0578e67227a31c41178dab1dde2fcc72f40af9ca6169c654805b08362fcc72f81e724aa472c794857480ff399470080af1cb21adc03f89d10dba2fcc045407f9c0232a40578e5901fe399435b808b00b6029410f895f1ba61b6405b8ce30096250c11a808917aa1ffc4a781db0fae1a2c6d580bb12ca099403f40b7995238046938dab03b6252a057ce65011632a4700805b083610bc72985a7015e2fcc72f86b503ce49540d391ca815f016c2178e530b4e022c6548e010836087c6e9860f015e397c35a8835239502be045805b1c0232a40578e670b6e1b2477e40af885e394c2d3841b24e622244468ee71dca472c72f8bf3043e374c11b8830811732a402d808b1c0235d40f0802b083610cc21c8e591ca603fc2d783d10e960e6c1028d4310721f448ee806f19c601349698daa8117016c20d8e011cca35d42d48215195200ac0f08cf50fd61f149398e670fc6202c0458e590d6e03fc31c82990c1e08bc6e9913d014a252a045c05b083638047328d750b520854654802b03c233d43f587c524e6399c3f488370fc21f4c7738f051846309c233842f1ca60e6c8e583c907aa0f3472f80ad015e1e3c67180f30096250c6e98c71227a36ac117825f247e06ec72585cf05e20d7c27380bb0182212c0458446815f016c20d8e011cca35d42d482150056078467a87eb0f8a49cc73387e9106e10bc72991cb1cbe174c05687cf045a10545598ce2815b1a9436486390c12399a02dc24900b5021e1148bb080b738040568e5905f235d40d0808700b6449401a8ce3016e397c2d186b903c60f6c1e484ab015e02c420b8556895708141128dd3046a022414c880d1012220c77391b50be90f6e7008e591cbe1ae40d0912519c6021c02d8b011ca60f3c5068a1520361b6c3468b250c4e276a05bc0871c0235d40568e590342016c05b83db010606821edc1a1010e16c46128c2902ae054470440b7816e02ba056c1a1010e02b402d43c18306268a0d0c1a10493305404341a1995209241e083db079235d470081a11cbe100c02084ab040a3be46a144ab81de07842558bdc83430f6c72c8e011aea0784043805b0b6206841028d43164a186c3308c070aaf26cc23589b483430f240778d7503c200ac6128c290ab21b7c1128dd30aae394c2bc9173034216b47348f2f1c6a495a2bcc0ef0fc21fa477387cf23ba01bc6718007009a1c442e8455781de07840c584ab8fd210363e7807287b70f240438e011aea0784015810519c647743e487cb0fa23c143f1886707b6397c2d18bdd04822dc410286851a850f6e7008d7503c230dc3358e53040a062a1e0c3c11cb232a47008d7503c21afc4d843c18492021c0778ca91c0235d40f0836d020a394c671804b0782397c92a8739040a2e9a1e0c04b06da394c7008d7503c21b3c33584a9040a089421f818b1ba61f840448235167509266ba8e011952021c02d80af040a09241e483c11cb20be44ab846b090625644af83bb0ab234b21e0cd751c02103472f83db17b909267008ca9010e016c1248e5905f21afc4aa4249995210342ab8e5e81d71b2407540879cca016c7008087224a338c12480ef0212396435b83c11aea39ec6e992e30c1e250c04482350ffe20043eb87c50306422c05f8e6908d6169431c43c19cb2380473283c103c6075472f8dab229601642ec81cf16ce) (q (ReplayFast.packedGroup 6 0x1f41aeca4303062692166cc870ed6144403e833f062601d44cb8afd059a264c13b835d244a0e3437a882b133e21d409a8fd7131e179c2f685f1134622b433f42cd80fa01d4189899715fa238c47284450e9a0cfc3af83770eaa266c31a9069133e04d416e90650a620b3490c8f908ed7321c3adc07d17851d56222875f013a13bc2818f9105b605623a2cbc708ee28c2125c0d115fe1ee211fc23f0496370a39dccc119b20aec662473986ee4462390c07d149d1c6e03e8a328e2301f452546f180fa269a36fc2771fcd1b1603e8a0b1f1a280a35fc12b21e50a861ae827705411a8e8818a688d3701f447c469180fa267a342c07d129119fe03e899885eb01f44aa4095812a096417a467782c60cf2338cbc121f919ae06289a28ccf01f41b38361132d198603e8293052e252a31dc37721450c1618383048a871cdc38b8543151d18e61b389928c3b01f430e89da8c4f279452886751461187603e8a1b142e28647388a108c2701d44c845538aa61bd42868c548c1b0f645d58bdc804f01f401345ad8792180220ac4150b59131618484c48c1701f448545f380fa29222f1c10324c1174603e8a428b9f371c67d84bf1ba116b672a8ca307ae39321c9c393072a26222d5c07d11d1169632786511df10f760488f88837f0f740df8d9a8b3b096c1cf45798bbe096c63242a5854a3d92124c2491a9a32340f28df885cf490402382e6849f2094127400b80162eba0b7c2510c1205ba2bac091043e3b82177cc5f05de03c46684571879212c22acc5d308aa3b222abc07d129d149e03e89e28a1701f44af424782ae054486142318462091a054c2050151139e8798f9089b714c496343dd837e0f746a644ad80fa26ea255c07d1481117630e85db0f421a6222dc3c90c05109e03e89e08843017c2f14415882a393c1ec8ca0882b0f3c1e88ca487fb07340e5857d001606c21eac4ef224d075e5a981d703b2077c63641d79ada32940eb8da48027004c1ea43dd83ae32321edc10f0f790f5600f8c2101550f4e887828104f6252a1e6c5b71df90f2e2b792a0873f087c89e439d9dca16aa118c39d199a08c4663439d846a365a1cdc3d723b90d7e31085df0d4505be2e6816e85cf0b9c96f914085f316dc78b42f183ba31ea177c0fb13890a966e78237046a338214fc2151cb50a6602c803502121082124c24918da079c6b6424983c6078465241d386e23a8a0dfc4db03c2075463d41bb8202395a0d0c23d233104363f1880b01ea0a6207fc0f512e902de12b8bce815f28bc2388a40815b0f241d7407f87ae1cea02dc1971d8d014e213867880a316bc01981d7009a0f4488d9198804f009c60a8050800321fc4408f05106606fc000839a804f01fc0298e5900a2380402d8d75004e397c35c80ad040a350c6388bc108722c946d58ce31ca608bc1e78b30815b35d470080271cbe078c0298e5900a2016c20d80b6804f35d4028807f0c2a016c6128c290b62174c3608027040a350c3e08bc1085610ec0cb832b0e8e1a443c28ebd1d51009e02d802700a201fc70080ad1b56075420d84391ca61d2c1e48f36815b1b042e985b10c2a065479b8b391a4e3af4057407f80a63964028802700b6117403f8205015a16f45d640ad840a399c700841b184a30a46ba8d430872394c01985af015a397c0f183cf07363ca45b840ad887610ac1958b25015a3a5c13940ad8b62065c592805914c249dc056407f80a230540298e5900a2380402d841b1aea01fc72f81e3016f10e44988e5280ff35d40298e591c02399c358807f19c603e405b8ced1b5502de6ba807f00a216c401385d914c22ce40138059032a014c22e80ad806a3cac574407f9c02399c028802700b6106c03f8dab03aa10e40568e531ba61d2c1e4839c815b08944d5407f80a61174028802700b630946148a610bb206542d88035011a3e3c45b83eb07fa17f4282863f0e424102029c07f00a3014472c8e65015a397c2ce8e010d6a014c013805b083602dc07f8dab03ba172c086820525c62f0467182410fea219c2fa83cf1dc6394a086c24903a6338c77d8dd281ff39947008d270bbe338c59c825b1ba64b8c0d040b7815a014436e8e591c02399472f86b5004e399c30480ff040a4b8c05b8dab03ba08f43a28e9719c502de7338e5900b63dd405b40ff9cca399c304805108ba02b436e8e591c02397c35a802700a600e40c9805b083603fc14f808d0206015444487c5004a2194407810d1b56077411e918510ee11d414c410d80aa399c01c841b184a30a404283c91d76146409e810d01ca477c72982a51e0501460568053004e016c7328e5f083610bc02882ef0212167470086b5083606ec6d581dd0b96074c6e9821f135506ee01c8c25185201645ba808502860fa41fc84c480a3394c7328e5f1c02308c6138e670daa06ec6d5805105df081459e92e280a308f40ee818d0b9218241c7859d0d6a21dc14f83d3079622244468f0510ca218c441888f037e19dc38d873d0be60d84028885f205106ee08480391cca380402c808507920434092c205112d04362ce829f111a3b940a984ac820f015408340ad804e014c5d882050b6e3994700805b0836087c6e9860f015a03ac72c86b72116474c0ab8e691ebe34742d2915d0c72394c4468ee5157503ae1fd80ea815b380402980271762087c6e98c29184a) (ReplayFast.packedGroup 6 0x1d1c3c045358b1a162c2ae84b50eca489a27cd0db095e12b4196ce7f1c5e3a3c35c8e84838b050c25a85170e4e06f428285dd0bc2430c7bf855d1036000c3b8877b0daa07146ae8e2f1b46389c71681d90d4e12b20e2c143096a145c39381bd0a0a1774001877121861dec36a83c50bc2401c7bf855d103620dc0e284ad24a63a343558e8e838b145c2c6858b053a054c04281c51a0a0bec76741c58daa01f40e2818505cf060c52141c5934a229c4d141bd9efe157440d80030b8e0bac3a982e70ee21dec0e284f90ba6315c6058ba1177a31642d486ab0c12085411e81d50c6e0cb40de44f995362bd20e2c5df0bb21b5460581c517410b9e7bf855d103613540a9883515e904ee111908c823b01f44d640038286145c25a80030bc20c0c17e8a908007000c3ae85170aba047409d82e709f22d2454d815307ea134a27cc5890b161634001875d023a04ec2b6857d106e26ac5dc8b8b164a02443da8deb06de1d4488190bc85cf1d742ae82e713562e2c1b6882e85cf15745a48a9b118e193c301413b97222f5a08ec747106e12d428b81430e4e14141e2858d0b16157474f8deb0049000e393858d0b1615f40a185170aba12d4001811d09aa4a8c3c4812d0a6a4b5480383c5236e3aaa08ec0030b1220dc7bf813b05ce047417e92fd0122050c6f584f8823b4bf4048853702862cd408e84f98b1a162c01284f90aee2d2457a44f989f215bc0338f91057104ee41b84b50a2e050c80387270a0a0f14001858d0b161574338822d01220094096813b014a021427646719efe157440d45e58bca386471086a91c4517962f286b30d5a38a22f2c6711c3507be61d86b10d6e3a22038c6af0d723a02001cf7f0aba206c32d8651106e050c28b855d096a089400192a310722102001c65b0ca21c9c2c6858b106e050c28b855d096a1db43b380031d3e401c282813b078a04b48b08e988007089410285c705d62e846058be703de316411b8611038a17645de81d5037a21ec3f787f316be1f8c40a87cf0aee062c0f98b41187e000c0038841079201c20e2cc5909f21c9c2f28c4f038a078c54a41ef9742171c5ec919b0bbe08bc6278a9b177a168c5db81ee9073401c29a824d0f0920de2ae8143231920d65df82209067384c68384bf1c491bf632c82708deb1bd437e89f6906312d42ad80a3244d1eee3dd8d34905f1db4951465981a61962415c55d208d20a603e89fa904b01f44ab481b8a2e3c0c88f91af2545205e03e89608f231e4453d42af8d6637e20b4cec71e56009419b82af02d10476096811c901f3e3c139416786d619b40b3476b993603d4631427d837209f43b543bd8aba231a10dc2df077907ee32d92fd2225007e0fd801f24b2086a0fdc01f18ee0754640401f993649646ae401b803e0054006801b03f50d7e365835f22e207020fdd18903f5202e23e8cae8fb31ed4742416782ce2a2a1c9c7d907250e560b0813f196632dc8a6925d004a111418a43938a320e4c2508f5b072a41d496e883c8fd73f7c0968083094e2fdc09f914d0a2e32cc7678fd90fd60c0c30e480381063f7c28c813f196604c409583130c3a1faa125ceeb04951fae0128a5f25fd1f6e0688f608b83180c28c85c0881304fc20446718d4e387230ec56f169e4bac8e3440982ea42d4204427584ea490a142c379250e19c494b40b9850a02e21cac3950c3911261b29200872730842244145872605121d9c2a10765156613085588f7b08147b9407f83ce01fa210d0f700150b6e1bf82da84b30964210475d9efe36d23aac2a11f3d13f627e8d0e85ff0a8417f42e985420ba21acc2a106b10db621c836c8ea324fc655411b8036046a30ec3ab163511261d58d4e86a7077c85443518ea2213a16ec3451189025e27c809685b30b6497b41a986d606a20b3cfa702cd0a861a982a085b7052c8eb40b981721d72166c56b1fba423c24f8ad701a613cc296853f23ca12ca150c351059a0a8416d83510f810b6e1a8875506a201f45be82a106a21c840b0833f25ca0b6c16e928925963eb430e80b50e360d6c224435185420d443f083510f7a01f43ed47bd86a201f452187bd258a27823dec33f06ca3e343f58a368d8b01f448744df80fa28121a8c2a109be0d443dc458380fa26a21a8c4df06a2160c03e8667830626422c1c18309be01f419f89a500fa0c4c333898f240e405a26fc2a109be01f43de807d12360d444eb891d02c20cfc97282db1f5a32dc2c189e914360d6c5058a51147e09dc287902289bf1b1465b833f03124b143f5897b09bd1b16150833f05b63eb496592c5196e0d6c16e807d0e6e153430e850f0d8a42ec2388a311f1a28aa362c07d0d8a28223f5c2dd026a145c09f835119d6056216ec13f06a232cc16e914d0ab602c226fc07d09be25823f4c5df0db51f9e13486d68fc301f452347db9786290a3e1c07d13411f0603e8a5284ab32cc12a8f908f7f32dc4d247bd831225923dcc07d030626a2350c28713750a86350807d05420d444e947a58332065c84847a188ee19bc7fe478f827e3dec48a8b0e8ed741642f8806b11621fdc0f542db85b63f7a350c2a100fa321c0c286a08b07145c09a8fb70b051a861a8899085430a843508c870eab01f40c189a68d430a84166c07d14890a863aa82cd00fa0cfc1bc86a1250e43f4504903b0aca0a844f24755859a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248e1028ef292433ae40a4491f840a459248ec2052221246e10290ce923344540a44841908205220dac205036920661028818922708148d8486390c60522488c2051e7d243e1028bb0921708145f94903840a44f247cc20522ed23d61028bc091e7081483948f1840a44d2477c2051bbd23b61028fc2910f081444347e5840a1f92475c20518e123a61028ee28c4708143114837906e0522323c647029119163228148845308a40a4422b84560522113c22702910d561aa8148843f087c0a4422384460522112c2250291029e0538148843b08740a441f983f205220fec1fd029107de0fb8148813f027c0a441b1840a06c20d6c2050359190632081488ca7194c0a44663840a198a332c2050cc902c610280b084070814101464d8c9a05220d5c1ab0291197e102865e86b308141ac41f583ea052204dc09b02910286050814891cf3ed40a4465b8cb60522052c0a50291239603e8a4c91c740c49478db10ab63a7a46fc36121dd237603e88dd149a321c4d148d780fa235a46ec78d0f69236e38e807d25e64b2c51748d9960e009246bc1891481234600888d10412081c5c448d197d608345c045cf9f82173c10592ed1ca1135e16f82e109ad231e46888c71c41234610482171bc5231e1088dba90bb028c42e48c580fa252a461ce571ad608546fb48c18c421662011c0231fe520c601188309057008c41543c580460f120b4c02302d1036601180d8917f008c8db40d78046035a204c0230811200e0118802872b008c1ca478f80461e3a351c0230d45016e011805a8387008c0e143cb80460f2a0ffc02303fd22f60118ae49177008c53440d58046035245bc023169522be0118a8c86af008c1ab48ad804649ea06dc02301b511a601184689147008c768489f8046468a44bc023225d224e0118fe29123008c82d488f8046480a446c0232031208601188209117008c8ea48898046497a441c0231f312206011904090ff008c800487980463e6a43bc0231855218e011916090c3008c819485f80463caa42ec023220d216601191048d1f008c347474380461d0a42ac0231f21213e0118f849093008c7b4483d80463b1a373c0230dcd20ee01188ae9073008c753483780463a922ccc0230b3100960118024906b1efc504482f942a29045248a4d145e1524582902e8f8f16d42fd429f8f8e35b414f8df88f8f1f1c10982191c411f1e6c582171aa91e961048c688f33008c7ea475d842236da3acc211042e36e20e7c257039d072e55681ca8ea335cc6c782171ab5139e011815309cd18d637886350e2b01f44cd44e589ca263a36fcbf11e3e2da235dc07d142519ee87883171ef500de01b86ba8ca319440a445438a9a14442a146578dbe195c305807d032e066448b87150cf6246a38ac3450a9a01f48858cb711ea3b1437b89128dbf1c5403e860b032e066448988e30312234c96588ff0f4a246c38b8161258a3eb46cc88ef06b60cfc1aa92f30dbe0522393c14306211c560c1860a8d8b01f4471469d832e066433dd091221519c603e89128ccf01f448d44d1927224ca116c22d09a1195e03e88f28c27444c0a4460980fa27d22fdc52f21fd17860118197212916ae03e89d88b530f0c06690b48b171eb436e43fd80fa26520e5c1cb07fa017c86b8d350866042a268cd350291119603e89f288af215433d444d86ca405a011c07d004645aa224c3652051008e362802300fa062496588d687830b2469b82bf1a8d0ea62879128872308646ae437d9a96356c15f8ce886030c049718dc3042238b2183c2251df108e60b687de829301f45e99247139e274c18383a9060e27543a3837d03062644224837902c227447d991e70f5a270c0a48e0f206a08e2183c30713ae321c3094307872223b4475818313224b141ca89c307820c1a224c39108ee120c24489cb13923de44e3437d86fa275c0c18c8713210ea6224839086fb199c1be844d07520f1a226c78d089a0e42224c44d0ccd0f1e2a691a087830d943c943a98a22274a1c8c94d139d0df638b89d2860f01f44e6407180e207ba180d2e30412085c6f340138e4a050c009923906fe442a009c3730025053603e8a20822301f450e40138e4a15b400992130286469c26892e10006479c3a088370aba12d4919837d1e5642bc7b840138a2e20dc25a8b1508ae12d428b8b1500060f1c00a814318c24b842ae8741002604440a692a30e8247e42ae84b506fa42bc5c683a90f120c843cc40138e4a145c2b684b5162a000c1e388bf028648f48f3855d0bf63dfc90683730d3a3b247b8846500261854190881b23e907ee65b83c0838b15748f4417f8312234a00cc07d1221004e7bf855d1036000c0a185170e8e0df41aa8013045a43340fd81c50602195c32287590a6e45d40bf8599032a13e414e8083118d004e1aa837d0e8e000c2ae819700260f14752902c802707d40f68f7f0aba206c00181430a2e00641c8802325c2073c95184d30ad6054c8ba8715060e004c6178929053a16aa183c019039e23c43ac8c31053a02d4495844912590c061838301066514d603284c489f301f447343c5832e429a0e2c33905f636620decba1189e07945a040038a2e12d40a187c70e4e16342c5857d106e3dfc2ae8003103606f480390c30bc214142ee83c5038a1354951812d02a63aac012829d082614d427c8ad9085a) (ReplayFast.packedGroup 6 0x13a492583ff0212021c01f81e9044e4154008819309d642e41e4853d09763bfc0d9857d0c6e04a444d8b3901b60ae2094d0b9044e3bfc094803f0366166c29d852b0f1227a431c86a504ea1f141628b730c1e2d0a3e2cc1d0c1e2d3231cc4b50f8918de29d852b0f1212d45b48beb17fa4a7c36f8636825314ec29587890a7a12d460c8b6f189230e431c82c5025127a662986b50c1e2d723e2c66115c118de60282c515c5183e307853d0a56250c40087c50c6e27a431c81dd254d021e5268f01010e10cc1508a4d094615d451c4a4d832612d425d88bf21120b7c92840878a7213cc29584e9087a100404383fe926f14f427b82b902ea24dc6f2808d04fd292603e8a5094672e7c5d08544890b1214506848b12ad1216242847d12a91e9651f82130f4927ee5cf821318110ad617482b504e91e963d28c6a93e700441048bf491b72f9c1048c0a836b06d446d49ef826a4b5a356c6b90d5a35144f78dfc8f4727b477b87a31aca1d8c78c49ef841a35624f6c7730876198a20cc0d10b1e10624f5c4f709e612ec51949d983d202a421d808f1d3e1d8c3d14951923a0caa491c09112fd22964918d428f430264886822c84eb2f240b0807d196e27ac64389fb06c21c744f987a125ca4b2c94489d913de02d433a929925e627b446680a5100e09d44d747a180fa2542317c5090a922f1c3d0886b0bce3afc317489d913a2294423887123221474778495192a206244f948618afe2182417c02d105d281e0ca8a069183065c46045a980ee16a22acc6c90ab106660cc86e50b31095609f82548d2f077434b411b8976046a1a6c34d03f5291e02f810a8a5f14bc76d4a41808202a2507c07d141d28fe6eb8c6a9473004451c820904222ff251ccbeb04163072505ca0b1921285e03e8a169467019c01247e98bb21fa24fcc9f917022e5410b8b8893f327e4109821917f927e660e821517d527a65da8bbb0eae2ea231cc53b0a7227e457b8c1888af115c80b436380fa0d8c31c89e886c70d8c1b28582945f0bd44a5896112ca258c28985f125f1288e5118e1a944328bc5198a2118d528ce10a821718d928be64b8c750426329a511c2191aa5288610c8c8c943b084c6be4a0b842631ba504c2131af5281e046805f00491fb602687ed245d281642f833a93bb01f44ee4a0386e61eca4fccc45188615124fbcbf917f615124faca810571278e150885a9183174c460461f93c624fa102c20503d11146228861e93e32e1c19283271e311e063c08fab13c715744a649e193c21ac435b8e9293c33a0c3558e84847f08fc667823319ad275e156831493ab48343d949d389921c3a1bec37d13a3274468082bd1a15274615d8b84939f0ff43bd877509a127366a48cff058e37a24e5c2a1062e43c465b82b082330464190831702ed24166ae89051a19271e1fe82a1138e30424e4cd5d1c620af46f849c7973e0af462d49c598262e8415e8c5c93870bf417d826c82430484686457b8af609c24d3c2a106290c46392831089a313446b389a71c8926b673a8d79058e347a4cfc99f1b0e358415f8cee933f267c71e82bb1a4126ae6c48d23057638fa4d3c2c71a2d267e15e82c71a21266e1a1899c9323213c8e04829890611dc08841ef80fa07ba2d5c5f3030a23722bdc30304dd154e09680248687060c03e834288cb09bc18c827287fb0a8423283fd00fa0a844fb43fd85420ff403e82a10af627e432b833f190e20a40c4855312a20e544f8457b93220a8409f807d031225444cd88290e2e0cfc96589ef06aa3a8c962835b0af616aa4cdcc871323060c4c8499585061e824c8c2a117890d3e03e834e931b16f432f498b911a4bfc01242459c0a367c1228db89313474c0ac495f86a224f2239c36108e517960b0837521b111ce7d084de83df07bc5168473142507be2448477141d01c62f280710d6a07ba430c58708222182472c0a5013a12940c988e5007e22340ba8c1511d2136a02bcf350216405402b879891cb2394064819311ae1e62472cf010149238e46b8f0291b724a421e48d785be0b3c7bd482f8b420f5c1a946098e2a060c0a6450b867e0d044af41fb91ae142c255807d0032060c4d188e300fa235c0fd84ab0306268c285860900324b1496589e3100620ba0fdc07d03f612aa304c4ab00fa060c4d18cb700fa235c25581831346292430488e50a16006450392c513c6236c46588751f3a238e1ca8a38840b08144714285840a3c1a0e5c205039507161028284829307140a4482b905605221e2c3c50291072610281c88f7708143dd416982d2052245fc8bf0291261e58181488037006c0a44555840a15524c0c20520790b3610282cc92ff08147de46a38d4605224bec20524dd002e102800a87bb08141ee42cb8596052245dc8bb029125de5a2814892e748ec0a4435786ae05223d1c2050f4525be1028f4a92d74c0c0a4495fa1d20522259c2050965253e102901c929b081483d4949840a4ac200ec205003910861028420928f081486b4945840a3f824a0c205174924fe1028e9a8f1708143c5485b840a216a49ec205210524ee1028e96927308146ea411b840a046a49bc20519d524ce1028abc926308147ba4043840a010a497c20520fd227e44f814885cb081417241af840a06ba496c20525a524ae1028f48925308147904927a3c20522492d27f0291)) (q (ReplayFast.packedGroup 6 0xc5c0a786cd0d8e00dc0d78323063e269c4ea923313860d5469d8cb706c505f603e817c829f1edc1aa87b70eee0a843da824d006e074c1908317029e3bf432b90710e3e1c8c7df88bd1291053e18b84f51dfa1ea201bc037029e080623487b4829f00dc15c85a905fe074c150814f06221ecc3b282010bb2175418a837b096d080615086570b320584100917886231eb41ac8695078a42420a7c13f0ade1b3436380370b520bfc0d781d30542195c1fe8c870f6601f43bb876507a60df40aa928f1d3e382444083fd05420df410284b0806f074c2d483110f6a09343db8539029e0554150874d0cae179c2fe8efd0c060c542ec90c310fe004c95984bb006e0da229cc2a106221ed43a687b70b520bfc0e986570bce13542fe8603062a175c7ef887f25d214e41b48efd20d90c4615086c706221eb4315c9d506290c460d782ff0da61ecc3bb87650b820a8432b85e706aa18ac08f8153007a4a3c56c810b0162070c03e8343062226944cd85830f8604b42888659218e264a315c35507fa0df41a1828710250c4603e834306211706150872e8b530bfc0e982a10cae163c7b387b30eca1bb4451831485ff0a8417f88110ee21c3c37286e10f6e1ecc36986c70ada1d247b1831b150a145c15c83590542195c43181410a0a018445d43118622269225ecaf10b35025e04b81748963088c64c8e98878b0f1418f8f66882f1f0c2418714806f105c1dd849d0cae00dc2d4802486ff12bc26084b086d301f41a189a11326266c4d189950d2106be150831502860da436389d5035e0d521b4c603010e09342e041af854206ba188c3fd13521f0c315869083a7269c2da85810afe0a8432b85e70e720c44363888113aa01f40a183fd06860dfc90d88ab11663afc438836903a61f0a1b4c3fd0df60d0c25e85491eee0da48ab8cb713310da61a18cb706d242744cd437f86861efa188c73900fa269c2da85b30b021ed430185ab06861efc2f3834302860ff490d88ab1d7e19843e1837f13960b6c18846618a320ff41508f93023e42cc77a86610dbe2c523afcad514751ce64d385b50b661d7c36389d50eee4a8c39c475f8f6a1edc0098739868632dc348470380fa279c1418a4a8c0b181438180c50be51c0e30280c5142e17bc55a46ff80fa289236ac34104e91a8603e828d0d4118ee12f89028acf151451982c716ed11a664382b888cb16e4112893313210dbe38186ff0006166219eca4304c3062440b41df87fa1f0c34889a50ace265a0dec2e3037a36c4962815306de0d5447786ef023e4a3c01e8187129a09fc82f81df04c218ec1a187c30b061a447a282c284c31dc43bd83550ed20c645f49305021623d47a881fb13c238b471786a91c3d077e1b78771067a48d42528261021506f6171831505c6195c1b787710e061bfc25a92c502aa054c1aa88ef0ed20ff4001859904020cf479682b90686204c0de81df0c3e14d420888308227005c25d811323bd0dbe171870f096a41dc4e98657029e04b4099846906de0d643db82b9014a026c43186a308ca1b54254856b0b521ce45e6853517391b56171865714be4092232d07705d90dbe171870f0266195c096814f08d241dc1ac822b03ea119434586d50f661d7c36e8b9d06160ae41b7810512e51d7e96286ef06b21d7c11587b308ca1b74334868d08ce0ae405283430c121f0c2c186f121621cdc3c846d58d0e00f417186570d9216cc387883d025a053c45786a30571119601e82e30cae1f1441384650cb2041408a86d90c761eca232c2e3257a119436a86d70f66483c18a4465a2fa0b8c32b85b313221ecc36c84a123c50cf617187690ef61dc419e86d908ca209c08287fe904f15ec18a47ff8cae0c542bd8003257a326444144658ee21dec19e86d50b661b641718db124c6434c2328e9909421802232c1050af62d9c232433d8ee21dec3b482e30cae1a1c340888302a60d5489981151b62061c4a6827f067a1294134810a8f8b270c16b478f80fa26e23c2c319063e0c944af47278cae0092384c193032e08b231cc4330cc518de4618a23042e084c6c246158f121e1444987b481b303648d58024836706240d9460f807e26020efc19d03bd166e0cb8201132114ae27784ff08023fea274c5191f4506ce4b181b312c9077e6c68d3303be31da25bc727062905f60be8964871b34c46c581df18e90cfe72d8eef1ca10cee04880b085e7188430a822c85cb01f448b42c580aa00920d9c1830d0a0b140d9807d12a63b64465887506c204fc469854d0e6e1d4c3c682e512b604d428b815912c228bc04085111fde31f485d86ef12ae3d74235853112b205d46f980d685cb01f44a9836105e50b1618981b380fa0b1413a417d80fa05f41fe81b312c60b162a18960836705f40c18685196e05f40c18685027e421c1fe807d12a60d8438e83550e8e05f40c1868502c20cfc3c6855704ee3d3c1c681fb104e20b479988710f2e4bcc33489591592255c1d482f5118a06740dc8519027e058415086571f5a2a0418b878f05ca1874694417d80fa2572094c07d11a9021e09482a1010e24a41134129810e011c29e853b0252492416788e9043e0cea094c08711d2021c25a905102fa064c25d807b117d036e11a894301e6012c60d87fe810f021c09480da810f021c73d4129854212da06dc709007e13cc274921f09e6) (ReplayFast.packedGroup 6 0x444e68d95040e241209bc3590e8e00441fe82a10abe066c85c842b0ef604dc4e7832102aa3c642b38c5a826f066c21c83590ef60a8485c80970146157c3a3801107fa4a3c0c38137138a3c620cdc3590e8e0a840088fab10b604820bec88d2029025e10e80110542066c11382b903a615bc09f92ef196e4b140b0831d02fa083c947820506aa1c3c8e485170ab6025a107c31d062e046409d801107fa0a846f28159255e4c1428b89ab0e1e03f41aa8c8b18ee083c65e42278336046415081e906aa1c3c28b82b9027e058454092bd02b1066e11f82270336087400883fd09a2402c95e89f4847f0c740e94227843a00441fe82b90ade04fc75192ef196e058418b817d138e4c1474381011391087600882a1044e216c85c835903d21d1c7d541218276004493a821d24f1046609081530232040c11f8f7b134e0a8432b8011166e3d5412a423f87fa0484084815300223c3408c89ab0542195c0418077062a0d0c3e1867f08fa1c5415587988233048408182c70542046418b831505fa04ec135801105422a941a18cad047e0aea127c035011a0b12090c2c71e1a00d40a982a10cae00441fe83150572035408c8b37111605f412780f502410c668789180858f00441fe81531e1a1344150831505f626b41c48904849f004439d83fc8447093c7a9421d8276004493a8d9125e904ee09d8222837b11447478e8d0d56389a0aac01107fa317451982c716f104ee0aa83190542087487a81bd02750c6618c801113c60c7c1fe8e390712048210ec359043a278c008877b0efa2fa425a8327064a24ac96b421d896a278c193801106b20c7c266877b06320c945f48351037a24f20aac4590542055410e8327002212c44788faa896305541ac821c88b339ec0aac31f063211641aa81f500220ff44e284d10542054c0aa8fad154a37bc00f834314fe12d43f8445980220ff418c8fad154a06745cf831f00220ff44e284d1064e0d644f8801105421e02228d2531c5a1a9c35a8e2e812f025c28244198b1216043a188e6878b00ac30643c189de41ba10ccd091a060864674438d885e0104489437d8b72186c32f40bf95a61a440c18a36800f02fc00380c086f731446238bf90d4e3002198c55d1d650c6e3108f10862336e41088df68593082464442bf811a23cc0648024855f0afc35b82ae857f395435a8df6857b37ec72d86af1cc109ee01f85bd13b1098e02f91cc848b0cc478c419f9c561d4410c82151bfd053e58e814f0d6a1aac737414f862239b204ac3430f85004603e8010806f1a348a94011812a00dc1a18011012a1ecc3a6856d0f6e26841ac814313aa1c948f5920f112a1a0c4c9899b0572139413d811317ea2e6c08583731e4a349c18f8244822711ac0528608812b004409f8f810f6500460088354806f0ff403e8343033e265a008c2a11e020afc00881130eea1d943bb8771006e053c94785c1012a0c8418f8187057a24aa04ac14f007a4a3c150865704c60c945c381c3012a054c164810b11d64c142528b990ada2e4c35381fa812b24ec04a82c884c70a840a7803d251e0af430f815305920c6c1bd810b140e098c33b437ba51e00f4982842f026d0c6e0aa87f085930a74552414f87fa053c2b790050cf60ac41e08b610f090ac665b82a10cae0c5c37582b121fa21740498418829f135418d893b020a2cb46f2906506f60c8418f892b0592351c0a784bf06450dee1fe837d0782267c18c88f50d6e41c436b81fa86370a8432b83fd06360f045b08b6301220c943c2892b09ce171408584bd260a182422c8633059a07ea18dc2a10cae0c8418f8317057a0b246a3831b00ee020c19184bf029e24ac83184bb0f310c8e1a18690863734ec0858de520ca4c1474f854508a241c4138836285d7031433f42bf8eca074c18d893703d2002c15c837509821e9c54042bd96fe082c54e419b862e074a008c7710eea044c15e87770eca0854107819b07fa0bac18f8011153a351c3c582be85d708540cd83fd05d6024413f837c857f0b1c16442bd8226085410783fd03361dd43b287770ee20afc1fe87750ee20af41918113042a0ff43bb8771006e024418c8903125e41c43da922d0fca2742191c3fd033a0bfe8028aa485d70ff415ec19b1a6e0af46a342bf86420c7c0088a9d1a8e24ac163818719f10aee03e899283a73eb415c411383a61dd43b88113057e0ff415d83171aee0e246ab42bf8ee21dd40e983fd02260aec15f82c7063e0b2215fc7710eea0ff408981d305760c7c6e042bb857e0bac72182bb1a490bae16382bd1a250afe6c78cf1057e358a089c1d3006e1dc43bb87650eea0c8c94783fd181e1e2c077893f08363a7c01e82a10cae0dec09b93050226139c0ce82ff057a39041758e3a85ff3a2c17f8e78826f4a8c82f41139afe362c07782a10cae070c20d83fd181e10f42a092a3026e05542738c75080636bc1c6903902250dee3bb928f0eca0ff43ba81d30ee200dc1918c0f0f1600f41508657127e24ac217816110be417c03b8fcf06f631d46c58d8507b20da21bdc3fd033a2a921b4c3430cfd0c8e9478187063e0c844958bdb172e081c5ff418785424a8c0c34279809a0f5c016882f00de09e489187c886231abc73942ff9b5e32ea175cdaf193d074e1508f00833f0bac0cf41af8266154a0a7cd511afe082c69e4037806e))) (q (q (ReplayFast.packedGroup 6 0x3994724825f063501ce0378009079901be008805319be37ec11d804f1cb609043f987d701de01bc6e68089017a10fc0ee85cb045a00fc3e787ef102a002411c8e49018204246538e650f3e05a405281f30c0e01cc34c857d040905a60088109194e37ec72d81dd01de09e4093c8e91ca103060088dfb00120302037c0111bf6396c004806f194e0424060ce5703361ae42d540bb8f3e3992037c0110c4237ec0298cdf04821fbc3f180910712392412f8203073e2f746b74053820a014a026c1db009a08f40f840538022395c0298dfb0d6239840cd80091dd60872029c19b0b5600260088dfb002201bc65380531ca2064472b83d1031a00b400480ef02d2337c05d80c11cc902ee0088ca70096394472b83d1005a396c20186d703ce07048ee822f04ca096c34587c91c92373455087d301120d9c05d40c18022012c35286c7164239841178443024e47743e487d10fa621440608183092505a60088191031a00240ca8d270dae176493b8f0b011a08b42db890b007e05a20c8c01100a639440378ca701de083c7328e5b0d960f5c2d08dfb1cc2079c5b8840d1109063600880531ca201bc653800900be337c0c6820f1cca396c365819d1bf5015e00881e703c2396c4858d6e80a700440c8800900a6015c36b81c116ea1fe412d82fd0665015e008805300de329c0c88e5b1bf6079c0208009032a015c25381051dda40fc116857d154a073c27e883a80a700440378ca70322396c6fd81e70012015c35280ef0092017c032806319be07142538e651dda1b2c6b78e610056251c0298fba838b00446538e5b1bf6079c60f8e57044e35bc11681c50789089e7769051078234ba0c8c0110012307460f823f07e60f8c0c884c516cd0646107818d80de291c0044127802207846b7890b043e451c6e6406f821201ba087c3031c9101be008800900b201bc36b8b2114c217646fd81030af6073c10e406f802237ec0048059038200c6132821c8013004402b86a501de369c0378ca7001239448a58e5b1bf6042436b810319be3d1c4748389045a18ec72440098022369c00480111cb601bc6538dfb0062040c66f4031802207742d085cb00de329c35282410fea219c2fa83cf0212395a004c0111b4e01bc65380570d4a03bc0048d6f1bf608b40ea810319be25f411d8191031500260088da700de329c0c6890f2496040c10f8cdf1b9a0224027801105660e3c16782df044e38cc68c810f006200243ee807d024d089e008908b05be4bb4731406f802201bc0ed8dfa80df004402b822700de0f241158e511dda35bc11f8e5b07b2168c72b8e650d9637ec8318e611d3a041466f8389163e392419882b314060c5211fc057255508ae00886a501de20bc1e88e5b041e395a113c011005a00ac0148e511ade34642e191d280df004402686a501de01bc3e88867044e396c41785ff06a639446b7859f1e060b847314227802203bc73280110d8e39843f68dfa843b0e24724420f8022081e3698e64840b00441e483d7075e39420cec07f1cc1015e00882051ade015c6538dfb03c22a94008820500ae399460e819c838b00440158e570d4a396c36b83d90b460d4c4758da6833b004405284a5045a042c067891d189607143d9405780220294252819d12761c2402b419d802208140528d6f1bf62a940f181d5033a396c6d3827506262982102c0a50022106c0778205194e23a4728890b1cb636bc0f38dfa840b00444878e5b11ca129472b88e91ca224ec1e78fcd06d1066e0088e64825f00440e24119862609d202dc01111de16e401e811900b61d9c3bc819b12823594097861b177212ca0cdc05b0ece23bc0cd81c904fd077e0088bb911a21e2a0e4c0110122023c5dc88d11e31066e02d87670eda23bc0088187164a065c04e8433033612ec08a8b8b1e31066e01e86590333215408541878022350a02dc011023223bc02d87b71a8504660c3801111de04646a14187807a169402d412f802212e446881970c36166208cc0110eda23bc02d8bb911a2061c08c812e830f1db42dc858f0c2e18fc49f84cd0e1504be09782e30cad04be008876d0b72199421d842b11de016c4688bb90da200f42cc86e30dc23a7c3c58545022a009417189d311724adc030810a82330b8c83b405b8b72065c30d837d164a1994219842b0876016c23287b280b7065c048803d04fe04bc45b805b0e261b8425c88ef099200445c5809104fe065c41880cb023104be0cb85890d0e1fa43859077096a0014097832b0cb209ca0aac0110aba2bbc248800503922ee209bce531c02338c72f8e6700fe32a2099c0110f66350a000c5cb000217d2091c0110b66016c0cc83368243004411641199172042a089c5172212208206dce9f12fd00462e08010812f022406d401182420d54091812100fa0d741fe8343068e025c08c82a10cae004437885430b0631844cb871923de402428b84671f8a04cc0898ad90216266c06680248247048403e835d07fa0d0c1a3822b012e03bc08c801105421a4437d81370de21c3c2a18cbf1d2a160c63081df132e048c38c91ef193a044c718841d07a2169c35b83348277413c1d4413786aa04867868121026e04ec00882a1217205545f783b282ab05541ac82a12172273c3bd877f09b204dc4a4809707fa0ac41a183230df60b0a0aac359054242e43bd813b07fa) (ReplayFast.packedGroup 6 0x3924015826904ca097c6fd8cdf1b4e373477586a50d8e396c0ee85cb1e8e1f7c0c18554805700440048dfb00fa0f4a014c011071237ea005c0111bf600a400880011cc200ac73286cb0012115487184af08360f240168d6f045a45442ac8be111ea10bc0eb800a805b00440008e611df6004401580090002398473286cb21c610bc8a88da7011a37ec4b48e491b9a08cc22a841b0e1200b419f8ca70632093a016c011005600047308dfb01d603ec653402b802206ec6fd402981ea337a005c74b1ca1000601580111bf606ec0088001194e37ec014800901f62312000c0110066369c01880551bf600b46e682370c22002c01c80290cd20024083873307920fc472d82bd1ca2168400086970836183a019c011183a307c14c4031802200b460e8c1f0062004466f8dfb1b9a08dc30880290cd200240db85cd04de00cc43d402d801600b410f40338f7a25b2016c0111bf600ac07a893b19bd00ae0148009118900a6008802b19be002c0048dfb005a329c02580f303ce015c0948e5b043e25ac2db91d31b9a0b3c68c818f01123d4c7198029006500b600580090aea00440ab81511bf600ac3348c1d183e37340168e5b03ba369c02c917b0af6477a016c01102a634640ab800b007e05449208e630056337c60e8c1f0b6e242c1238f5319e638243fe8e5107920e72015c011001600ac0168ca680670f6c3fe402d802237ec008803f011a002460e8c1f03ce076c72d8da70b6e49a402f8b67140e17648e9830b0612051c30083f71d96136c055402b8022002c0c9800900aa00e4042808d049e37ec0168e5b07f600440058dfb011a064c127802d1cb601cc015402d8022002401c813d00aa021428c8c1d183e07746d3896723be43c426283bb230100ae008800b001200e40c9824f027a015404285190cd2307460f85b724d20fac1fa90c30256141493284db0bf643cc64c86e90b31002e0088d6f005600b40058033194e01540088c1d183e1ccc72d81d9006100ce00881e11bf5002e008822d1bf61c24016802b0012307460f800b006601246d3805f04c6013412788bf140e329c020803d01f6394409f815900fa209448a85170c59013612c845304c643c4194832b1ef610c495e40498022002c024804d194d01260088dfb005a35bc9178f41009101360088033005637ec1c48e49011a08b40168009183a307c2f18453065610c4870403380222464005c011005608b46fd8053002235bc004802b005a01b47288033011a08b46fd8c1d183e188c00591cd02c232dc982888707ba369c65380fb009901b62178041130100b6008802b1cae19a40168dfb0d6208b403686d7001204044ba406d8022395c00492771b4e08f4080896d00a7097410e402d802235bc6fd822d03c6075472d92771b4d00ae0088d6f19be37ec121802d194e07840158e5708861ac40298679101a202476f88650ae645ca029c0111bf6395c66f844301e619a400489711f7207a2015c01119be37ec0168ca701e635bc0f0802b009601b43e587e3009200446fd8cdf005a329c004822d071a394403f8e5b01e635bc0f08053040e25d2029c0090d4a0492024c01117ba062c72d8c371ca100b60088d6f1bf6014c02c8da703aa01240d087ef0fc600b401a822d012200240374053802200b402986a5006a08b40488cdf1bf6090c3848d6f001200943998e5b03c646fc7288939011500b6008822d1bf6337c33480091cae03e422180bb1f7200b205dc09100124382029c011045a02446fd8cdf0cd200240298e5701f2110c35889831f724382045c10d0315014e0088035045a02446fd8cdf1ade00240298da7009e07540d087ef0fc601be037818b237e3942037c01100121eea029c0111bf6337c6b786690012022c72d82bd03c603fa018c2991b4d00b603e895880130044018805319be37ec0168e610486002403782bd0a4d01be008803100a6337c6fd802d1cc2090c004806f1b4e02f465380bb0a4d02f6008805319be00c46fd802d1cc2090c0ed811c80df0044018805319be37ec0168e61048600242ec8b3905f2329c6b781e1023900c60088dfb006208b40378011006235bc0168e611bf602f43588e570212329c01581e1057a0024077845b0fd902f605e8009095902f60088031045a35bc6fd81d500df369c12b821c806300440298dfb005a00c46d3826f00de07740398e5a8177004435891cf1cad01be008802d00de0af4039c90b043d01be0088dfb00a6337c0168e6101de173443980090d4100c6008802d1bf600c472d82bd00de079c653819b002201640298cdf0012307460f88dd02ae05440b6810f23bd01be008802d00620af472d805319be37ec730806f00e602ec653807f024d02ee00880090212395c54f88e9079e3942039c011005a00c415e806f1cb639846fd805319be002475b88e915563944221807f1cae0424653406f802200b47308dfb00a6337c077821f232a3732018c00905f100b6008800900de369c05d82f90022396c008806f1b4e177c6fd802d00622ce2016c01100de369c6fd8031002237ec05d800900de369c2ce8dcd194e014c085802d00e61a7a016c01103ce014c66f804b011208d4077843f093a126405e8eed0faa39443e6802d073502ee008806f1b4e08b400485791bf601ce1c480bb1c9101be0088dfb00de01cc11680110712)) (q (ReplayFast.packedGroup 6 0x44ac0ad89b31362200c7e789af120e26da129c07d137a0f3446688070f1e06244a583c113820f1408e836507a626d433a84dd1366239400c80a503da09dc8a7825287a701f43c78189129613e444b43cd80fa0f044e087170f1e06244a583c5023a0d9498092f30f2e26ec8d689b4878b4b1455243c18f1e01f40c18c87131d0ece36686cf07090ebe0c7816f07a208521cfc10505490e763db8026873730f40b74191805206440f1823487231d343a3838d8f6603021acc0ff047e0f641ac836e83bb335c67281dd19910e16113810d07a204520f7c1411e2502be0f7807d015e28521c1ce07191e0f5c701437d8326065c00c4339867201fa060c02f00ff0df403f80c103b101fe03f91c286fb03cc03f8e2c8023004420c437380222e8a1b7c01108290abe00882ae8433004410c431180220c420cfc011033d0da6008870886cf0044356435980221e921aac01113f10d4e00890f886a3004430a42b580220ad2179c01105e50d2e0088a38868f00443d0433f8022288219cc01125cd0cde008852e866b0044502433380222292198c0111f510c9e00888d0864b00441c14323802218da190c0110bc90c7e00885ce839700440e5429f80220a7a180c011060105260088148863b0044415431b80223e9218cc0110f750c5e00889868037004400d40278022009a124c01104910a9600882a485df0044177430b802217a217fc0111fc90bc600892fa85c700444b542c980223662163c011215508c60088230858b004449342c380223aca15ec0111e610ac6008902681bf004406f42ad80222462155c011099d0a860089188853300447fc427f8022210213cc011196109a600890ec84cb004486a42638022434212fc01116a109660088bb884ab004460b424b80223102123c011172109060088b34847f004489f423d802235a211cc011212508de0088a98846b0044695423380223692116c0111ad908ae0088e46844f0044729421d8022371a10ac0111be908460088788841f00443c1420d80221e1a103c01119b508160088dfc83e7004472e41f18022399a0f3c01119c1077e0088da883b700445c441d9802235d20ebc0111ae1074e0088d38839f00445f541c980222fb20e2c011185106fe0088b2e8377004419b41b7802239520d0c011194906760088df8833700446ff41918022366a0c7c0111bed06360088d6a83170044651417f8022331a0b7c011191905b60088cdc82d3004466141478022372209bc0111b9504a60088dd2824f00446d941258022321208dc01119a104560088e58821f00446d5410d802232a207cc01119c503ce0088e0081c7004472540c1842a000205ec0bd0592325a05ec211042e320a042c631000101fe10b839080df004446d8c28809f33541088cca8033048405e80e3086610e4915804f00de0214090865500fe1db43b180c1017a10cc07180f30032181407c401980321e6421081ef0be601f433540c1800a12ec06087a280330064338860b018a122433f40f3886603fc079824b1f95041e25d815d0f4503fe0088d3e81f3004472a8ddd041a360a079c1ef0b55038e090807f0ec602f4042806f009e02240e486030eda028c8ed87630872038a060c005022a0302071c005111204ac060c11b05d102f6042807f02421d8c32a806f009e157c0088433000a234469f81df03920ae44ec897f002216ac09f8915051a180c51f913f00fa0f641a540bb802205841ba833880a73d5c029408b827a0092037c07f0242193c0374089802210cc11640858022193c116406f80de1ed203fc0111a86013a037c31500620ae40088657009e08b43a081c9014600c421c88d10ada3c6421984cf06e648341998163055a20e42e9913f1112181202dd0f1032a281c42c40579efe0dbc18a4053909e1ea2028c60b00fa05fa027c65b024100be008802f00a2350c4be801f03d20bfc973404b888a2152017c0111a86186c0cb809100a200bc2d885d900ae16644eb804e805f00446a1892d11d6014436d8053009600bc09b404b86da129c1c6402f802201446a188eb0db6014c496805b0022350c49688eb01222e2c02886a50c52385c8a48c091aba335c71785af0532172464d81e507ae012c2fa802f0fca343202dc2131b0231dc6c68d9300fe331202bc6650b321f94154405382120f72028c01100ae194c6a18b8b00da014c028804e80af0044329843b086610ac973864b0c7e00446a18197171601b4195809100ae21dc4bf816310a9015e34392850fd2203a029c32f0489014600886531a8610ac002843b086610e4973864b0c7e015c00880051a86065c048805102c6014c32c80a880a300441178d43032e024420d88770d0e1fa402d808500de39646ba8ca91ca6399c0288daa810b385c64d8d5d1c3e368c0288e2e80df084c1c28d7880db00444fd8c2480b7065c195825d13d5015e05189370656074a029c0111a86024408580a8809f004413a88f11eda016c92b4049809201341e88c8b0412326a026ce170412376a024ce1f0412378201cc74310921eca019c88d1f0100c60089296805b00b4008803103ce0bc2018c0110062076c6d586c71b4900c60088ca90d8e3292016c0111c02366c64686c716c900ae00880e31c0100a6008913b1bf207546b6400b802206fa004c04f02dd00060088e650016000473080090052) (ReplayFast.packedGroup 6 0x49e093820082970bbc06f4127823a001c00081fb024e004c06285ed0296068412482af033a0414144816d043e025c09b414b82120aba093c1270bce07ec08e800723b63cb400987b5073a1d040a582110dde3cec2d9884f0f520d6c914414b818a1f0c28885470abe157438a84170d2244b403e886d1b7a21d44cb921b06262f22093c6030106476c093803f121649a48f682f90136175c46b898a824f0474003812709e21ed41ce800b0bb20b6c1768ac505fe05d2093c13f023a052c47d80070242002c93b812702f60c3c3ce91308297076c0df81e1039d049e2b78d15029649144c24007800e049a0f1c3d70429075e2f68012805300a40c88232831b0c1c05889ed0cc6096419387631d3d001e00385ab031a0424041836d023a04e4301829306b1074e64387b4831b063494482b8831b001c60a811d031a24ec892865b0f6d06360c682488393063c07e816e83670ebc0c5c10101f6062a093cc15024e04740c6cb7b0015049e60a818c800f30543668007024e040c0c6c2490239049e003808d0d9a305406f8127020203f40e781c9033a05bc01a80551f1e146408e8191032a05448ef917b01aa412c26241278da2049c0c7416981ea081a003c6c30d9a1b44003812782d20472003cc15039e07240c7811b033a03dc06f91e5021604740c8819500b2001c112809112fa217c12284e6800f046c07b80df040a110c3528127054a3abc44c87d70366001a0b4c6d10d9a1b0c60a824902d2078c0db810103e6037a0b4c6cd182a092436886c3031a075c116810101be040c0b48287044a088c0e941f3982a047401486a5020604240f181f3036e05b4119844300b208aa181c091009508ae121828707120894115813706063d4c30881d11002171c68d4359831e06741e7821485d70ecc175433d842a1d7470a432b88060dbc09c4321894e04e2151cf3511b106ce062801283530eec09c402b8056043a06fc46900fa25740d9807d12ba060c3428469035209d406f87b503f601f44b280130e2e25742888747196e4b144a9855712f63d3c84b850b119e36fc4ab41a98026037c234807d12ba07ec4b285110546254c0c18685258a155c0d4811c85471d1c03e895d05460c8206fc013067a11a403e896506b2155c4ae88d31efe256c2a481830d0a0cac0b0895901be04fc222807d202a035c0988915023a04e4242929286b301f44ae8183258a1a1219ec315196e0ae2195c46900fa259438b895d0a221d1c26e92f312ae232c220831a8643060c34242f788ce11fc17b421d80fa2672092c21d028e0f441e78125026e243c366812083f701f419089a3190e07ea190c18309550c7603e8a3484a3094413742e7832a064c130c29d0239066621c88e904c20c740908321047a04740cc810312620b9a0ccc261085e0c7414c808f02c60662190c1210a8214dc29e853106550c76130808f14810b9e1c3800a853310e41b4426184c223a41c84261887209841aa84b5010e3ba2130c439085210dc2a280051252091a11dc083027105ae1ac815b880604e2018c52d0a7e0832009c031067a01f42e881890306258496589a48007004c00187b5063900c611d82e700fa00c44d2843f190e189a018c07d134a056c01883210be500c6018835d0ba20b9c03e89e502d6128c37f84dd05322942018c35d0ba210fc173807d13ca0c842f980311492137437f84a304c10c86190835c80630b9c35287b71d6a00c20adc5d100fa269421f82e702b617cc23b8c870d3e1f6214cc37902c21d0423b856f087e106c14c8aef0ebe2f1c4348847229e437a0adc07d134a321c03e89a506ba0b9c4f28a4902b64bcc38e883482b7233c4388f330ba20b9c03e89e51492137437f856f072611e44b085d10ade19c41b0813f0ebe14240ad43938ce22f1c3af83619f9e0e4a1aec5d105ce01f44f28139190e11c42878a4906ca0d7463385230a3a1e521aec847109621a446691570a3e458a151c16106e20a8c0dd433d80fa28c2190c5d1094e098217bd06b02710b9e03e82e685eb1a541bb920d12ed0b9e962835c847701f417341df8476077a175c3250da20dba128d10121ce17642db8598846b05a4128823484a717ac141889d161105ae03e833c827304e417a81890d7504e650b82eb027201f46438a1a827301f435d818912aa1aec0c1807d0cfe04e447b839525124b2c50880b50ad2283a09cc07d142a1aec0c1867f190e01f435d81390312255209cca1702724b2c1e041398d76285c288807d141e0f040b58253078a1c5c50c83cd141a13748d989db10d24914190881d210e27f414d813906c20bda1e6c74700fa0c6c37783cd196e27f21e6c7170d76144403e8fef11523ccc96292f313b50f1603e8a1a8783061433f42538cfe01f45098c8704a627f403e8a1b0a860462129c07d190e286c50988f70ea60d843c981b3072a28420adc86902b617cc253807d1486214c3388183134a3f7c7ec87db0fd6047c4018a310ebe43048d985490dde1bd451284c30e420e5c11b415b80fa290c338912b144a060c4d28fcf0fb61d143af411d954a01f43c7818912960f141e089c109f226f42888717079a232c467887510e204744dd83d304a626d44df854d151e455c13a8803136104761e688cf10e2233445088cb10ea1e3c288807d0312252c1e2811d0782270427c866d0506)))) (q (q (q (ReplayFast.packedGroup 6 0x164c43180cb16b2042a08bc0d90b0e3ce409040d981b2048200bc121002e0366320863d0265005e09086170b1e164c2c38017106e061c09088370eda27b41a8401781760bcc0908433001e019430c85930c72218c050809b01b24224254400f80ca048430b86190b1e164c2c38017001e12ec08b81b1066a217c15381b31dee1ec45bc8a33038a0b0413a41b3802e161c0cf82f316b6048421d85930b0e163c08b81ad201215820d8c58f0b26161c32088ad1291045e41b88391291019609086170b2600f40328017022e0cd2032c03d01760bcc2c986fd06ee00f4090858f0b26161c032863d106e20e40c6c18d030d0196179803d0b2602ec32c826f033e163c2c3812100261ca409987b3113e218c0fd8b5900ca047479c85ed0442313495b40bb8242185c05d82b8835b449449d8646833f0bcc134418f99724a0c6c641258242012c0fc40bf80fa265a025c0bf067e0484048897f06d2012a05fc0bf024a02fc1c6811b017e321c03e818e824b1edc03f40d582c20ae205fc11b06aa048400287470eaa06c40d68139024a06841eb83d1053e0c8c05f87050e023aa446085d5038102fe09080910e8e1d541aa82ff033e03541bf87e503f60414174832921fa02fa092c12520c203520d6c1b1024202441b481b300820c6405881fb094606b40ff890304063cb403841b383620484048806902360d5400281b30fca0aa40db8403037e1c1446083d5038306b476e859b0f521dbc4a841bf80d2046c0d881b3024202443f281fb03421d1c3aa820f033e1ed409780bf817e12fc08e8289043106de09080910fca07a424e81bf05d20ca40db41bf80fe0d5409080050ede4a6c0dbc387047906ce3a38355000a035438287010366109425181b598960ae20d9c1210e8e0cc42af835506d2136c21e840310c222f448e85d313221ed20d8c1210e8e01a408d83690362066415e831b03421c1438081b302723fac25088b5116e24720d9c3d707a20a7c369832283630484048811b03d202c402081a10362046c0908091016201040d081e906460f4447681388363129c09c83d7053e1b4c03f41ad8f6a01fa0d0c263042e098c1098d7e833b0f5c19e8209042e37620c8c5110a1a28da0c7c3490a35062e70883d71c3105fe03e89de80a723ec3da8f2d00a505be03e834c82ab198c4a0874302a905b62028138820f27b408382bf021610cc31c894701621d8c98482a282d320a40a6846d029701f451641478a6600140da41378e860352093c001031e0c8c1058e7b028d04960208eed03b5046e003802681ab157c10840ab83061c52039c5b10d9e128c6b240618abe0b0a021c4a1027100de3a08210805b05bc0f1819c80530b8410d401583b20e2c6ae400b909e1eca003c015024e001c1b4811d03c200b40058103021201dc0118051006e010c36381c10052303411840438dae08140f38b2103bd00de33486d7054a2c840398373046a0754121817e804704fc151400b805a005408e81e1000e0da4093800b181a008c01b8017027a402402180a520a20cac08286cb073e0a8c028c42703060aea021c8e9129212941954037802a04740f08007024e002c0119241005a30341b48037035a23a4158804306262b2c19584ed063e072c0098105081203143484037802a04740f08007024e002c011802d181a0da400080a5013600dc09c827f065604140554037894e13a2011c02d000e049c00a811d001630340f083690da6242c1718ad9021602942228023004a22440308013018a087401b85191fee04d484440378e2a04e413f82550d22145c26b400b82420924369800a805b00b400382ad002a00b4052811d03c2001c1b48127043e00dc36986c705c63f643518013018a0144081808304a1014638a90ad0a42402410e851920c61a4412a8138806f00b410f8015014a04740f0800706d2049c000803700a2041425381390157004c06285f1033a04dc0b6809703410146351832b2012414201bc127002a001c01b811d06d204240418fd90272004c06285f1043a1f0c23881b6805b005408e81e1000e0da40938001005a242c0d688e900a20424041813906b2082c181812480a3005408e81e1005a06c42be88e9035a242c093832b020a1b2c2528313128e39ec5ad402d802a04740f08127000e048404880b1094a00b40058127000e047400a81e10242024405884a5005a1b1c0cc84db06d20d5412382cd020601441398855027a055c27390c3061a2e6a028c5d924da2e6a016c121005223ac36b4015857204fc2b7802d006a047406f8127000e0da400a90e100a2093c2758f8f21e2146425080ab02361b1c86183eb07ea403c1e585e30f3a03543d98b9d046d046e0db8101033902ae7c784a106d2093c2f386d70fce349c2f1819111c625e2028c13f023a037c151807b0272014436981bf00b717c4009405180a205a40c74051820203dc08d402d823a037c093802d008200f4028813f0571014648a813900d6004c2f881a10da606ca016c0df024e0ae4028813f002a02ac0a5802d0da6062a016c127023a001c02d802d0dae10bc14881ce80b7259c02d4015802a0234151418b831607220f9c88d0545002e0059277021507860938007006a00fc124800b02421b4c93b91e483b70cec09041cf82de085407e818f09421b4c09c83d7033906fe0ce80f502d9) (ReplayFast.packedGroup 6 0x20e35287b680ff19d49614037803a157c32d803680e700743a18837042101861578000807700bc02390511dda00ec28a8193003a42248048159004a04fc04d82b8809f15b439185048077011c2e191451e5e007411482c2805f00ec01785c320a245147bf881a805f00ec00e802f0b7e404478a8f7f0cae013c3228056809f0074027402f805e10d40a984d4805f00ec00e802f009f020c18b402f877a408200ec02f0122013c00e897e805f013c0308035003a048401781e9015223a42098feb056d00be030834b00e6013c00e802f049a01fc3a080da80ff1ed4039c061005e024a037c6cd01810186027801d124601bc030406d921e021c09c828b0a7a14ec5f88bf5079e27da027c04f003a01cc03f806d03d210ac0da4073809e01cc00e802f011e1db404e81e906fa006432a842b164a1ed42b68695097a0cbc43b409d803a190c0f4408f8e8e013c00e802f06aa0484123808f0c4a03542a2408f809e04841238355005e0b0c3a38073003a24f40478121057209840b0837511f205e2047c24706aa048449e87b50d2a0ddc06a8122809f00740f4803f014601cc08d801d013a02c4002804f0ec610cc05488f304f6023c0cf8087015e27ca027c09d023602f400e80df01f6027408d80bd007e007406f80f111e6013a058d0b910b60682051c01d0aea30541804073803a02c40f48575016201cc08d802f017a028c1428210816301cc0d840a39216231c29f88e91fd6067409c409d803a15d2049c747041901360268b2502d501ce3278061803a07a2024c40302720124030818b192501861e783d9192101262018049027101362018139023601340e2806107a232541098c7280c32874709404d880604e408d804d00c20f64504818a80c3282c08d404d879e0f5c01040499c3232541e88e12803b0074024804d024200fc4a3812106d200bc3a382c3035a0cd2026c01d0366012600e813300960b84030401d805e00740248109006a01343278747182a01cc25d816303863c6412f8083015d01ce04e801d10a901be60a8018809b012401a80b1060e30540178259064e3a7c3b1818680930074017807302720124048896f200a01343f28e7b00de0b3400980c1018a1db43e1821d0e2a13645d9869080df0074024804d1cf602443f2874712de186c0178d65128220642d885b904c2095c12d906520e20d42026c01d009202443a3896f023610cc051810b0cb212ec0b181171e3100761be801c809301cc1b6804d0092193c058803f01821b34368816a809301cc1b68139023601bc219804900e604e40fd806f0032004c2f580a3005e10cc0a390b90caa0db43b6810705be004c06284d90d22242c146883280df07ec0268073023602c44a0803f0272004c8f985eb1a810136006809d009a30540c6404d95b20274039836d0272046c01786490da2004c0378333009a03144f780930d220e643044093805e32cc27b87471d3d01ce0398439171e01042dd801d01620c1c049808f15b2129c0aa4073836e16c40e480910c3625bc039810b11f223d42cd8c15023a007c36687b4839306dc485818700321b3448841b7880610cc253894121f60b9c0e481b70ec61d0c2de8186836f10cc01781cb010e06da0e5c02f04b20c9c259893f12290726201843321f6024418387e5122907166c182131c31070621683b8837f10bc78a41b7807e42e400284b2835b0b5448d41a1805e0b0a0cfc4c1081e463a08bc0050da900be01781168263122c240814c805f305409884670abe14b4017807f06d204840f48949128e25f404880250236042c19f80410342067c1e885ab128a04e2017c13108ce157c3b9802f0672061c0f4897d03f643240b4419f82d223d406882f70c11049e09383231cf606dc10b824a8263157c0f4819f03f60a342af81170ee61de407983870682383c13a81311cf606b2098c187060e0ca409882e8822f06c42af8e7b022e06b413a41b78622092a0d6c2cf066d067e2af81ad0182067c73d8779060106b62ae855f0ee606b40d9ce7b0363046c02586d4835b048482881ad04961d6409341ad8212129c369811b017a04e40ce88c6833f030460a820e81ff01f4522818303121bc406f80ff144e067c4f38c8725961f0426e871a833f060c96286f081ff060c37892c503061bc40c480df01fe4b2c38d40ff81fe279c388819f0272094c009419f81fe1c4423b870313ce062406f81830de20b940418fdf1f9e128c08f862f147903fe0c480df03061bc417288970e36067c25288e505b2029407f84710272200c09940ff81fe2c94191419f83061bc4172818901be225c38d8a27190e1f0426e92c513cd04ce36a811a801f07e400741178682046a08ac0fb01e2335a06cc0ef0571032e28c8138817706ac326812080cb387c1c58114801f04842bf85870b26163c05d8065001e032c44f8357106e036408487b7022d036617980d904de161c0cf889b0176042c06cc57f0b0e164c00780cb024206b42c7889f106e0d5c03280d9022f41945e540d98b26163c0908587106e227c3db40cb801e02ec2c785930b0e048406c808d035a041406588ad0162010457586cd02d5032e06c80bb020a03fc17980cb001e067c0fd8367047e2d9c1bb826c81b3003c179801786ee09c2007c0d903f6005c1798117001e03fc1b3823e801f02ec00b800f05e6)) (q (ReplayFast.packedGroup 6 0x7c5b583690242166401c81f7010a141400586e1228a0842042cb490a06085c045405380820054078804f1e2a12d4056914b023a00a42c685d902aa2d2400f87b52376014c3db879b228a044a027c041023a0054078804f0b5a116c0e585d522be194c25a8085014a0014122806b004209540a88178809f00a411d81f70532010408e801501e2003c0c6810702d6019c02785fd0b32194c36c80a5085210dc01c8821029e15bc06c414f8a0a151400586e105fd013e0b58107031a0a64014823b0082047400a80f10bb2055400f87b500a61edc3cd855f009d019e27b84bb097200942cc81c700ce055400f825d00a505260aa81fa809f07dc12e89eb1042013a08ad009004903c62dd85b500e1005600a811c808b2e3c0904015801a06c40d68029053a00340d68015008a1d3c08a4045808a00543688192808b00a400681b1002a07ec14a804503ae3552022c00d035a06c400a81fb052a01140eb8c94808b00a400680f102c606b40d88221002a07ec14a8149032e003c2178249008a079468382c1032609d42dd865d1efe06fa0a4cbf9170207945954045808a005400681b102c606b4078802904c2064c11081c1096a053a031c1890c15005600a800d035a06c40148260802b003403181b7029212d400a811d033a067c10281b102c606b407880290366003c0c78f5d228a197412041b3832e15bc2b68bd902de0d8c52b8c32831f12d4110814f898a04d418a4063802a0034102819f0362018c0a7919f04bd053e006819f00c60114865919f06a615f427e811d001a08140fd819d0362058c0d680f10052088412481211d9a0dec2828ec3070e053a031c00d037e063c2be81d100c6084a00ac00d033e16fc00a91b8831f0c241094015801a067c7978205036206b40788029044a04740fd87b70526005464d81e5031d065e26291c6801b10bc02081cf001a080401481b30326072425a8f23032e04241308517165a419480481ef0049090626a825e844b1c1c7e241cf805201040d9812081bb073c08580dd224100360068224840308040228225813606cc0c94201808a06cc0c98045085e02b42c08f23036600a408482610402090417e82d0840300a41308045015a161409081f50392131c25a81af0a6a471a0c9c029085e064a0d9c5bb0485064e09080410401045608a876a805300a47814047836607ea014c02904d2414409a85c3008e02b401d8193002603fc3ad81890406084c8048141044900a6170826920a23e5c298813f04d2414409a85c3008e02b406a8159150201ec46b85e1059e0cdc014425f83f61edc12f839c84db223c18d4269888a027c2e1804704aa064c0128141131209440e5924123a63d7a131c48f08f6052a12fc11d01fe004c2f68e9084b70e6c64b4091812202a20c8c1fb0f6e0cb203ec07d0321096603e8a2a84af01f451b41a380fa24320cdc07d121102160d181fb00e6066c07f86d50109066e0d181fb014a047414a807301fe09d483b80130dee0d140cd41a38b1215f403986572582068c038867d0f65068e96080730d8e18aa03fc14b00fe137a039c01d014a004c18a8185196e068a008c55f002200dc8ce807281731cb445488050312052c05c842684ab032c28b81ca841f00dc3da820e84a72fd45fe86a918010946040825081af035c119425180f60092126c07b0045092e296853f0421085e0a08216848f0ed40b6424588ea122c0a54243885a02b20dcc4270372137a11fc0a1015908f606880de847710e409042378dba07ea100c091167d071610081fa80e301c436b81fa805f07140178138846b4a540094233881e069a02cc05901dd01fe7c1807e8463001c0794179917214140778178845b06a40ce8462845708140fd411f8e2e152c8c98c7f023e084a112c09b0049088e29080248437007405242198ca607ea10bc0c50a09084e065820302b1083610180de84170aac0fd41a181aa0684269420982723ec40e141a78352117a077c0ef034d081e0778506839f03bc2b8410b81de073a054c0ef0151039607780e481cf03bc07340e981de03a206fc10b01bd067e0cf80de833b067406f42058642037a03cc07901bd080e11d80de814b029406f4201893e037a082c10501bd042608480de81a7034c06f40cf819e037a081c10301bd032606480de819b033406f40d181a2037a061c0c301bd026e04d80de8143028406f407780ee037a063c0c701bd023e12d808e80ff0dac03f41478a52051a09bc1d9026d07fe00e863483f307542c541bf808206fa008c01d002107a600e82ca83cf00744c641e38b6e474a0f0c01d0c25077e00e892083b7007449241d9803a196a0eac01d0ca1073e1e484ae83970f241d841c987920eb209cc407027107161ff81388387100409c41b7874e04e20dac495027106ce24d813883630fbc09c41ad87e204e20d0c3a10271067e2518138833b127409c418d87e604e20c5c3e9027105e61f2813882d70f8c09c416387c204e20aac5f7027105261d2813882470e8c09c411b8bf204e208bc3e70271041e1fa813881f70fec09c40f187da04e206dc3f9027101e603c813880f701ec09c4081810204e206ac515027103161df8138817b01f44ff40b180fa2802057c07d11c1028e03e88fc813b01f447f409380fa2402047c35f0af1021e1a4811a800700743a381490005) (ReplayFast.packedGroup 6 0x96a005c0371ec6002c295400f823a00dc052800f052203f470f4019823600dc2fd84db0032156c1d581a113de3a7c096872680330014539870f0e161afc1708597018222fa007c11d001e326a008c0a5023a0a54002808301e600dc002818f002207bc04081b3014a047414a80ff068a09d49628c87088a035c0c64011823a00140f780830196063c09f8cb7258a056430e81e3003d003e14880a48017001401b81990052014c11d81fd0f66002c7b1400583b2008410281d9006e003c03880050042157c1be807310f2004421e80670061004603980050e0e007413481f50089003e010837d00e6003c2e9801103a2223a008c1d90abe0df401b82110f8e04da007c0050042007401b81d9014e157c052800f087a092c2079241023a07bc14a826300e60acc0ec801d006e106c73b8d5321023842002c1e100e600dc00e81d9014e008400880430baa174c009924103b61d8400c81ed0dde029414b82530bae403c2f38005037e02e41ad87ab05e2312c1b1404383b2157c1618021038e004601081d90abe0df4039801d006e01c40218011111e104417982690879010e0ec803700e200840528297009e010c9468012809f0084349806703b5010e2ee85db003a00dc01080a5052e027c053837d04c603645fa80cb07950086052802105220472010c01d006e076403980a7000a0df4021804f00b2049401081f90f8e1d0a010c037014a17540a481f7023a01ac122802117ea055c0bc4059803a00dc0ec8073014e157c02c404f803a00dc0ec8073014e157c027805984d210f4920824a809f010c0ec820b0abe0df403980a503b60b0c09e87070ec2073c027888f029203640d2807e809f00740fe8018808700dc0ec823700e2082c00e837d00e6029408e804303d203d406d888f03f21d0c12585fb035602ec091808f048a24d2021c0a5003a00dc0ec811d00e20df4039831316aa010c02482690539010e06c815302a240546f9824e806f029402b811d006e010c035819f009e0a440538059018a016c64a40c5814a04740278037033e03642f1928880b3047414885e702ba03ec06c80590bc6368c7d08192806f029408e8291086610c40fd803701fe031404180eb038e06b44f79076818b015c052811d009e0a4401b80c5031a15b408580cb0866029c0fd80dd02da140427f84f3130a0a74920820081bb0294062810b023a00dc07240c5806e029408e8291036a07bc0b1403781d206d40f78037023a03a40da85ef014a0a440338e26806f03a40da807308660da402b811d014e029401b81ef0e020654062868f01b2037407740e980e600140528057023a013c148843306d210c4053809f0216032c10780c5040a072c0e081d1032a071c53182170e8206c441090c313d6074c074421780ce05bc717420f81b2178c126407f83121f8403f842683f7015c00a40fb81f607ea0c6c6a50319058e3528162829f1a940a741918d4a0642029c05303f50816352820e81bb1a9406e42018d4a097a0fcc26d03f50046352801082171a9408540038d4a000a0fbd15f03f505be352816e83df1a9422d411b823607ea021c04303f5074e35281d283d347dc0fd40bb817607ea0f3c2eb03f506660cc81fa818303040fd406f80de07ea0f2c6a505f1077e0f481fa83bb1a940f341d583aa07ea0ebc1f903f507463528f2c839f0c2c0fd41cb8d4a44720e4d2c103f5071e35282ec83831a9447d41bf8d4a38d20dec6a5237906de81581fa83671a948ed41b18d4a09e20d6c6a51ffd067e24b81fa832f1a9434f418b8f5a07ea0aec6d303f5055636481fa827b1b1c0fd41178d8207ea083c68903f503d634081fa81b71a1c0fd40898d9a07ea033c6a50f69013e05280db01ea031402780430da601ac1488c9a809f036c07a80c508b6036c07a80c500e6001402b843306d2029c218809f0196045c1078f2d032a0bb402785d92482022400f80670ec2208428240c580e6041c0fd81d7014a015c2198369014e027c00a8f27019605b40628222820f0294021806b00b60a4464a40f5814a036c07a804300b603ee035829119361b4c64a40f580ae03fc0528433086200540fd829500261edc2f680eb1c4e16cc47d8fff13de1c32075c0271c5a1d5c71840db81b603fc05281df01b1036e02b80db03ea022206dc75301b6015c05380a5043e03ec02c826f04d603ac08386cb03ba004c2f880f51c4d041e3a981fb052a17bc713879f0f6103ee3a980e5814a010c07d81fb052a041a06dc43306d2015c0538431013e0294127857709d6015409e80ef0e66010c0da80db031607ec072850502ba05543db845d037906563828072832706240dc418d8f620632073cc8701b101767c091a900ba039a0c7c0d9014906360b7927c82f322e4077415589ea05520b5d2c501b1058e0fd80130f6e48220aac4fb2609053e0fd80130f6e229a090ce1719360f5c7134113869203fa083c0130f6e3f4a059c01d01fe0d241184057803a015a052c0a50436015a045c0cf2005021e06582030385015e04380fe80a7194c36c404f8baa17f201cc3c3019a117a007c11d002a03c4014800f0082013c8a58f15015a12d40c6816b00a600e40ca8599010a13f40ca84b501664b542b6800504ea0c5417e86ed058e015c3d9408591461ba437082b509963e5c18a403982d60634014800f1692))) (q (q (ReplayFast.packedGroup 6 0x2400a8517210a1bbc9678acb01fe32d413a400f801e001400680070fc20534005836508ae03fc00e83990aa2119c0d1819b00020a0422482350a461cfc39e867300223e2c395885714ce2112008c01d002a1be437d887d10460d3c10a400f800a00340a68001119620fc1ef811c8017002c0068426801705ac0004009803a411407f40078012002c003400d83120002005c001250e041c09783790e9a006c02e4009800203640b0813f070205da003c0d9000300140078001000e00240c5801301fe1d6c03a854d0e2a14440348203075211f408e886d0be220fc7b78cae8013001c000800901fe002c08480008017001403286090406004c23e875a80130014000800f03aa042489281d70392008411c85ac800f0004007810323510006007869d00ae000411580a101be02340078033000208ac00980df016a001c00281850f86182410e8511006246ca003c0010456010c06f40018002015c00880090016001c113400b800a16d411f4009800a00442f3800100ae002400685b5001602b2004c38b070e003c7018e170f3e0022008c0010022099401580128023015c007802904c2003400880df04ce1594083808d00be32dc0764001872e000401180070649008e00083970046003c1c5838302421e7c0098025005717c408e4001801e179c01680010716326c1e8806502aa002601280128003001401683970046003c3c6838501e6079c071810d02aa00040f88013020a061407c8097025239ec05b802b0012043a016c00f027a004c2f38025800a06149069287017e1c543e187190a96202a011c387071203cc1d7815d0059004600280f1047d003e008800f0129002e050803f008204cc025800b0099003e008860b001e030c06780c9084e00dc0508025004643c201bc2770165008e0028011001e033c3f0842706ca03440a58675046a232c40f80b5029a233442585950816113c1da84e302e60324061860b004a12ec2258467129e05c48928023006e032c1044037800a15bc06a83cb038604e42ea85b50052132c1a383050dcd008e7bd829b11be0bec26f400f80221f84008803720060014305800f029611cc0a68427007a03fc39b8adb008a247c059400f838a003c01a8145004605d42a08038807b0014305814d003a004c38b80451c1a00f40a540458456037c01a809b00f207ca01ec00f006a026c0be40378022025200cd29d0469004600280110c124a24002801100320444514869b016a00dc06180cf019227741b28675046a2334467884b10e204fc65b803d035e084c238900c807b001409f854f22ae084c01e802502560c5201bc005002202aa00cc0050022006406886088033071400880df006a0062011c14505450066002869b0c1201dc01140118a96006400881830b06008423e811d2526004a008c0190f72006400880d306c60714028910b00860ea44348f33006d010e00280cd018e06a410180cb010e04e402081151abd00de11a866910da21d400985110e2e113407f81d5249e01c2008c0190022060c10e4019811600640e280d1001e00d401b83a910d23ccc09f8a8100ee05ec2a0802306b611843338669046900de06880208033004404e831d0032008404680c9027e084c01e81af004a09640958275023e004a00cc01102fe0c749448005075221a4799847d06ca02340828cb70162006476c852d0a820264886834701fe077c164812700520b5c96b8ed280331c7405180930ade152c23e850f075242ec86283c710d621b429187350e7a058407f884310ea2bbc00e825900260e647eb8a67083d0046235854b003202d4008822b0062158c288801280630044235854b10d221ac42388431fe221341da8397010d0066235840b0a96008428783a9076e21a4435886d108e210c43a844700322134211838f073204240c19289000a18a41b480af0b061a440ff90090a2e028404d80250282056409a82750026150c38b87310de6421200cc50f00310086115820c80330ea4436883f10d6210c434884708fa152c205801120ba108c05a86690c52037c7e88070802304ec2ca400f838a08f2005c06f0095001601b800b001e001410c8031046d0016002800f013e029c0c782a1111a3a8a002c011000a00dc05280210032098c14b8e1e8033063c0528297003100863cf87ae8033103c002800f001600dc052841b06f21ebc7138e1f0d6612342478e2d0fc208a421c80e106e208cc2138d5d1c2e137c05a81670e95004601b800b00e2003c10c80050321003e0088037001e0664005815b00f60294040806301b224ec01140118022003c0cc800b006e00641a4835880330a2c0524011800a03fa007c0370016003c03080050225003e01b80a5051e002c21c8049006a02440078187000a020a007c037014a0a3c0058439009200d4215843b03ba051c03686171d3e02a2005c00501fe0294008800b001e00c40c780210ade040407b85d3022e302466b80eb19e600d402a80ef003100c600287b3190e063a010c00f0016004401b80a5020203dc029893b19ad003e01b80a5000a003c3d9811d0522387a007c0a5002203640078b37027a37b2007c00b14c2029403180d9023a003c01a8590801f00dc05282910326367a005c011000a003c3d9813d031e37b418a808906d2047407f80a5052205843a683790376002c169811b00d6) (ReplayFast.packedGroup 5 0x1a011c2c5000d00868268006803f3b04003401da1be001a00cc40b000d00462a58006800b006c0088019034e1504540801f06861f0c00c822d0cd206a400240198686034436280430023047402280070042009402d8e18800b032c003801d0a96004c008923101fe21bc00288a10bce003200ac139002a05b2003c01b002203fc00c80071efe0c52003c03f0062034401e80190082001c0118bc710da21d40098509005a0472018d289007d006665b803e80231d4c000c00101fe0064008801f01d500060188000803f009408e4019800216cc0228019023a006c83b85d905c2080c008801e8003000408e401b8312001c00d801301ce1f840b5842706ca00cc08e4001829e0002001c003000100be0b78000800b0014017404583de000201dc0050075010600280bc807f0014304403d800200140b4403983ca000201bc001000a105a01acead000100ce3fd80008063000400281bc805b14940004029832e0002012c2930001008e0028a1e804311fc000401d8906000200dc4870001006679e80008023020c000400f8cde0002006c6bd0001002e14180008013019c0004007800a0532000c007023a0014000800f0262002400582811c3e0004035822f027a324c70e8b29006a4554077805519a5001e000800f01b2002c00680070fc20d94140811d002617c413e8e0706e2137a007c0050012002c00680070fc205343058001001e11bc0a581a90196004426f8019005e04e407f811d03020b743e18275027e057c222825080330014006801109be032c0a68001001e11bc0a581a9001206dc2b5860b00160a0411780070236052408e8599030206e425c87c3027e14145ce801b00320c5200dc005001a182c0a68001001e11bc0a581a9001206dc08d81490b32032c25c856b002206043e1813f0a0a1ba40038b9d00ae070c014808521960ad200cc11d0026179c0348cf303d62b2c3fb807d11623f5a008c005019600340a68001001e11bc0a581a9001206dc2b5860b0286004408d814911464a042cc4011800a0024006814d0002003c237814b0196004c0d4800b000e1f841b2802f01fe32d408c400f800a0034007814b035200240db800101b215bc305800b050208bc0038e1f17ea1ecc065813f005e141408d8149114604740e681b91b3d003e002800b001a001c3f08365029a003c0004009800a002c00680070fc20d940a6800108ce0024023814b001f19d40b284e10031002600980050002081c005800d000e1f841b28513001e095c25a8009202e112407f87350aba06043e1813f1f5a407c80a4009800a119c005800d000e1f841b2814d1192232c4218ea110ea)) (q (ReplayFast.packedGroup 2 0x21bc4238843114200942c180170576002c007800d0042179c1da8014802f015c00c801103ea008c00b80b5003a19a417a401780ae000401d837703ea005c13586690072091c0104025803200d408e4009803604fc80a9087190e034401780290012009c1c58e2e800b0674002401780ae07d400b40078752) (q (ReplayFast.packedGroup 1 0x243e186c5000a001c287886d10ea004c0158fd7017e000c348801f0231001600487c3006e006c065820300ae006c002821d0022004c918886910d6) (ReplayFast.packedGroup 0 0x3430002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29309 : (runProg 6 (evenMask 217) (s29309,get4 s29309 0) p29309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h64 h70 h76 h78 h84 h88 h92 h93 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R Z5131 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1885,(R Z6482 u88 88),Z1885,Z1885⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7659 u64 64) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z182 76),Z3794,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u32 Z1209 32),Z5301,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2062,(R Z6805 u64 64),Z2062,Z2062⟩,⟨Z2817,Z7837,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z373 16),(R Z4163 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u92 Z1390 92),(R Z5831 u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2239 107),(R Z7227 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2979⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4884 u112 112),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1618,(R Z6302 u88 88),Z1618,Z1618⟩,⟨(R u113 Z2508 113),(R Z7473 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R (R Z5167 u78 78) u112 112),Z1128,Z1128⟩,⟨(R Z1965 u6 6),Z6592,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2720 113),(R Z7678 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3829,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1279 u29 29),(R Z5389 u84 84),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2087,Z6849,Z2087,Z2087⟩,Z2838⟩,⟨⟨Z478,(R Z4234 u112 112),Z478,Z478⟩,⟨(R u93 Z1498 93),Z5964,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2307 45),Z7281,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z904,(R (R Z5068 u78 78) u112 112),Z904,Z904⟩,⟨Z1768,(R Z6348 u64 64),Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R Z7507 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3248⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1157,(R (R Z5183 u78 78) u112 112),Z1157,Z1157⟩,⟨Z2003,Z6660,Z2003,Z2003⟩,⟨Z2764,Z7723,Z2764,Z2764⟩⟩,⟨⟨Z325,Z3876,Z325,Z325⟩,⟨Z1324,(R Z5449 u112 112),Z1324,Z1324⟩,⟨Z2176,(R Z7052 u64 64),Z2176,Z2176⟩,Z2867⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4702 u112 112),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u32 Z1530 32),(R Z6028 u64 64),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2326 109),Z7418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z960,(R (R Z5087 u78 78) u84 84),Z960,Z960⟩,⟨(R u107 Z1827 107),(R Z6404 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z7576 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,(R (R Z5205 u84 84) u124 124),Z1190,Z1190⟩,⟨Z2046,Z6742,Z2046,Z2046⟩,⟨Z2783,Z7791,Z2783,Z2783⟩⟩,⟨⟨Z346,(R Z4121 u78 78),Z346,Z346⟩,⟨(R u92 Z1348 92),Z5639,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2222 43),Z7142,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4765 u78 78) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u32 Z1579 32),Z6174,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7438,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3185⟩,⟨⟨Z1001,(R (R Z5110 u78 78) u112 112),Z1001,Z1001⟩,⟨Z1864,Z6442,Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z7622 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1097,(R (R Z5135 u78 78) u124 124),Z1097,Z1097⟩,⟨Z1889,(R (R Z6490 u64 64) u88 88),Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R Z7663 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3810,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1214,(R Z5306 u112 112),Z1214,Z1214⟩,⟨Z2066,Z6814,Z2066,Z2066⟩,⟨Z2821,Z7843,Z2821,Z2821⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4169 u78 78) u112 112),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u92 Z1394 92),(R (R Z5844 u112 112) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2243 43),(R Z7234 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2992⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (R Z4895 u112 112) u124 124),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 (R u16 Z1633 16) 32),Z6314,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2512 113),(R Z7478 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1140 70),(R Z5171 u78 78),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1976 70),(R Z6600 u64 64),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2734,(R Z7682 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3858,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5398 u84 84) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2096 u112 112),(R Z6855 u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2843⟩,⟨⟨(R Z485 u12 12),(R (R Z4296 u84 84) u112 112),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1503 93),Z5980,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2313 109),(R Z7399 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3047 u124 124)⟩,⟨⟨Z908,(R Z5072 u78 78),Z908,Z908⟩,⟨Z1774,Z6366,Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z7536,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3262⟩⟩,⟨⟨⟨Z88,Z3682,Z88,Z88⟩,⟨Z1161,(R (R Z5187 u78 78) u124 124),Z1161,Z1161⟩,⟨Z2018,Z6682,Z2018,Z2018⟩,⟨Z2771,Z7772,Z2771,Z2771⟩⟩,⟨⟨Z331,Z3882,Z331,Z331⟩,⟨(R Z1330 u28 28),(R (R Z5500 u112 112) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2197,(R Z7094 u64 64),Z2197,Z2197⟩,Z2872⟩,⟨⟨(R u107 Z556 107),(R Z4751 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 Z1534 32),Z6120,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2330 45),(R Z7422 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z982,(R Z5094 u78 78),Z982,Z982⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z7599,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1194,Z5229,Z1194,Z1194⟩,⟨Z2050,Z6780,Z2050,Z2050⟩,⟨Z2787,(R Z7796 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z350,(R (R Z4128 u78 78) u84 84),Z350,Z350⟩,⟨Z1358,(R Z5647 u124 124),Z1358,Z1358⟩,⟨(R u107 Z2226 107),(R Z7190 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z687 16),Z4771,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1589,(R Z6186 u88 88),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7453,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3191⟩,⟨⟨(R Z1011 u28 28),(R Z5114 u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1870,(R Z6452 u88 88),Z1870,Z1870⟩,⟨Z2637,(R Z7632 u64 64),Z2637,Z2637⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R Z5159 u78 78),Z1104,Z1104⟩,⟨(R u109 Z1924 109),(R Z6530 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R Z7667 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3817,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u32 Z1218 32),(R Z5328 u84 84),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2072,(R Z6822 u88 88),Z2072,Z2072⟩,⟨Z2828,(R Z7848 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z420 1),(R Z4174 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1412,(R (R Z5854 u112 112) u124 124),Z1412,Z1412⟩,⟨(R u43 Z2248 43),Z7242,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6328,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7485 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,(R (R Z5175 u78 78) u124 124),Z1149,Z1149⟩,⟨(R u70 Z1984 70),Z6616,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2749,(R (R Z7687 u64 64) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3862,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨Z1304,(R Z5404 u84 84),Z1304,Z1304⟩,⟨(R Z2101 u112 112),Z6869,(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2850⟩,⟨⟨(R u76 Z499 76),(R Z4404 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1510 93),Z5996,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2317 109),Z7407,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z932 u84 84),(R (R Z5079 u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1781,Z6380,Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R Z7567 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,(R (R Z5191 u78 78) u124 124),Z1167,Z1167⟩,⟨Z2025,Z6690,Z2025,Z2025⟩,⟨Z2775,Z7778,Z2775,Z2775⟩⟩,⟨⟨Z335,Z3886,Z335,Z335⟩,⟨(R u92 Z1336 92),(R Z5554 u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2202,(R Z7109 u88 88),Z2202,Z2202⟩,Z2880⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4755 u78 78),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u93 Z1550 93),Z6140,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2334 45),(R Z7427 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z986 u84 84),(R Z5098 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1850,Z6426,Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z7603,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3359⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3762,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1198 u88 88),(R Z5280 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2054,Z6787,Z2054,Z2054⟩,⟨Z2802,(R Z7811 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u16 Z358 16),(R Z4136 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1377,(R (R Z5699 u112 112) u124 124),Z1377,Z1377⟩,⟨(R u107 Z2230 107),Z7198,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2949⟩,⟨⟨Z764,(R Z4792 u84 84),Z764,Z764⟩,⟨(R u93 Z1610 93),Z6216,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R Z2456 u64 64),Z7458,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3197⟩,⟨⟨(R Z1064 u29 29),(R Z5121 u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1876,(R Z6466 u88 88),Z1876,Z1876⟩,⟨Z2648,(R (R Z7642 u64 64) u88 88),Z2648,Z2648⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,(R Z5163 u78 78),Z1113,Z1113⟩,⟨Z1939,Z6582,Z1939,Z1939⟩,⟨(R u113 Z2713 113),(R Z7673 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3824,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1224,(R Z5336 u84 84),Z1224,Z1224⟩,⟨Z2079,(R Z6827 u88 88),Z2079,Z2079⟩,Z2834⟩,⟨⟨(R u65 Z446 65),(R Z4184 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),Z5859,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7261,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1742,Z6340,Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z7500 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1153,(R Z5179 u78 78),Z1153,Z1153⟩,⟨(R u70 Z1988 70),Z6634,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2757,(R Z7711 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z310,Z3868,Z310,Z310⟩,⟨Z1314,(R (R Z5411 u84 84) u112 112),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2859⟩,⟨⟨Z512,(R Z4656 u112 112),Z512,Z512⟩,⟨(R u93 Z1516 93),Z6008,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2322 109),Z7414,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z941,(R (R (R Z5083 u78 78) u84 84) u112 112),Z941,Z941⟩,⟨(R u43 Z1792 43),Z6392,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),(R Z7572 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1186,(R Z5199 u84 84),Z1186,Z1186⟩,⟨Z2035,(R Z6708 u64 64),Z2035,Z2035⟩,⟨Z2779,(R Z7786 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z342,(R Z4029 u112 112),Z342,Z342⟩,⟨(R u92 Z1344 92),Z5576,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2206,(R Z7127 u64 64),Z2206,Z2206⟩,(R Z2890 u88 88)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4761 u78 78),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6156,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2339 45),(R Z7431 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z993,(R Z5102 u78 78),Z993,Z993⟩,⟨Z1856,Z6434,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z7614,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3412⟩⟩,⟨⟨⟨Z174,Z3769,Z174,Z174⟩,⟨Z1205,(R Z5293 u112 112),Z1205,Z1205⟩,⟨Z2058,(R Z6794 u88 88),Z2058,Z2058⟩,⟨Z2810,Z7828,Z2810,Z2810⟩⟩,⟨⟨Z363,(R Z4158 u78 78),Z363,Z363⟩,⟨(R Z1385 u28 28),(R Z5797 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2235 107),(R Z7215 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2960⟩,⟨⟨(R Z774 u80 80),Z4809,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1614 93),(R Z6232 u64 64),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2495 49),(R Z7467 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3201⟩,⟨⟨Z1072,(R Z5125 u78 78),Z1072,Z1072⟩,⟨Z1881,(R Z6474 u88 88),Z1881,Z1881⟩,⟨Z2666,(R Z7655 u88 88),Z2666,Z2666⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1091,(R Z5132 u78 78),Z1091,Z1091⟩,⟨Z1886,(R Z6484 u88 88),Z1886,Z1886⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7660 u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z185 76),Z3795,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u32 Z1210 32),(R Z5303 u112 112),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2063,(R Z6806 u88 88),Z2063,Z2063⟩,⟨Z2818,(R Z7839 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u70 Z380 70),(R Z4164 u78 78),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u92 Z1391 92),Z5839,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2240 107),(R Z7229 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2989⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4885,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R Z1623 u96 96),(R Z6304 u88 88),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2509 113),Z7474,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1129 70),(R Z5168 u78 78),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z1967 u6 6),(R Z6597 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2725 113),(R Z7679 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3830,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u93 Z1281 93),(R Z5390 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2088,Z6850,Z2088,Z2088⟩,Z2839⟩,⟨⟨Z479,(R Z4235 u112 112),Z479,Z479⟩,⟨(R u93 Z1499 93),Z5972,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2309 45),(R Z7282 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z905,(R Z5069 u78 78),Z905,Z905⟩,⟨Z1769,Z6350,Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,(R (R (R Z5184 u78 78) u112 112) u124 124),Z1158,Z1158⟩,⟨Z2006,Z6674,Z2006,Z2006⟩,⟨Z2768,Z7728,Z2768,Z2768⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨Z1325,Z5484,Z1325,Z1325⟩,⟨Z2177,Z7073,Z2177,Z2177⟩,Z2868⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4704 u112 112),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u32 Z1531 32),Z6102,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2327 109),Z7419,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z979,(R Z5088 u78 78),Z979,Z979⟩,⟨(R u107 Z1828 107),Z6406,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1191,(R Z5207 u84 84),Z1191,Z1191⟩,⟨Z2047,(R Z6747 u64 64),Z2047,Z2047⟩,⟨Z2784,Z7792,Z2784,Z2784⟩⟩,⟨⟨Z347,(R Z4122 u78 78),Z347,Z347⟩,⟨(R u92 Z1349 92),Z5641,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2223 43),(R Z7144 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4766 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 Z1580 32),Z6176,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7440,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3186⟩,⟨⟨Z1002,(R Z5111 u78 78),Z1002,Z1002⟩,⟨Z1866,Z6444,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z7623,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R Z5137 u78 78),Z1099,Z1099⟩,⟨(R u45 Z1892 45),(R (R Z6492 u64 64) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2686 49),(R Z7664 u88 88),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3811,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),(R Z5307 u124 124),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2067,(R Z6817 u64 64),Z2067,Z2067⟩,⟨Z2822,Z7844,Z2822,Z2822⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4170 u78 78) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1395 92),(R Z5845 u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2244 43),(R Z7236 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4896 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 (R u16 Z1639 16) 32),Z6316,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2513 113),Z7479,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1141 70),(R Z5172 u78 78),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1979 70),Z6604,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2737,(R Z7683 u88 88),Z2737,Z2737⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3859,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u93 Z1292 93),(R Z5399 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2097 u112 112),Z6857,(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2844⟩,⟨⟨(R u76 Z488 76),(R Z4300 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1506 93),(R Z5982 u88 88),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2314 109),Z7402,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z927,(R (R Z5073 u78 78) u84 84),Z927,Z927⟩,⟨Z1775,Z6368,Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R Z7538 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1162,(R Z5188 u78 78),Z1162,Z1162⟩,⟨Z2020,Z6684,Z2020,Z2020⟩,⟨Z2772,(R Z7775 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,⟨(R Z1333 u28 28),(R Z5501 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2199,(R Z7095 u88 88),Z2199,Z2199⟩,Z2874⟩,⟨⟨(R u107 Z557 107),(R (R Z4752 u78 78) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1535 32),(R Z6124 u88 88),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u45 Z2331 45),(R Z7423 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z983 u84 84),(R Z5095 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1840,Z6420,Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z7600,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3352⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨(R Z1195 u88 88),(R Z5230 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,(R Z6781 u88 88),Z2051,Z2051⟩,⟨Z2795,(R Z7807 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z351,(R Z4130 u78 78),Z351,Z351⟩,⟨Z1360,Z5648,Z1360,Z1360⟩,⟨(R u107 Z2227 107),Z7191,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2937 113)⟩,⟨⟨Z724,(R Z4779 u112 112),Z724,Z724⟩,⟨Z1590,(R Z6188 u88 88),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7455,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3193⟩,⟨⟨(R Z1014 u28 28),(R Z5115 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1873,(R Z6458 u88 88),Z1873,Z1873⟩,⟨Z2645,(R Z7635 u88 88),Z2645,Z2645⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,(R (R Z5160 u78 78) u112 112),Z1106,Z1106⟩,⟨(R u109 Z1925 109),(R Z6532 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),(R Z7668 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3818,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1219 32),(R Z5332 u84 84),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2074,(R Z6823 u88 88),Z2074,Z2074⟩,⟨Z2830,(R Z7850 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4178 u78 78) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z5856 u112 112),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u43 Z2250 43),Z7244,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5059 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6332,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7487 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1150,(R Z5176 u78 78),Z1150,Z1150⟩,⟨(R u70 Z1985 70),Z6620,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2750,Z7701,Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3863,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨Z1307,(R (R Z5408 u84 84) u112 112),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6870,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2852⟩,⟨⟨(R u76 Z500 76),(R Z4604 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1513 93),Z6000,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2319 109),(R Z7410 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z933 u84 84),(R (R Z5080 u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1782,Z6384,Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z7569 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1172,(R Z5192 u78 78),Z1172,Z1172⟩,⟨Z2026,Z6694,Z2026,Z2026⟩,⟨Z2776,(R Z7781 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z336,(R Z3978 u78 78),Z336,Z336⟩,⟨(R u92 Z1337 92),Z5566,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2203,(R Z7112 u88 88),Z2203,Z2203⟩,Z2883⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4756 u78 78),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u93 Z1552 93),Z6144,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2335 45),(R Z7428 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨Z988,(R (R Z5099 u78 78) u124 124),Z988,Z988⟩,⟨Z1851,Z6428,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z7604 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3382⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3763,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1199 u88 88),Z5281,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,Z6788,Z2055,Z2055⟩,⟨Z2805,Z7812,Z2805,Z2805⟩⟩,⟨⟨Z359,(R Z4138 u78 78),Z359,Z359⟩,⟨(R Z1381 u28 28),(R Z5701 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2232 107),Z7200,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2950⟩,⟨⟨Z767,(R (R Z4794 u84 84) u112 112),Z767,Z767⟩,⟨(R u93 Z1611 93),Z6218,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2490 49),Z7459,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3198⟩,⟨⟨Z1065,(R (R Z5122 u78 78) u112 112),Z1065,Z1065⟩,⟨Z1877,(R Z6468 u88 88),Z1877,Z1877⟩,⟨Z2650,(R Z7652 u88 88),Z2650,Z2650⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3570,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1119 u6 6),(R Z5164 u78 78),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z7674 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3825,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1254,(R Z5339 u84 84),Z1254,Z1254⟩,⟨Z2081,(R (R Z6828 u64 64) u88 88),Z2081,Z2081⟩,Z2835⟩,⟨⟨(R u65 Z449 65),(R Z4186 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1495 93),(R (R Z5867 u112 112) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),Z7263,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u43 Z3015 43)⟩,⟨⟨Z883,(R Z5065 u78 78),Z883,Z883⟩,⟨Z1754,Z6342,Z1754,Z1754⟩,⟨Z2522,(R Z7503 u88 88),Z2522,Z2522⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,(R (R Z5180 u78 78) u124 124),Z1154,Z1154⟩,⟨(R u70 Z1989 70),Z6640,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2760,Z7714,Z2760,Z2760⟩⟩,⟨⟨Z321,Z3873,Z321,Z321⟩,⟨Z1315,(R (R Z5412 u84 84) u124 124),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6879,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2862 u64 64)⟩,⟨⟨(R u43 Z531 43),(R Z4676 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1517 93),Z6012,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2323 109),Z7415,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z957,(R (R Z5084 u78 78) u84 84),Z957,Z957⟩,⟨(R u107 Z1815 107),Z6394,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z7573 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1187,(R Z5202 u84 84),Z1187,Z1187⟩,⟨Z2041,(R Z6710 u64 64),Z2041,Z2041⟩,⟨Z2780,Z7787,Z2780,Z2780⟩⟩,⟨⟨Z343,(R Z4030 u112 112),Z343,Z343⟩,⟨(R u92 Z1345 92),(R (R Z5578 u112 112) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2212 43),Z7139,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2891 u88 88)⟩,⟨⟨Z618,(R Z4762 u78 78),Z618,Z618⟩,⟨Z1572,Z6160,Z1572,Z1572⟩,⟨(R u109 Z2360 109),(R Z7432 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z995,(R Z5106 u78 78),Z995,Z995⟩,⟨Z1858,Z6436,Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z7617 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3771,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u32 Z1206 32),(R Z5295 u124 124),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2059,Z6797,Z2059,Z2059⟩,⟨Z2813,Z7833,Z2813,Z2813⟩⟩,⟨⟨(R u16 Z370 16),(R Z4160 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1387 92),(R Z5810 u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2236 107),Z7218,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2962⟩,⟨⟨(R Z775 u80 80),Z4814,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1615,Z6296,Z1615,Z1615⟩,⟨(R u49 Z2505 49),Z7468,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3202⟩,⟨⟨(R u93 Z1076 93),(R Z5126 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1882,(R Z6476 u88 88),Z1882,Z1882⟩,⟨(R Z2675 u124 124),(R Z7656 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R (R Z5133 u78 78) u112 112),Z1095,Z1095⟩,⟨Z1887,(R Z6486 u88 88),Z1887,Z1887⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7661 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3799,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1211,(R (R Z5304 u112 112) u124 124),Z1211,Z1211⟩,⟨Z2064,Z6809,Z2064,Z2064⟩,⟨Z2819,(R Z7841 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u70 Z383 70),(R Z4166 u78 78),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u92 Z1392 92),Z5842,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2241 107),(R Z7230 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2990⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z4889 u112 112),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 Z1627 32),Z6306,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2510 113),Z7475,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1131 70),(R (R Z5169 u78 78) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1973 70),(R Z6598 u64 64),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2726 113),(R Z7680 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3831,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1283,(R (R Z5392 u84 84) u112 112),Z1283,Z1283⟩,⟨Z2091,Z6851,Z2091,Z2091⟩,Z2840⟩,⟨⟨(R Z480 u12 12),(R Z4236 u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1500 93),Z5976,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2311 45),Z7288,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z906,(R (R Z5070 u78 78) u124 124),Z906,Z906⟩,⟨Z1771,Z6352,Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z7534,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1159,(R (R Z5185 u78 78) u112 112),Z1159,Z1159⟩,⟨Z2015,Z6676,Z2015,Z2015⟩,⟨Z2769,(R Z7732 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨Z1326,(R Z5489 u112 112),Z1326,Z1326⟩,⟨Z2178,(R Z7081 u64 64),Z2178,Z2178⟩,Z2869⟩,⟨⟨(R u107 Z551 107),(R Z4706 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u32 Z1532 32),Z6116,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2328 109),Z7420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z980,(R Z5090 u78 78),Z980,Z980⟩,⟨(R u107 Z1830 107),Z6414,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2574,Z7584,Z2574,Z2574⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R Z5217 u112 112),Z1192,Z1192⟩,⟨Z2048,Z6758,Z2048,Z2048⟩,⟨Z2785,(R Z7793 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z348,(R Z4124 u78 78),Z348,Z348⟩,⟨Z1350,(R (R Z5644 u112 112) u124 124),Z1350,Z1350⟩,⟨(R u43 Z2224 43),(R Z7166 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4767 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u32 Z1581 32),Z6182,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7442,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3188⟩,⟨⟨Z1005,(R (R Z5112 u78 78) u124 124),Z1005,Z1005⟩,⟨Z1867,(R Z6446 u64 64),Z1867,Z1867⟩,⟨Z2626,Z7628,Z2626,Z2626⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R Z5157 u78 78),Z1100,Z1100⟩,⟨(R u45 Z1899 45),Z6508,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2687 49),(R Z7665 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3813,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1216 32),(R Z5310 u124 124),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2068,(R Z6820 u88 88),Z2068,Z2068⟩,⟨Z2823,(R Z7845 u64 64),Z2823,Z2823⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4171 u78 78) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1399,(R Z5846 u112 112),Z1399,Z1399⟩,⟨(R u43 Z2245 43),(R (R Z7237 u64 64) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4897 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u32 (R Z1647 u28 28) 32) u64 64),Z6320,(R (R u32 (R Z1647 u28 28) 32) u64 64),(R (R u32 (R Z1647 u28 28) 32) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7482 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u88 88),(R (R Z5173 u78 78) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,Z6608,Z1981,Z1981⟩,⟨Z2746,(R (R Z7684 u64 64) u88 88),Z2746,Z2746⟩⟩,⟨⟨(R u70 Z296 70),Z3860,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u93 Z1293 93),(R Z5402 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2099 u112 112),(R Z6862 u64 64),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2846⟩,⟨⟨(R u76 Z489 76),(R Z4312 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1507 93),(R Z5984 u88 88),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2315 109),Z7405,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z930 u84 84),(R (R Z5074 u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1779,Z6372,Z1779,Z1779⟩,⟨(R u49 Z2531 49),(R Z7545 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1163,(R Z5189 u78 78),Z1163,Z1163⟩,⟨Z2021,(R Z6686 u64 64),Z2021,Z2021⟩,⟨Z2773,Z7776,Z2773,Z2773⟩⟩,⟨⟨Z333,Z3884,Z333,Z333⟩,⟨(R u92 Z1334 92),(R Z5502 u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2200,Z7098,Z2200,Z2200⟩,Z2877⟩,⟨⟨(R u107 Z558 107),(R Z4753 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1538,Z6134,Z1538,Z1538⟩,⟨(R u45 Z2332 45),(R Z7425 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z984 u84 84),(R Z5096 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1841,Z6422,Z1841,Z1841⟩,⟨(R u49 Z2588 49),Z7601,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3353⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3760,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1196 u88 88),(R Z5242 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,Z6784,Z2052,Z2052⟩,⟨Z2796,Z7808,Z2796,Z2796⟩⟩,⟨⟨Z352,(R Z4132 u78 78),Z352,Z352⟩,⟨Z1371,(R Z5688 u112 112),Z1371,Z1371⟩,⟨(R u107 Z2228 107),Z7193,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2942⟩,⟨⟨(R u16 Z732 16),(R Z4785 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1591,Z6208,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7456,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3195⟩,⟨⟨Z1042,(R Z5119 u78 78),Z1042,Z1042⟩,⟨Z1874,(R Z6460 u88 88),Z1874,Z1874⟩,⟨Z2646,(R Z7639 u88 88),Z2646,Z2646⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R Z5161 u78 78),Z1108,Z1108⟩,⟨(R u109 Z1930 109),Z6572,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R Z7669 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3820,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1220,(R Z5333 u84 84),Z1220,Z1220⟩,⟨Z2076,(R Z6824 u88 88),Z2076,Z2076⟩,⟨Z2831,(R Z7851 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4180 u78 78) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R Z5857 u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨(R u107 Z2270 107),Z7246,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5060 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6334,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7488 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3635,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1151,(R Z5177 u78 78),Z1151,Z1151⟩,⟨Z1986,(R Z6626 u64 64),Z1986,Z1986⟩,⟨Z2754,Z7703,Z2754,Z2754⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1312,(R (R (R Z5409 u84 84) u112 112) u124 124),Z1312,Z1312⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6871,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2853⟩,⟨⟨(R u76 Z501 76),(R Z4632 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1514 93),Z6004,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2320 109),(R Z7411 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3105⟩,⟨⟨Z934,(R (R Z5081 u78 78) u84 84),Z934,Z934⟩,⟨Z1784,Z6386,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z7570 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1173,(R Z5194 u84 84),Z1173,Z1173⟩,⟨Z2032,Z6696,Z2032,Z2032⟩,⟨Z2777,Z7782,Z2777,Z2777⟩⟩,⟨⟨Z340,(R Z3979 u78 78),Z340,Z340⟩,⟨Z1342,(R Z5572 u112 112),Z1342,Z1342⟩,⟨Z2204,(R Z7114 u88 88),Z2204,Z2204⟩,(R Z2888 u88 88)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4759 u78 78),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u93 Z1554 93),Z6148,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2336 45),(R Z7429 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3175⟩,⟨⟨Z990,(R Z5100 u78 78),Z990,Z990⟩,⟨Z1852,Z6430,Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z7608,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3385⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3765,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1202,(R Z5282 u124 124),Z1202,Z1202⟩,⟨Z2056,Z6789,Z2056,Z2056⟩,⟨Z2807,(R Z7817 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z361 16),(R Z4142 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1382 u28 28),Z5789,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2233 107),(R Z7201 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2958⟩,⟨⟨(R Z772 u80 80),(R Z4795 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1612 93),Z6220,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u49 Z2491 49),(R Z7460 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3199⟩,⟨⟨(R u93 Z1070 93),(R Z5123 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1879,(R Z6470 u88 88),Z1879,Z1879⟩,⟨Z2651,(R Z7653 u88 88),Z2651,Z2651⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R Z5165 u78 78),Z1126,Z1126⟩,⟨Z1955,Z6586,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R Z7675 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3826,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1275 u29 29),(R Z5384 u84 84),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2082,Z6833,Z2082,Z2082⟩,Z2836⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨(R u93 Z1496 93),(R Z5869 u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),(R Z7264 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3018 43)⟩,⟨⟨Z894,(R Z5066 u78 78),Z894,Z894⟩,⟨Z1755,Z6344,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z7504 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3244⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1155,(R Z5181 u78 78),Z1155,Z1155⟩,⟨Z1990,Z6648,Z1990,Z1990⟩,⟨Z2762,Z7721,Z2762,Z2762⟩⟩,⟨⟨Z323,Z3874,Z323,Z323⟩,⟨Z1316,(R Z5414 u84 84),Z1316,Z1316⟩,⟨Z2155,(R Z6880 u64 64),Z2155,Z2155⟩,(R Z2865 u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4698 u112 112) u124 124),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1518 93),Z6016,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2324 109),Z7416,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z958,(R (R (R Z5085 u78 78) u84 84) u124 124),Z958,Z958⟩,⟨(R u107 Z1818 107),(R Z6400 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z7574 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1188,(R (R Z5203 u84 84) u112 112),Z1188,Z1188⟩,⟨Z2043,(R Z6712 u64 64),Z2043,Z2043⟩,⟨Z2781,Z7788,Z2781,Z2781⟩⟩,⟨⟨Z344,(R Z4031 u112 112),Z344,Z344⟩,⟨(R u92 Z1346 92),(R Z5580 u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2213 43),Z7140,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u109 Z657 109),(R (R Z4763 u78 78) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1577 32),Z6162,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2361 109),(R (R Z7433 u64 64) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z996,(R Z5107 u78 78),Z996,Z996⟩,⟨Z1862,Z6438,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z7618,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3774,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1207,(R Z5298 u112 112),Z1207,Z1207⟩,⟨Z2060,Z6800,Z2060,Z2060⟩,⟨Z2815,Z7834,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z371 16),(R Z4161 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1388 92),(R Z5818 u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2237 107),Z7223,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2965⟩,⟨⟨Z776,(R Z4821 u112 112),Z776,Z776⟩,⟨Z1616,Z6298,Z1616,Z1616⟩,⟨(R u113 Z2506 113),Z7469,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3203⟩,⟨⟨(R u93 Z1077 93),(R Z5129 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1883,(R Z6478 u88 88),Z1883,Z1883⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7657 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,(R Z5134 u78 78),Z1096,Z1096⟩,⟨Z1888,(R Z6488 u88 88),Z1888,Z1888⟩,⟨Z2681,(R Z7662 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R u32 Z1212 32),(R Z5305 u112 112),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2065,Z6812,Z2065,Z2065⟩,⟨Z2820,(R Z7842 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z386,(R Z4168 u78 78),Z386,Z386⟩,⟨(R u92 Z1393 92),(R Z5843 u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2242,(R Z7233 u88 88),Z2242,Z2242⟩,Z2991⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R Z4894 u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z6308,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2511 113),Z7477,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3208⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u70 Z1138 70),(R Z5170 u78 78),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1975,(R Z6599 u64 64),Z1975,Z1975⟩,⟨Z2731,(R (R Z7681 u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u70 Z292 70),Z3854,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u93 Z1286 93),(R Z5393 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2094,Z6852,Z2094,Z2094⟩,Z2841⟩,⟨⟨Z484,(R (R Z4294 u84 84) u112 112),Z484,Z484⟩,⟨(R u93 Z1501 93),Z5978,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2312 45),(R Z7292 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z907,(R Z5071 u78 78),Z907,Z907⟩,⟨Z1772,(R Z6356 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z7535,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1160,(R (R Z5186 u78 78) u112 112),Z1160,Z1160⟩,⟨Z2017,Z6678,Z2017,Z2017⟩,⟨Z2770,Z7771,Z2770,Z2770⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨Z1327,Z5490,Z1327,Z1327⟩,⟨Z2196,Z7086,Z2196,Z2196⟩,Z2871⟩,⟨⟨(R u107 Z554 107),(R Z4708 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 Z1533 32),Z6118,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2329,Z7421,Z2329,Z2329⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z981,(R Z5093 u78 78),Z981,Z981⟩,⟨Z1833,Z6416,Z1833,Z1833⟩,⟨Z2575,Z7598,Z2575,Z2575⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨Z1193,Z5222,Z1193,Z1193⟩,⟨Z2049,Z6779,Z2049,Z2049⟩,⟨Z2786,(R Z7795 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z349,(R (R Z4126 u78 78) u84 84),Z349,Z349⟩,⟨Z1353,(R Z5646 u112 112),Z1353,Z1353⟩,⟨(R u43 Z2225 43),Z7189,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u16 Z683 16),(R Z4768 u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1582 32),Z6184,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7443 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3189⟩,⟨⟨Z1008,(R Z5113 u78 78),Z1008,Z1008⟩,⟨Z1869,(R Z6448 u64 64),Z1869,Z1869⟩,⟨Z2628,(R Z7629 u64 64),Z2628,Z2628⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R Z5158 u78 78),Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z6520,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R (R Z7666 u64 64) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3816,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1217,(R (R Z5322 u84 84) u112 112),Z1217,Z1217⟩,⟨Z2069,(R Z6821 u88 88),Z2069,Z2069⟩,⟨Z2827,(R Z7847 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4172 u78 78) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z5853 u112 112),Z1404,Z1404⟩,⟨(R u43 Z2247 43),Z7239,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5057 u78 78) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6324,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z7484,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3229⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R Z5174 u78 78),Z1148,Z1148⟩,⟨(R u70 Z1982 70),Z6612,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2748,(R (R Z7686 u64 64) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3861,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z5403 u84 84) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2100 u112 112),Z6863,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2847⟩,⟨⟨Z495,(R Z4402 u112 112),Z495,Z495⟩,⟨(R u93 Z1509 93),Z5994,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2316 109),Z7406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R Z931 u84 84),(R (R Z5075 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1780,Z6376,Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z7552,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1164,(R (R Z5190 u78 78) u124 124),Z1164,Z1164⟩,⟨Z2022,(R Z6688 u64 64),Z2022,Z2022⟩,⟨Z2774,Z7777,Z2774,Z2774⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨(R u92 Z1335 92),(R Z5527 u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2201,(R Z7106 u64 64),Z2201,Z2201⟩,Z2878⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4754 u78 78),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1544 u29 29),Z6136,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u45 Z2333 45),(R Z7426 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z985 u84 84),(R (R Z5097 u78 78) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1849,Z6424,Z1849,Z1849⟩,⟨(R u49 Z2590 49),Z7602,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3357⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,⟨(R Z1197 u88 88),(R Z5253 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,Z6786,Z2053,Z2053⟩,⟨Z2797,Z7809,Z2797,Z2797⟩⟩,⟨⟨Z353,(R Z4134 u78 78),Z353,Z353⟩,⟨Z1374,(R Z5698 u112 112),Z1374,Z1374⟩,⟨(R u107 Z2229 107),Z7196,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2946⟩,⟨⟨Z750,(R Z4791 u84 84),Z750,Z750⟩,⟨(R u93 Z1609 93),Z6214,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7457,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3196⟩,⟨⟨(R Z1063 u29 29),(R Z5120 u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1875,(R Z6464 u88 88),Z1875,Z1875⟩,⟨Z2647,(R Z7641 u88 88),Z2647,Z2647⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R (R Z5162 u78 78) u124 124),Z1110,Z1110⟩,⟨(R u109 Z1931 109),Z6580,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1221 32),(R (R Z5335 u84 84) u112 112),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2078,(R Z6825 u88 88),Z2078,Z2078⟩,⟨Z2833,(R Z7852 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z440 65),(R Z4182 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),Z5858,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7247 u64 64),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5061 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1731,Z6336,Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z7492,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1152,(R (R Z5178 u78 78) u112 112),Z1152,Z1152⟩,⟨(R u70 Z1987 70),(R Z6628 u64 64),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2756,(R Z7704 u64 64),Z2756,Z2756⟩⟩,⟨⟨Z309,Z3866,Z309,Z309⟩,⟨Z1313,(R (R Z5410 u84 84) u112 112),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6872,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2856⟩,⟨⟨(R Z510 u78 78),(R Z4654 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1515 93),Z6006,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2321 109),Z7412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z936,(R (R Z5082 u78 78) u84 84),Z936,Z936⟩,⟨(R u43 Z1789 43),Z6388,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z7571 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1185,(R Z5196 u84 84),Z1185,Z1185⟩,⟨Z2034,(R Z6700 u64 64),Z2034,Z2034⟩,⟨Z2778,Z7783,Z2778,Z2778⟩⟩,⟨⟨Z341,(R Z3980 u78 78),Z341,Z341⟩,⟨Z1343,Z5573,Z1343,Z1343⟩,⟨Z2205,(R (R Z7117 u64 64) u88 88),Z2205,Z2205⟩,(R Z2889 u88 88)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4760 u78 78),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1563,Z6152,Z1563,Z1563⟩,⟨(R u45 Z2337 45),(R Z7430 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3176⟩,⟨⟨Z992,(R Z5101 u78 78),Z992,Z992⟩,⟨Z1853,Z6432,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z7611 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3767,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u32 Z1203 32),(R Z5287 u112 112),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2057,(R Z6792 u64 64),Z2057,Z2057⟩,⟨Z2809,Z7819,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z362 16),(R Z4154 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1383 u28 28),(R Z5791 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2234 107),Z7211,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2959⟩,⟨⟨(R Z773 u80 80),(R Z4808 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1613 93),(R Z6230 u64 64),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u49 Z2492 49),Z7464,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3200⟩,⟨⟨Z1071,(R (R Z5124 u78 78) u124 124),Z1071,Z1071⟩,⟨Z1880,(R Z6472 u88 88),Z1880,Z1880⟩,⟨Z2660,(R Z7654 u88 88),Z2660,Z2660⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1127 70),(R Z5166 u78 78),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1964,Z6588,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3828,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R Z1276 u29 29),(R Z5386 u84 84),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2085,Z6835,Z2085,Z2085⟩,Z2837⟩,⟨⟨Z459,(R Z4233 u112 112),Z459,Z459⟩,⟨(R u93 Z1497 93),Z5960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),(R Z7271 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z898,(R Z5067 u78 78),Z898,Z898⟩,⟨Z1756,(R Z6346 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R Z7506 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3246⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1156,(R Z5182 u78 78),Z1156,Z1156⟩,⟨Z1996,(R Z6652 u64 64),Z1996,Z1996⟩,⟨Z2763,(R Z7722 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z324,Z3875,Z324,Z324⟩,⟨Z1317,(R Z5426 u112 112),Z1317,Z1317⟩,⟨Z2175,(R Z6883 u64 64),Z2175,Z2175⟩,(R Z2866 u64 64)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4700 u112 112) u124 124),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1519,Z6024,Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z7417,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z959,(R (R Z5086 u78 78) u84 84),Z959,Z959⟩,⟨(R u107 Z1819 107),(R Z6402 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z7575 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1189,(R Z5204 u84 84),Z1189,Z1189⟩,⟨Z2044,Z6739,Z2044,Z2044⟩,⟨Z2782,(R Z7790 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z345,(R Z4032 u112 112),Z345,Z345⟩,⟨(R u92 Z1347 92),Z5626,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2214 43),Z7141,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z659 109),(R Z4764 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1578 32),(R Z6168 u64 64),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2363 109),Z7435,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z999,(R Z5108 u78 78),Z999,Z999⟩,⟨Z1863,Z6440,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z7619,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3460⟩⟩,⟨⟨⟨Z180,Z3793,Z180,Z180⟩,⟨Z1208,(R Z5300 u124 124),Z1208,Z1208⟩,⟨Z2061,Z6801,Z2061,Z2061⟩,⟨Z2816,(R Z7836 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z372,(R Z4162 u78 78),Z372,Z372⟩,⟨(R u92 Z1389 92),(R Z5823 u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2238 107),(R Z7226 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2978⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z4844 u112 112),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1617,Z6300,Z1617,Z1617⟩,⟨(R u113 Z2507 113),Z7470,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3204⟩,⟨⟨(R u93 Z1082 93),(R Z5130 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1884,(R Z6480 u88 88),Z1884,Z1884⟩,⟨(R Z2677 u84 84),(R Z7658 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29309 ok29309)
