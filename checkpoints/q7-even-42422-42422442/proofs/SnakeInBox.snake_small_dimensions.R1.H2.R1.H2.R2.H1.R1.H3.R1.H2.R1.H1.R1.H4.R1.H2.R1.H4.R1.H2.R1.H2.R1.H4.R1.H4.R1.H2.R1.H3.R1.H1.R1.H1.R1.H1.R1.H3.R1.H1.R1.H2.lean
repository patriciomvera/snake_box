import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36117 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 66528306077753) (lf 14966390792) (lf 90117)) (node (lf 3959660571) (lf 98966985670684) (lf 107762877497400) (lf 3959660571)) (node (lf 1564735) (lf 100065759117336) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 7822284270745919422504) (lf 15101272265) (lf 15101272265))) (node (node (lf 40133852274697) (lf 3244303) (lf 1071984269629177960) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 548922) (lf 11140956198) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 11274616860) (lf 13893165191) (lf 13893165191)) (node (lf 843877) (lf 9371900847131911159852) (lf 843877) (lf 843877))) (node (node (lf 17043571204107) (lf 3522881) (lf 78074720927756) (lf 17043571204107)) (node (lf 3288702989) (lf 954875282128011340) (lf 114362363281476) (lf 3288702989)) (node (lf 121510062301325) (lf 954873077803057180) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915945) (lf 136355548954736) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 29139004497941) (lf 3506545) (lf 801728704534691860) (lf 29139004497941)) (node (lf 99517749035156) (lf 8264952072126085890064) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906966672) (lf 8264952079822667284510) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695729) (lf 1144024264971190330) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1335435) (lf 8523833451) (lf 14966587448) (lf 1335435)) (node (lf 88521357615247) (lf 139651063988252) (lf 130852622024812) (lf 88521357615247)) (node (lf 139650863194294) (lf 9371756720948718764056) (lf 139650863194294) (lf 139650863194294)) (node (lf 104576584825608356753915930) (lf 8265096200508301541416) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187435657) (lf 3391773) (lf 639585917635510280) (lf 110511187435657)) (node (lf 57727112241189) (lf 17046986878) (lf 114354578456624) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 954857684640038940) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1925315) (lf 136351522422836) (lf 1925315) (lf 1925315))) (node (node (lf 927820697673220230) (lf 3375437) (lf 7674584201973245181964) (lf 927820697673220230)) (node (lf 35737416605713) (lf 7084234350616960499728) (lf 35737416605713) (lf 35737416605713)) (node (lf 8191291231262545068174) (lf 1144030862041055260) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579047833768) (lf 1144013269854797876) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 954862087250813074) (lf 3416479) (lf 747678909252026388) (lf 954862087250813074)) (node (lf 135802505322663) (lf 7527172381168909221904) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 7600923336363444011038) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255332403) (lf 8855337980866691924032) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 10000343173) (lf 2089087) (lf 14966620196) (lf 10000343173)) (node (lf 123705863905425) (lf 1116982328389730334) (lf 90163711967268) (lf 123705863905425)) (node (lf 614467) (lf 7527136356769936703512) (lf 614467) (lf 614467)) (node (lf 6510321741) (lf 136350985551916) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624254603) (lf 3227943) (lf 6125057697579801018376) (lf 13624254603)) (node (lf 57728185999369) (lf 954870335600754742) (lf 1071984262045827120) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 864790088797028380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 15033172026) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605750796) (lf 3539287) (lf 7674701295563557027852) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 8264852992934283558928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418185) (lf 9150341752166807830558) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 9371900851529957670964) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546515) (lf 864780748316999696) (lf 1098959680723943444) (lf 10671546515)) (node (lf 35737953542169) (lf 927825091356753944) (lf 35737953542169) (lf 35737953542169)) (node (lf 581655) (lf 8265096195010743402526) (lf 581655) (lf 581655)) (node (lf 16443662517) (lf 9371900858127027437632) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 127550328823864) (lf 9597689991)) (node (lf 1351717) (lf 900827139401121836) (lf 7674728330355460833316) (lf 1351717)) (node (lf 117111747289221) (lf 9150593950447406153752) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827023) (lf 1116987273641410604) (lf 1827023) (lf 1827023))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 7231979435594699227144) (lf 81000834017446539126980612)) (node (lf 128654404575394) (lf 1008911880586788928) (lf 1044949469739221048) (lf 128654404575394)) (node (lf 8634004080183119200394) (lf 105557411708956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 116561923440716) (lf 15503777959) (lf 15503777959))) (node (node (lf 936836693155233932) (lf 3260771) (lf 747675607227482126) (lf 936836693155233932)) (node (lf 3557187605) (lf 7600833256674315042832) (lf 3557187605) (lf 3557187605)) (node (lf 132506252353743) (lf 10603675678) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 9150449851752004452406) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84122774184073) (lf 900827138058944536) (lf 1044926383753330726) (lf 84122774184073)) (node (lf 8254906427) (lf 8855148807692109463576) (lf 8254906427) (lf 8254906427)) (node (lf 2023575) (lf 116559507521576) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 8855446073854818779212) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 286731) (lf 113643491687329514818043960) (lf 122606285078542) (lf 286731)) (node (lf 10671579283) (lf 105564055535644) (lf 134151156957240) (lf 10671579283)) (node (lf 35738356211743) (lf 113259898847256) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564270233) (lf 7527172394363048755240) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869319544422404) (lf 3522833) (lf 15973736558) (lf 79791760605869319544422404)) (node (lf 10847144904496058220550) (lf 12885450816) (lf 11408900138) (lf 10847144904496058220550)) (node (lf 44535120453701) (lf 864783491727163420) (lf 44535120453701) (lf 44535120453701)) (node (lf 942115) (lf 9150666019036560490540) (lf 942115) (lf 942115))) (node (node (lf 43432789794827) (lf 3227973) (lf 6567707499954620760076) (lf 43432789794827)) (node (lf 7315234853) (lf 954876381639639118) (lf 8781695128555888640080) (lf 7315234853)) (node (lf 990906280989769868) (lf 927853678659469340) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506789388457) (lf 7084369478396991160372) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801187861) (lf 3252619) (lf 1098966279941685268) (lf 46732801187861)) (node (lf 134152566636692) (lf 918813493921529872) (lf 134152566636692) (lf 134152566636692)) (node (lf 942163) (lf 7084369466302363254814) (lf 942163) (lf 942163)) (node (lf 13577312605488510795824) (lf 1008922871206674490) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 7158066364012550996100) (lf 13946306040905086091322) (lf 127558315409512) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 878296495940796446) (lf 16375873652) (lf 8191075032088930599054)) (node (lf 1581121) (lf 8264961083723387158552) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 9371954888128416448552) (lf 2056413) (lf 2056413))) (node (node (lf 7379382255801213173892) (lf 3408159) (lf 666607515399782408) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 864790088998453300) (lf 458800) (lf 31338833174537)) (node (lf 110514274869385) (lf 475164) (lf 110514274869385) (lf 110514274869385)) (node (lf 8929278100447367282850) (lf 109963377180726) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 3408207) (lf 91268860657676) (lf 1187857)) (node (lf 62126769446953) (lf 810727101253779472) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 1144046255204073500) (lf 1712209) (lf 1712209)) (node (lf 7315742795) (lf 7822284277342989189172) (lf 7315742795) (lf 7315742795))) (node (node (lf 1677910035) (lf 3441023) (lf 93468420816916) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 7600977371862391160848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 7822320294045380313118) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 7822338327135587500096) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11074117765) (lf 14093884494345342271550) (lf 14966636582) (lf 11074117765)) (node (lf 1008894837821472912) (lf 864783498371137576) (lf 90167201628196) (lf 1008894837821472912)) (node (lf 1613893) (lf 8855301930079440338968) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 9150395803058917769260) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624500363) (lf 3195179) (lf 747672308155727880) (lf 13624500363)) (node (lf 128104447402121) (lf 109955995090979) (lf 884784) (lf 128104447402121)) (node (lf 1663051) (lf 1080962874132037660) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 109964048269376) (lf 7449944167) (lf 7449944167))) (node (node (lf 88520417992845) (lf 3539291) (lf 114358605185036) (lf 88520417992845)) (node (lf 133602810945683) (lf 92368640737296) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843418129) (lf 6715389548831227346974) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 9372026952319524274228) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 1008913528579162128) (lf 936830093601931284) (lf 12282159239)) (node (lf 66524279119897) (lf 1116976278524887064) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827033) (lf 8855446048566051340318) (lf 1827033) (lf 1827033)) (node (lf 16712114357) (lf 9372026958916594040896) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 10134610055) (lf 3326211) (lf 122608298065982) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 954870334929666092) (lf 134151425392676) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 10603446300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 8265042159511796252716) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3211577) (lf 107761266884616) (lf 112709673787531)) (node (lf 1417261) (lf 1080969471201927232) (lf 15570108472) (lf 1417261)) (node (lf 59928820162573) (lf 131948912001052) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500755017) (lf 116562057658446) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3422724115) (lf 3342697) (lf 1071934784022118414) (lf 3422724115)) (node (lf 3825639461) (lf 9371720687753653223440) (lf 3825639461) (lf 3825639461)) (node (lf 132505178579145) (lf 113260301500446) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 9150539923744552026166) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 119307280490633) (lf 1080971123154092056) (lf 97867272699952) (lf 119307280490633)) (node (lf 94905178124557991190806554) (lf 7084306412609045069848) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901717) (lf 8264952085320225423400) (lf 8120901717) (lf 8120901717)) (node (lf 16712130791) (lf 9372062995410194464846) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1204357) (lf 1121531563521933528) (lf 14966439950) (lf 1204357)) (node (lf 10478164980977407000588) (lf 112161125400604) (lf 13154648132) (lf 10478164980977407000588)) (node (lf 69823216705591) (lf 136349643374616) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 8265060171711282511912) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370119) (lf 3227925) (lf 6124949611188743929864) (lf 110511187370119)) (node (lf 1035927981128999074) (lf 13826023502) (lf 114360618450986) (lf 1035927981128999074)) (node (lf 57729259986953) (lf 1008898681950502940) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 12080070708) (lf 1990885) (lf 1990885))) (node (node (lf 113809185431691) (lf 3227975) (lf 87970325856268) (lf 113809185431691)) (node (lf 11611226276) (lf 1144030866671910996) (lf 1098992666073202768) (lf 11611226276)) (node (lf 61028197556239) (lf 1117004865827602460) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905372803273) (lf 9371765743541136310324) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117108257235091) (lf 3449251) (lf 6567779561946705330196) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 1143993478645497872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 9371765731446508404766) (lf 1990867) (lf 1990867)) (node (lf 132507124957392) (lf 1117015860944044090) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 4630585349) (lf 17114816755) (lf 1310803) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 878301993499017246) (lf 8560036937906308562980) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 918817891968040984) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728715) (lf 11543199788) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399556) (lf 3522847) (lf 81372987424776) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 1008913530995081268) (lf 1044942872669356080) (lf 26940786647049)) (node (lf 128107132035269) (lf 13825064988) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 131953610063926) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854089) (lf 3375445) (lf 76969572433932) (lf 26939175854089)) (node (lf 11216124835161333661736) (lf 927820693310242832) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 44535523155985) (lf 6715371534432717832222) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846282987) (lf 7822320306140008218676) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080563219) (lf 878285499884830736) (lf 936830091722620948) (lf 2080563219)) (node (lf 66524279136309) (lf 756688302966538264) (lf 66524279136309) (lf 66524279136309)) (node (lf 729171) (lf 8265060166213724373022) (lf 729171) (lf 729171)) (node (lf 66528306045013) (lf 9371864829330008408128) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13221798021) (lf 1148555360443678942) (lf 122608297689136) (lf 13221798021)) (node (lf 303139) (lf 13087637548) (lf 801730900873592868) (lf 303139)) (node (lf 55531042054213) (lf 8265060162915189489688) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 7527091331768779194412) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 3211569) (lf 74770549178376) (lf 42333143932939)) (node (lf 1044928033423917192) (lf 900827140743299136) (lf 114361155321906) (lf 1044928033423917192)) (node (lf 7181295691) (lf 864791188308672540) (lf 7181295691) (lf 7181295691)) (node (lf 16040927463) (lf 123158187999296) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817679) (lf 3440993) (lf 666610813934665742) (lf 114909770817679)) (node (lf 1089970077883973778) (lf 7600815242275805528080) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62128917192721) (lf 7600833264370896437278) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856897103) (lf 1116992771199549494) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 31337759285257) (lf 878288798956634136) (lf 90170691289124) (lf 31337759285257)) (node (lf 66524279021593) (lf 86871619387416) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728711) (lf 9372026940224896368670) (lf 1728711) (lf 1728711)) (node (lf 16443547861) (lf 8855355999663247949896) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 122608700719172) (lf 13356032135)) (node (lf 99517145063557) (lf 1144008871808172067) (lf 11140464678) (lf 99517145063557)) (node (lf 6912811079) (lf 900806791724777500) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457315920) (lf 8265060173910305767468) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552868493) (lf 3195197) (lf 9127690248) (lf 112711552868493)) (node (lf 59926672416811) (lf 1144021520621748288) (lf 7674728344649111994430) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 918839882200645660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 139651802185806) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 3260781) (lf 9529917454) (lf 12013707411)) (node (lf 64325255864341) (lf 105562780467216) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579089) (lf 136350046027806) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 9372062982216054931510) (lf 1974385) (lf 1974385))) (node (node (lf 972865490711134356) (lf 89620801110044) (lf 127554087092272) (lf 972865490711134356)) (node (lf 3959857181) (lf 6641602569237720039448) (lf 3959857181) (lf 3959857181)) (node (lf 6510288921) (lf 864783491727310888) (lf 6510288921) (lf 6510288921)) (node (lf 17114783975) (lf 9372063005305799114848) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1204359) (lf 136905708339416) (lf 14161281072) (lf 1204359)) (node (lf 10551960982613777399822) (lf 123158389325852) (lf 127554087125096) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 7084360455804573614104) (lf 140200686117047) (lf 140200686117047)) (node (lf 679963) (lf 8265069178910537269288) (lf 679963) (lf 679963))) (node (node (lf 92919001325701) (lf 3473689) (lf 76974940848136) (lf 92919001325701)) (node (lf 1384489) (lf 15033983072) (lf 936846584397054000) (lf 1384489)) (node (lf 57729796874249) (lf 810742494416699420) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 113261777895476) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955787) (lf 3457353) (lf 1044923083876270092) (lf 113810124955787)) (node (lf 11611177100) (lf 684626310076760080) (lf 130857453863016) (lf 11611177100)) (node (lf 100949364644900102929465358) (lf 1117005965339246620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063176) (lf 927840484519788596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117110136316053) (lf 3187075) (lf 9002749779680795328532) (lf 117110136316053)) (node (lf 105015642841255) (lf 8265006115321614434320) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 1008893184392511518) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124957392) (lf 7527172407557188288576) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 2483200005) (lf 16779215068) (lf 122606552743972) (lf 2483200005)) (node (lf 106113677910161) (lf 954870333990141982) (lf 765702100364902436) (lf 106113677910161)) (node (lf 12953567392) (lf 1080947480969297944) (lf 12953567392) (lf 12953567392)) (node (lf 2056347) (lf 113261241024556) (lf 2056347) (lf 2056347))) (node (node (lf 2885804043) (lf 3309861) (lf 87970057486344) (lf 2885804043)) (node (lf 57727112224777) (lf 864791188308672547) (lf 1071971067906097200) (lf 57727112224777)) (node (lf 119311039013001) (lf 16643981340) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564517) (lf 13422362682) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361882121) (lf 3539285) (lf 801717703244398604) (lf 44531361882121)) (node (lf 1466419) (lf 6346391609265000529936) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 7527028273677414498334) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 9371864822732938641460) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893331) (lf 878296495001272336) (lf 9002812830075578630164) (lf 10268893331)) (node (lf 31339772715033) (lf 83566776254488) (lf 31339772715033) (lf 31339772715033)) (node (lf 680007) (lf 7822347315643144585246) (lf 680007) (lf 680007)) (node (lf 16712114419) (lf 9371873836529263165504) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 4764803079) (lf 9408965512754617893054) (lf 14966161456) (lf 4764803079)) (node (lf 1351843) (lf 878301994438541356) (lf 1044925280483213348) (lf 1351843)) (node (lf 117111747322053) (lf 8265096191712208519192) (lf 117111747322053) (lf 117111747322053)) (node (lf 778319) (lf 9150404810258172526636) (lf 778319) (lf 778319))) (node (node (lf 42333143932933) (lf 3195187) (lf 9127198728) (lf 42333143932933)) (node (lf 1400875) (lf 927847087293972544) (lf 134152364916786) (lf 1400875)) (node (lf 15772262603) (lf 954863182198259740) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 116561655005256) (lf 16577847527) (lf 16577847527))) (node (node (lf 114909770817673) (lf 3539297) (lf 1044923084010487822) (lf 114909770817673)) (node (lf 31339638579237) (lf 94567664025616) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858316945) (lf 9150359766565317345310) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192090831) (lf 7600923349557583544374) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84628054252196339615170568) (lf 810737553325326360) (lf 1098968479770247204) (lf 84628054252196339615170568)) (node (lf 94300641436780481776779288) (lf 7379409281792660979736) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2023647) (lf 100066832859176) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 9371900862525073948744) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40134925950983) (lf 3293449) (lf 1071979320820219984) (lf 40134925950983)) (node (lf 6641602578041397330052) (lf 13087703092) (lf 11140530214) (lf 6641602578041397330052)) (node (lf 13893181639) (lf 1008893184392282140) (lf 13893181639) (lf 13893181639)) (node (lf 8302034753247350751392) (lf 8265069181109560524844) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 918828891648401546) (lf 3350935) (lf 639588116121894924) (lf 918828891648401546)) (node (lf 7315234859) (lf 1008916280780783688) (lf 936853183346114622) (lf 7315234859)) (node (lf 114912724082885) (lf 1080969471201902620) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803303) (lf 139652204838996) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3285391) (lf 107761669537806) (lf 1220629)) (node (lf 99517816152213) (lf 136349106503696) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353681) (lf 7084360459103108497438) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 954868679756480570) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 107213926793244) (lf 97867272749106) (lf 1269787)) (node (lf 3557138461) (lf 8264916047727113371672) (lf 3557138461) (lf 3557138461)) (node (lf 15101272277) (lf 1144006672785031208) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 1044957718224109576) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 286725) (lf 13872496543863466164312) (lf 87970326142988) (lf 286725)) (node (lf 2080595987) (lf 107214463729692) (lf 127554087092280) (lf 2080595987)) (node (lf 35738356244535) (lf 10201022488) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950553) (lf 8265006128515753967656) (lf 16711950553) (lf 16711950553))) (node (node (lf 40134926016521) (lf 3375377) (lf 15571083368) (lf 40134926016521)) (node (lf 1368103) (lf 1597498) (lf 801734195516145706) (lf 1368103)) (node (lf 15503777927) (lf 810740295393411100) (lf 15503777927) (lf 15503777927)) (node (lf 876645) (lf 8855446056262632734764) (lf 876645) (lf 876645))) (node (node (lf 43431850270731) (lf 3547567) (lf 720657313635139596) (lf 43431850270731)) (node (lf 7315267629) (lf 954875284275494988) (lf 127556503011396) (lf 7315267629)) (node (lf 990906280989769924) (lf 1008916274136809500) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 128108608430249) (lf 139654083887216) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190542357) (lf 3195253) (lf 87970862792724) (lf 46731190542357)) (node (lf 134152566751396) (lf 819734300911386640) (lf 134152566751396) (lf 134152566751396)) (node (lf 8855446076609906933904) (lf 9150395795362336374814) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722499121) (lf 1080976068271767610) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597579) (lf 8523833403) (lf 122608701145156) (lf 1597579)) (node (lf 105014166282395) (lf 878294296917508126) (lf 134151156957292) (lf 105014166282395)) (node (lf 1144019871287656606) (lf 819738698957897752) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827037) (lf 9371900844932887904296) (lf 1827037) (lf 1827037))) (node (node (lf 110512261177481) (lf 3440925) (lf 7010402333927667777544) (lf 110512261177481)) (node (lf 31339370061863) (lf 17047249022) (lf 127550328602672) (lf 31339370061863)) (node (lf 99135754527527676485877768) (lf 1116987273641295900) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 139650057355316) (lf 1925283) (lf 1925283))) (node (node (lf 927828394321764490) (lf 3391821) (lf 90169349013516) (lf 927828394321764490)) (node (lf 62126769446957) (lf 711647907975233552) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297806) (lf 1117015860944044060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150666052578913616040) (lf 7379562419573154644020) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954862087049461892) (lf 3359103) (lf 8781397857995132813332) (lf 954862087049461892)) (node (lf 1107989974220161174) (lf 7600959357463881646096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704738771093) (lf 7822284265248361283614) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 9150485886046581620800) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11074084997) (lf 14093884496544902529118) (lf 122606686961702) (lf 11074084997)) (node (lf 123708011454617) (lf 1144021518340046878) (lf 855774093315014692) (lf 123708011454617)) (node (lf 1614019) (lf 7600923333064909127704) (lf 1614019) (lf 1614019)) (node (lf 6510321693) (lf 139649520484396) (lf 6510321693) (lf 6510321693))) (node (node (lf 10403045515) (lf 3326247) (lf 738665108900970504) (lf 10403045515)) (node (lf 89464347826477860678565896) (lf 1008913531129298998) (lf 1099005860212703280) (lf 89464347826477860678565896)) (node (lf 8560262138234951729288) (lf 900818886352863260) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 16107044922) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605750792) (lf 3359067) (lf 7674728317161321299980) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 8855148803294062952464) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388905489) (lf 9371702681051725103134) (lf 44535388905489) (lf 44535388905489)) (node (lf 13429734148749316948012) (lf 8855446060660679245876) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 12282159251) (lf 878307490117713936) (lf 9932570644) (lf 12282159251)) (node (lf 66524816023605) (lf 954846689523630104) (lf 66524816023605) (lf 66524816023605)) (node (lf 974871) (lf 8855392005370522796062) (lf 974871) (lf 974871)) (node (lf 134706483601589) (lf 8855446067257749012544) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134560903) (lf 3260675) (lf 127558314950712) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 918828887084204067) (lf 114360215797796) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 9371954879332323426328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2089183) (lf 1144008871808286764) (lf 2089183) (lf 2089183))) (node (node (lf 81000834017453136398098442) (lf 3424567) (lf 7674701293364533772296) (lf 81000834017453136398098442)) (node (lf 1053936882281627786) (lf 1008913531800387648) (lf 114356457701432) (lf 1053936882281627786)) (node (lf 1679437) (lf 109955995090972) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 123158993305676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 936836693155233928) (lf 3309923) (lf 7010510423617259749390) (lf 936836693155233928)) (node (lf 7852171315) (lf 8264916043329066860560) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573265) (lf 105563719991326) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 9371810780636921724982) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520954929289) (lf 918841536568459288) (lf 11141382182) (lf 88520954929289)) (node (lf 3959840811) (lf 9150296712871999160344) (lf 3959840811) (lf 3959840811)) (node (lf 9076798002143725928598) (lf 123156577386536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 8855392031758801862734) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872496543862660726840) (lf 122605076348942) (lf 77978150488493595035746308)) (node (lf 10671579275) (lf 107215269134364) (lf 1310776) (lf 10671579275)) (node (lf 69823350956087) (lf 116558433779736) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711884953) (lf 7600959370658021179432) (lf 16711884953) (lf 16711884953))) (node (node (lf 84122371432583) (lf 3358995) (lf 5239505895649074839560) (lf 84122371432583)) (node (lf 100616656707719) (lf 13087801408) (lf 801734199408476202) (lf 100616656707719)) (node (lf 57729259987013) (lf 900812289282998300) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 9372026947921477763116) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794823) (lf 3260741) (lf 7674512144379207122956) (lf 43432789794823)) (node (lf 7315234829) (lf 1008919579315667022) (lf 9003056057440805912656) (lf 7315234829)) (node (lf 990904631520952460) (lf 954875276826345500) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136904835899593) (lf 7822239241346715402292) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840614172431630340) (lf 3375481) (lf 10738630676) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 927820693310488592) (lf 1499191) (lf 1499191)) (node (lf 679955) (lf 7822239229252087496734) (lf 679955) (lf 679955)) (node (lf 13577312605488242360368) (lf 1117009263874179130) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 872488965) (lf 2089211) (lf 14966587500) (lf 872488965)) (node (lf 8191210140627843104918) (lf 13087522846) (lf 747687701318516772) (lf 8191210140627843104918)) (node (lf 4362592313) (lf 9371765728147973521432) (lf 4362592313) (lf 4362592313)) (node (lf 1810587) (lf 9372062974519473537064) (lf 1810587) (lf 1810587))) (node (node (lf 7379454313395251101828) (lf 3440927) (lf 7231790284410349322248) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 878307492533633076) (lf 104460852903984) (lf 57728185999399)) (node (lf 114912455614601) (lf 12885426204) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 112162400469046) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3440975) (lf 765688905688498188) (lf 9346855575561)) (node (lf 62125695639569) (lf 79168729743376) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523156041) (lf 1144050653250650140) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742763) (lf 8265006135112823734324) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 3473791) (lf 801722100888240148) (lf 2080579607)) (node (lf 35737953558581) (lf 8855355968876922372112) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 8265042151815214858270) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8265060184905422045248) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221601413) (lf 115457101795695841518534718) (lf 14966669354) (lf 13221601413)) (node (lf 1008911880453079192) (lf 878307491728326696) (lf 11006246948) (lf 1008911880453079192)) (node (lf 46734412161093) (lf 9371810764144247308312) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 9371756731943835041836) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 3244331) (lf 747672308692598792) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 116561319460922) (lf 15972810800) (lf 128104447385737)) (node (lf 5302231115) (lf 1116991671687872540) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 112163071557696) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059469) (lf 3318163) (lf 127552744914956) (lf 114908697059469)) (node (lf 819754100241744018) (lf 756683906128085008) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 62128917192777) (lf 774706001218994206) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 9372062981116543303732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6715326495144419672198) (lf 1144021517400522768) (lf 114359142055956) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 1143997876691763224) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 9150593953745941037086) (lf 1777863) (lf 1777863)) (node (lf 136905641205973) (lf 9372062987713613070400) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 14966833214) (lf 11208351879)) (node (lf 99517413531813) (lf 1008900885470511148) (lf 91263223595046) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 810734797835190300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 8855337969871575646252) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3227961) (lf 114358336749576) (lf 112711552835723)) (node (lf 26941055131685) (lf 1080971125838446656) (lf 130849266565176) (lf 26941055131685)) (node (lf 51132458639373) (lf 136347495383068) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642341) (lf 123159127523406) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 82814444134824463330082835) (lf 3178861) (lf 9529851918) (lf 82814444134824463330082835)) (node (lf 3825639445) (lf 98965710602256) (lf 3825639445) (lf 3825639445)) (node (lf 114912724066449) (lf 116558836432926) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374734) (lf 9150593966940080570422) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 119307817394313) (lf 1116999920173121560) (lf 10737877040) (lf 119307817394313)) (node (lf 4362559541) (lf 8264898033328603856920) (lf 4362559541) (lf 4362559541)) (node (lf 5973385241) (lf 7084369471799921393704) (lf 5973385241) (lf 5973385241)) (node (lf 16712130743) (lf 9150593983432754987092) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1335429) (lf 136905708437736) (lf 122605479493652) (lf 1335429)) (node (lf 1302559) (lf 112163272884252) (lf 1044949473497514064) (lf 1302559)) (node (lf 69823216705567) (lf 139648178307096) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 8855355982071061905448) (lf 761883) (lf 761883))) (node (node (lf 110512261111943) (lf 3375385) (lf 630578717843881992) (lf 110512261111943)) (node (lf 1035920284480454790) (lf 14228676692) (lf 127554758180906) (lf 1035920284480454790)) (node (lf 57729796874309) (lf 1116985074618007580) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 105565196386356) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365063) (lf 3375433) (lf 801728703997820940) (lf 87420906365063)) (node (lf 95119165653132) (lf 1080987068958376032) (lf 130855843250256) (lf 95119165653132)) (node (lf 61028197523471) (lf 1144026463994478620) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803241) (lf 864790088797077556) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117110136283283) (lf 3473785) (lf 738671706507608084) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 7379562399781945344016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 864777994169171998) (lf 1728659) (lf 1728659)) (node (lf 16175186152) (lf 1144037459110920250) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 1409392645) (lf 17114816747) (lf 1728672) (lf 1409392645)) (node (lf 88521357598865) (lf 878307491057238046) (lf 91270471270436) (lf 88521357598865)) (node (lf 12953567392) (lf 927825091356999704) (lf 12953567392) (lf 12953567392)) (node (lf 2056403) (lf 105564659515436) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3178789) (lf 765699906710355976) (lf 1138699)) (node (lf 57727649128485) (lf 1144013269854748707) (lf 13153894448) (lf 57727649128485)) (node (lf 114912455598217) (lf 14227767324) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 136351656640566) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 3391829) (lf 936825693676109836) (lf 44531361898505)) (node (lf 11216124826914660876304) (lf 1008885487810871312) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412361) (lf 756691602709479454) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 8265042163909842763828) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080563207) (lf 107212047613968) (lf 81371108605972) (lf 2080563207)) (node (lf 35737953558569) (lf 10200776728) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 8855355976573503766558) (lf 729159) (lf 729159)) (node (lf 66528305913909) (lf 7822347334334842257472) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1105927) (lf 1148555360443547838) (lf 116012436029488) (lf 1105927)) (node (lf 319523) (lf 810742501865848876) (lf 9002812838871671652388) (lf 319523)) (node (lf 55531042086981) (lf 9150503878454858579992) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810645) (lf 7600878308063751618604) (lf 1810645) (lf 1810645))) (node (node (lf 15944059559941) (lf 3244337) (lf 882780298319101960) (lf 15944059559941)) (node (lf 1044928033423917192) (lf 918839888039215168) (lf 127555295051826) (lf 1044928033423917192)) (node (lf 5302214667) (lf 900819985864507420) (lf 5302214667) (lf 5302214667)) (node (lf 16577798375) (lf 131954281152576) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520417976457) (lf 3473761) (lf 87970460073998) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 8264898028930557345808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858317001) (lf 7822194193255813709854) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 1144014369366425654) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330428896601853558792) (lf 774708756306296856) (lf 801730904363253796) (lf 10330428896601853558792)) (node (lf 94298575369917379513745432) (lf 6641539518842936737816) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023635) (lf 9372062969021915398174) (lf 2023635) (lf 2023635)) (node (lf 16443547829) (lf 7822347338732888768584) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 116012436258896) (lf 7305658333200028598407)) (node (lf 125906229469349) (lf 1144008874291871788) (lf 801731996895559718) (lf 125906229469349)) (node (lf 4899528711) (lf 918821190502694940) (lf 4899528711) (lf 4899528711)) (node (lf 123709890896033) (lf 8855355984270085161004) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552835717) (lf 3244349) (lf 130851011411976) (lf 112711552835717)) (node (lf 3020251173) (lf 918844288233209928) (lf 8560172060188781084734) (lf 3020251173)) (node (lf 100344827885064449117683724) (lf 927847081589604380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129453998121) (lf 123159530176596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 3309933) (lf 7674701296663068655630) (lf 12013723795)) (node (lf 3557072917) (lf 116557896908816) (lf 3557072917) (lf 3557072917)) (node (lf 132506252353737) (lf 139648580960286) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 900825483422728250) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972861642219094152) (lf 107212987154460) (lf 10738303024) (lf 972861642219094152)) (node (lf 3959791645) (lf 6715389545532692463640) (lf 3959791645) (lf 3959791645)) (node (lf 8120901705) (lf 918826688061063208) (lf 8120901705) (lf 8120901705)) (node (lf 17114783927) (lf 1004392885984198664) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1335431) (lf 136905574121688) (lf 14966587440) (lf 1335431)) (node (lf 10551960982613777367054) (lf 131954482479132) (lf 1071984265401319528) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 7822230218754297856024) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007691) (lf 8855364989270316662824) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370117) (lf 3490073) (lf 720654014831771656) (lf 110511187370117)) (node (lf 26940786663461) (lf 16107724912) (lf 1044932977064558640) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 819749693805658140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 116560312827956) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955783) (lf 3539273) (lf 10738565132) (lf 113810124955783)) (node (lf 35737416605737) (lf 83572547584016) (lf 15972810860) (lf 35737416605737)) (node (lf 100949364644900102929432590) (lf 1144027563506122780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 954862082686664756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117110136283269) (lf 3219847) (lf 90169885884436) (lf 117110136283269)) (node (lf 105015642841239) (lf 8855301925681393827856) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 1080950779504181278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175136976) (lf 7600959383852160712768) (lf 16175136976) (lf 16175136976)))) (node (node (node (lf 4630683653) (lf 2048220) (lf 122606552809508) (lf 4630683653)) (node (lf 123705863954577) (lf 1008895937332641822) (lf 765702103854563364) (lf 123705863954577)) (node (lf 1581216) (lf 1116976278525132824) (lf 1581216) (lf 1581216)) (node (lf 9224371956932425629850) (lf 116559775957036) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9597722763) (lf 3326245) (lf 882793497022201864) (lf 9597722763)) (node (lf 31339370061833) (lf 878307492667850806) (lf 1098992666072973360) (lf 31339370061833)) (node (lf 128107132035209) (lf 17046683676) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 13690830906) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 3359063) (lf 76973062160396) (lf 44533509398541)) (node (lf 32439284441139) (lf 86871082516496) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412305) (lf 7600815249972386922526) (lf 53331750412305) (lf 53331750412305)) (node (lf 1126030764498567338) (lf 7822347327737772490804) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10671562903) (lf 13087408144) (lf 97866467393556) (lf 10671562903)) (node (lf 66524279136297) (lf 864774695634042904) (lf 66524279136297) (lf 66524279136297)) (node (lf 679959) (lf 8265069173412979130398) (lf 679959) (lf 679959)) (node (lf 136905641320661) (lf 8265096213702441074752) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 1728560) (lf 2617368583)) (node (lf 1368227) (lf 94561892663331) (lf 90167201693732) (lf 1368227)) (node (lf 125907840344261) (lf 9150539907251877609496) (lf 125907840344261) (lf 125907840344261)) (node (lf 1040479) (lf 9371765739143089799212) (lf 1040479) (lf 1040479))) (node (node (lf 42334217805837) (lf 3277107) (lf 936823494652919816) (lf 42334217805837)) (node (lf 10994736881380184383522) (lf 927847081589628992) (lf 104460852903992) (lf 10994736881380184383522)) (node (lf 13758980235) (lf 1008906378532012060) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 123158724870216) (lf 16040911047) (lf 16040911047))) (node (node (lf 720655664502898824) (lf 3162467) (lf 10738581518) (lf 720655664502898824)) (node (lf 31339638579221) (lf 6715389541134645952528) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573321) (lf 9371720695450234617886) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 7822284278442500816950) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330573028832560988168) (lf 878300893584719896) (lf 11007164452) (lf 10330573028832560988168)) (node (lf 94300641436780481642561560) (lf 7526983234382605828120) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1826967) (lf 11274764328) (lf 1826967) (lf 1826967)) (node (lf 8121147507) (lf 8855446071655795523656) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13745036271621) (lf 3195149) (lf 14161674320) (lf 13745036271621)) (node (lf 8412526040113757855906) (lf 13087719478) (lf 7674728331454972461094) (lf 8412526040113757855906)) (node (lf 15503794375) (lf 1080950779503951900) (lf 15503794375) (lf 15503794375)) (node (lf 1013431976714764448) (lf 9150512896649229615148) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 918828891447050372) (lf 3375425) (lf 639588116658765836) (lf 918828891447050372)) (node (lf 59926403964941) (lf 1080973874818842696) (lf 8560226106682844512324) (lf 59926403964941)) (node (lf 114912724082829) (lf 1116998268757737500) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 131956428636256) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 15944596496403) (lf 3375473) (lf 114358739402766) (lf 15944596496403)) (node (lf 134702322573477) (lf 139647641436176) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855446076609906966728) (lf 7379508364282998194206) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913457) (lf 1008911876090232890) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080612379) (lf 1335324) (lf 1098976176351641650) (lf 2080612379)) (node (lf 1423172670513905708) (lf 9150359763266782461976) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 14564368585) (lf 7379562412976084877352) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393833) (lf 122604674187272) (lf 66528440393833) (lf 66528440393833)))))) (node (node (node (node (node (lf 90119) (lf 13872496543863466164280) (lf 122606285062156) (lf 90119)) (node (lf 2080595979) (lf 100066497314844) (lf 10738303032) (lf 2080595979)) (node (lf 35738356244511) (lf 105563317338136) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272217) (lf 8855301938875533361192) (lf 15101272217) (lf 15101272217))) (node (node (lf 40134926082057) (lf 3440913) (lf 130856849883244) (lf 40134926082057)) (node (lf 10846928731713944436742) (lf 12885426211) (lf 93462246850602) (lf 10846928731713944436742)) (node (lf 8486430125394151096454) (lf 819747494782369820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876647) (lf 9150593961442522431532) (lf 876647) (lf 876647))) (node (node (lf 17043571204103) (lf 3178821) (lf 6124985642184786214924) (lf 17043571204103)) (node (lf 59926672416781) (lf 1144026463994478627) (lf 13154222148) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 1117002666804314140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803301) (lf 139654620758136) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801155093) (lf 3277173) (lf 882793497827508244) (lf 46732801155093)) (node (lf 134152566751380) (lf 7084369458605781860368) (lf 134152566751380) (lf 134152566751380)) (node (lf 8855446076609772716176) (lf 9371756724247253647390) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129454063665) (lf 1144026463994478650) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335443) (lf 8255332411) (lf 127554087092307) (lf 1335443)) (node (lf 105014166282391) (lf 774706000279396382) (lf 1310828) (lf 105014166282391)) (node (lf 139650863194270) (lf 7084369463003828371480) (lf 139650863194270) (lf 139650863194270)) (node (lf 1810643) (lf 8855446054063609479208) (lf 1810643) (lf 1810643))) (node (node (lf 110512261243017) (lf 3522845) (lf 78074452492296) (lf 110512261243017)) (node (lf 26940786663433) (lf 98966985719860) (lf 7248216112) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 12080021532) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990851) (lf 12214288438) (lf 1990851) (lf 1990851))) (node (node (lf 927828394321764486) (lf 3457357) (lf 747674507178983436) (lf 927828394321764486)) (node (lf 62125695672337) (lf 756683904920027152) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125265038) (lf 1144037459110920220) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925227) (lf 7527136372163099492404) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813060) (lf 3383707) (lf 765693303735009300) (lf 954862087250813060)) (node (lf 1107986125593821334) (lf 8265042144118633463824) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 8265006123018195828766) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 9371846814931498893376) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221568645) (lf 14093884496544902398014) (lf 122606687027238) (lf 13221568645)) (node (lf 123708011454609) (lf 13087604776) (lf 936838887815643172) (lf 123708011454609)) (node (lf 1630403) (lf 7822284261949826400280) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 810742494819418156) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3522857) (lf 8560027915313891016712) (lf 11476787339)) (node (lf 92919941079177) (lf 1144021519950659638) (lf 15570108464) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 918833285130780700) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 16643981370) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605734408) (lf 3391835) (lf 107761535320076) (lf 10035389090457605734408)) (node (lf 100617462112403) (lf 9150296708473952649232) (lf 100617462112403) (lf 100617462112403)) (node (lf 62128917192781) (lf 94568603549726) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429720636300764741676) (lf 9150593965840568942644) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546503) (lf 900827137522073616) (lf 107762072190996) (lf 10671546503)) (node (lf 31339638497305) (lf 1008889885857382424) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038938879508502) (lf 9150539910550412492830) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114405) (lf 9150593972437638709312) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 1728568) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 918841537910636588) (lf 127554355527716) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 9372062965723380514840) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826975) (lf 7527172396562072010796) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017453136398098436) (lf 3506487) (lf 8560145008904202862600) (lf 81000834017453136398098436)) (node (lf 1053936882281627786) (lf 1080969471201902627) (lf 1071971067906097208) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 113254932627484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 136353133035596) (lf 1908841) (lf 1908841))) (node (node (lf 936836693155217544) (lf 3342691) (lf 78069084061710) (lf 936836693155217544)) (node (lf 29140480991253) (lf 8855211853688846254096) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595473) (lf 109961766567966) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 9371846809433940754486) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954912905) (lf 954870333587488792) (lf 93469226172458) (lf 88520954912905)) (node (lf 3959840795) (lf 9371657641756916432920) (lf 3959840795) (lf 3959840795)) (node (lf 6510288981) (lf 139649252048936) (lf 6510288981) (lf 6510288981)) (node (lf 16712130803) (lf 9150539936938691559502) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 1106053) (lf 13872496542763149099064) (lf 1004417075643023374) (lf 1106053)) (node (lf 86871821664394) (lf 109955994902556) (lf 936856485370658884) (lf 86871821664394)) (node (lf 69823350956063) (lf 123155503644696) (lf 69823350956063) (lf 69823350956063)) (node (lf 761939) (lf 8265042157312772997160) (lf 761939) (lf 761939))) (node (node (lf 92918464454791) (lf 3391763) (lf 5460866824533992112136) (lf 92918464454791)) (node (lf 127005875314855) (lf 13423370312) (lf 93465736577066) (lf 127005875314855)) (node (lf 40136939708425) (lf 918826688060915740) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 9372062976718496792620) (lf 1892581) (lf 1892581))) (node (node (lf 9961593089371192508422) (lf 3293509) (lf 8781316788803793485836) (lf 9961593089371192508422)) (node (lf 95119232770189) (lf 1008922877850550356) (lf 127557308317776) (lf 95119232770189)) (node (lf 990906280989720716) (lf 1008918473160097820) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136904835899561) (lf 8264961099116549947444) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 6272631656766815633428) (lf 83418980840616371454885892)) (node (lf 34638441930803) (lf 1008885487811117072) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 8264961087021922041886) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 1144030862041055290) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1409359877) (lf 2056435) (lf 130856850292846) (lf 1409359877)) (node (lf 8191210140627843104910) (lf 810737553727979550) (lf 747687701855387684) (lf 8191210140627843104910)) (node (lf 4362592305) (lf 864774695634288664) (lf 4362592305) (lf 4362592305)) (node (lf 1827019) (lf 98967589650476) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793297612932) (lf 3473695) (lf 666607518889443336) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 918841538447507508) (lf 12751192112) (lf 57727112241161)) (node (lf 128106595147913) (lf 13422362652) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 116560447045686) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854093) (lf 3457359) (lf 765688909715030028) (lf 26939175854093)) (node (lf 62126769446929) (lf 900799095143366672) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412365) (lf 92369580261406) (lf 53331750412365) (lf 53331750412365)) (node (lf 8255299691) (lf 8855301945472603127860) (lf 8255299691) (lf 8255299691))) (node (node (lf 1677910023) (lf 3506559) (lf 81367618945044) (lf 1677910023)) (node (lf 31339772813353) (lf 8855364976076177129488) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 9150485867354883948574) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 8855355995265201438784) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 140204578889919) (lf 122607492284464) (lf 11074183301)) (node (lf 1008911880453079184) (lf 1008913530189774888) (lf 801730897383931940) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 7822320290746845429784) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305037) (lf 819749694074175532) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3326251) (lf 8560036922513145774088) (lf 1155085)) (node (lf 92919873962120) (lf 900825483422728227) (lf 936846584397103154) (lf 92919873962120)) (node (lf 7181279307) (lf 1144013269854748700) (lf 7181279307) (lf 7181279307)) (node (lf 7047274535) (lf 113262583201856) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417992841) (lf 3375457) (lf 9396125708) (lf 88520417992841)) (node (lf 1089971177462849698) (lf 7084306408210998558736) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 53331750363153) (lf 7379472335485979164702) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929871) (lf 864791188308705334) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1253401) (lf 89620398440472) (lf 127553281785876) (lf 1253401)) (node (lf 66524816023593) (lf 6198817661073102192664) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023641) (lf 9371954882630858309662) (lf 2023641) (lf 2023641)) (node (lf 136905641205941) (lf 7600977402648716738632) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 950373883738456132) (lf 13355835527)) (node (lf 95119098552453) (lf 1008913530458210348) (lf 936839987327270950) (lf 95119098552453)) (node (lf 1630279) (lf 819741997224149020) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348696) (lf 9150485875051465343020) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95117487743109) (lf 3277113) (lf 1044909887589253128) (lf 95117487743109)) (node (lf 3288703019) (lf 1144019866924613667) (lf 884792) (lf 3288703019)) (node (lf 59928551661581) (lf 139646432919580) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454227529) (lf 131955220676686) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10134659219) (lf 3195245) (lf 855761998687174670) (lf 10134659219)) (node (lf 7852204085) (lf 100065222246416) (lf 7852204085) (lf 7852204085)) (node (lf 132506252353741) (lf 123155906297886) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341966) (lf 9371954895824997842998) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 720660063086346376) (lf 1144003925751349272) (lf 104464342564912) (lf 720660063086346376)) (node (lf 4362559533) (lf 9371702677753190219800) (lf 4362559533) (lf 4362559533)) (node (lf 6510288969) (lf 8264961092519480180776) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 9371954912317672259668) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1597573) (lf 136905708437720) (lf 14966489108) (lf 1597573)) (node (lf 10551960965571011592206) (lf 116559171977244) (lf 1071971071261786192) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 6715425574329711493144) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 9150503887250951602216) (lf 680011) (lf 680011))) (node (node (lf 84122371432581) (lf 3408153) (lf 630578718380752904) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 15033172003) (lf 11409391658) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 1144006672784883740) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 109963242962996) (lf 1876131) (lf 1876131))) (node (node (lf 113809185431687) (lf 3408201) (lf 87970325921804) (lf 113809185431687)) (node (lf 11611226252) (lf 1144037463741677664) (lf 1071984262045859944) (lf 11611226252)) (node (lf 100949364644900102929465414) (lf 954876376337989660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789159081) (lf 900818886352912436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516071190661) (lf 3506553) (lf 7674584206371291693076) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 7527136352371890192400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 900806791725006878) (lf 1744981) (lf 1744981)) (node (lf 132507124957392) (lf 1144046255204073530) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 2483134469) (lf 16779215068) (lf 1826976) (lf 2483134469)) (node (lf 106113677910169) (lf 900827138461597726) (lf 765702099828031524) (lf 106113677910169)) (node (lf 1581246) (lf 954846689523875864) (lf 1581246) (lf 1581246)) (node (lf 2056395) (lf 109962706092076) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3195173) (lf 87970057420808) (lf 1006739467)) (node (lf 31338833158153) (lf 1144013269854871604) (lf 1044949469739221040) (lf 31338833158153)) (node (lf 128106595131529) (lf 15033171996) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 139650191573046) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398543) (lf 3424597) (lf 76973062094860) (lf 44533509398543)) (node (lf 11216124835161333661712) (lf 1143993478645252112) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843434569) (lf 7084306415907579953182) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943787) (lf 9371846808334429126708) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 878288798419763216) (lf 801722101290909716) (lf 3691241495)) (node (lf 35737953558553) (lf 810731499300290584) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 9150503881753393463326) (lf 974937) (lf 974937)) (node (lf 13724918087124272316468) (lf 8265069192104676802624) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 1006706695) (lf 1148555359906676926) (lf 122609505796144) (lf 1006706695)) (node (lf 352291) (lf 819749693805658147) (lf 97867541135396) (lf 352291)) (node (lf 97926681079912863791333380) (lf 8265069170114444247064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810637) (lf 8264961094718503436332) (lf 1810637) (lf 1810637))) (node (node (lf 24740957921293) (lf 3260721) (lf 936823494652854280) (lf 24740957921293)) (node (lf 127554691580040) (lf 918841539252813888) (lf 11946262578) (lf 127554691580040)) (node (lf 99740291179273090748661770) (lf 918834384642424860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 136352327729216) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3490145) (lf 87970460139534) (lf 114908697043081)) (node (lf 1482805) (lf 8855193839290336739344) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 8264916051025648255006) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584176538450182222) (lf 7379562420672666271798) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330573011789929414664) (lf 878296495538143256) (lf 90170691354660) (lf 10330573011789929414664)) (node (lf 94300641436780481776877608) (lf 6715326495137909162008) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728663) (lf 94569274638376) (lf 1728663) (lf 1728663)) (node (lf 16443416757) (lf 8855365006862502707272) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1122313) (lf 3211529) (lf 122609506025552) (lf 1122313)) (node (lf 99517413499013) (lf 1144021519279570988) (lf 936839987327336486) (lf 99517413499013)) (node (lf 5302181895) (lf 927828389891653660) (lf 5302181895) (lf 5302181895)) (node (lf 123709622460577) (lf 9150503889449974857772) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 774698310208405636) (lf 3277117) (lf 5460875833932270125068) (lf 774698310208405636)) (node (lf 59926403964965) (lf 927851487487967304) (lf 107764890763326) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 954868679756480540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 131955623329876) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013756563) (lf 3342701) (lf 104463134605326) (lf 12013756563)) (node (lf 7852171301) (lf 123154966773776) (lf 7852171301) (lf 7852171301)) (node (lf 123709085524113) (lf 6715425577628246376478) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 918839882200645690) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972865490711134344) (lf 107213658325020) (lf 130852622024752) (lf 972865490711134344)) (node (lf 4362510365) (lf 774702702684110872) (lf 4362510365) (lf 4362510365)) (node (lf 5973286937) (lf 927833887450021928) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 122604673695752) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1597575) (lf 2056315) (lf 122607493185586) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 136350381572124) (lf 1099005863165591656) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 8264952076524132401176) (lf 140200551833759) (lf 140200551833759)) (node (lf 614427) (lf 9150512894450206359592) (lf 614427) (lf 614427))) (node (node (lf 110512261111941) (lf 3522841) (lf 6124958618387998687240) (lf 110512261111941)) (node (lf 31338833174565) (lf 16644595832) (lf 97863783039024) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 900814488306286620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 123157382692916) (lf 1892515) (lf 1892515))) (node (node (lf 711647915559436422) (lf 3244363) (lf 6272631652368769122316) (lf 711647915559436422)) (node (lf 26941055115281) (lf 6641512492847125954576) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644899552838074382) (lf 1008922871206674460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855486620552901755048) (lf 1008905279020417076) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3244411) (lf 747678905762365460) (lf 810731505810817156)) (node (lf 135802505322675) (lf 9150449830861283524624) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 1116979577060016158) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255348851) (lf 7822320312737077985344) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 4630814725) (lf 16779215068) (lf 1044957720103157796) (lf 4630814725)) (node (lf 123708011454623) (lf 1008913529518686238) (lf 93469494558756) (lf 123708011454623)) (node (lf 565315) (lf 1143997876692008984) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 123156845821996) (lf 1810525) (lf 1810525))) (node (node (lf 10403029131) (lf 3162407) (lf 1044923083607834632) (lf 10403029131)) (node (lf 57728186064937) (lf 900827140072210486) (lf 13959299120) (lf 57728186064937)) (node (lf 8560262142083443769540) (lf 819754091852234780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 13825065018) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398537) (lf 3424599) (lf 1071933684510556172) (lf 44533509398537)) (node (lf 92484965266054652776169490) (lf 6641539514444890226704) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843434513) (lf 7822176178857304195102) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722662989) (lf 8265096207105371308084) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268893319) (lf 878300893047848976) (lf 936830091722686484) (lf 10268893319)) (node (lf 66524279136281) (lf 900803493189877784) (lf 66524279136281) (lf 66524279136281)) (node (lf 778263) (lf 9150512888952648220702) (lf 778263) (lf 778263)) (node (lf 136905641320629) (lf 8855392024062220468288) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 1826864) (lf 4764852231)) (node (lf 1400995) (lf 900814488306286627) (lf 1098968476816965668) (lf 1400995)) (node (lf 125908377215173) (lf 9371900836136794882072) (lf 125908377215173) (lf 125908377215173)) (node (lf 778271) (lf 1008900880973905964) (lf 778271) (lf 778271))) (node (node (lf 80999653353768227677749252) (lf 3309875) (lf 1044909887320424456) (lf 80999653353768227677749252)) (node (lf 10994736873683535806474) (lf 954868685058244672) (lf 12751192120) (lf 10994736873683535806474)) (node (lf 15772278987) (lf 1116992771199516700) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 136352864600136) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674566190327676371080) (lf 3195235) (lf 90169483231246) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 774698304637599760) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178595529) (lf 98966650126366) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 8265006136212335362102) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560971784) (lf 878301993096364056) (lf 91270202916902) (lf 10330573028832560971784)) (node (lf 4228341811) (lf 7822131139562495524888) (lf 4228341811) (lf 4228341811)) (node (lf 2023623) (lf 105564391079976) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 8855365009061525962828) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 40134925950981) (lf 3244301) (lf 14966980688) (lf 40134925950981)) (node (lf 8412490009117514285188) (lf 475171) (lf 107763280150566) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 1116979577059786780) (lf 13490512007) (lf 13490512007)) (node (lf 1013431976714698912) (lf 9371873825534146887724) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 918828891648401540) (lf 3440961) (lf 7010402336126691033100) (lf 918828891648401540)) (node (lf 3288703013) (lf 1144024269602144328) (lf 936856481880997956) (lf 3288703013)) (node (lf 112713566560397) (lf 1144019866924613660) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 136354475212896) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46730922074131) (lf 3457393) (lf 127552879132686) (lf 46730922074131)) (node (lf 134702322573461) (lf 6715425569931664982032) (lf 134702322573461) (lf 134702322573461)) (node (lf 8265082710607389065360) (lf 7527082316872943042590) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856716849) (lf 1080969471201902650) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1946378259) (lf 548892) (lf 11946688562) (lf 1946378259)) (node (lf 1423169371576303644) (lf 9371720692151699734552) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 16711885013) (lf 7527136365566029725736) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393785) (lf 1071979315988381704) (lf 66528440393785) (lf 66528440393785)))))) (node (node (node (node (node (lf 155659) (lf 13872496543863466033208) (lf 14966423564) (lf 155659)) (node (lf 3959676955) (lf 107214597963804) (lf 130852622024760) (lf 3959676955)) (node (lf 69823350956091) (lf 109961363914776) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885001) (lf 9371810772940340330536) (lf 16711885001) (lf 16711885001))) (node (node (lf 79791760605864921497911300) (lf 3457297) (lf 134155384815724) (lf 79791760605864921497911300)) (node (lf 10847144912192706764834) (lf 12886237248) (lf 93465736511530) (lf 10847144912192706764834)) (node (lf 1646665) (lf 92362869375004) (lf 1646665) (lf 1646665)) (node (lf 876579) (lf 9371954890327439704108) (lf 876579) (lf 876579))) (node (node (lf 43432789811215) (lf 3195205) (lf 666609713886167052) (lf 43432789811215)) (node (lf 3020201997) (lf 1144026468625399884) (lf 1044949470007853136) (lf 3020201997)) (node (lf 936861435992506508) (lf 1144024264971190300) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789388489) (lf 819754092120686644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46731190509573) (lf 3342709) (lf 1044923084413141012) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 864770297587777552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 819741997492781086) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 1117005965339246650) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1597587) (lf 8255266875) (lf 127557510103144) (lf 1597587)) (node (lf 105014166282383) (lf 774708756708950046) (lf 15973220462) (lf 105014166282383)) (node (lf 139650796011678) (lf 7822239225953552613400) (lf 139650796011678) (lf 139650796011678)) (node (lf 1810635) (lf 9150593959243499175976) (lf 1810635) (lf 1810635))) (node (node (lf 6198790635083801870468) (lf 3359007) (lf 6124985639985762959368) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 864790095440904244) (lf 130849266139184) (lf 57727649128487)) (node (lf 128106595147973) (lf 12214255644) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 105565330604086) (lf 1990819) (lf 1990819))) (node (node (lf 927828394254614662) (lf 3359055) (lf 747674507715854348) (lf 927828394254614662)) (node (lf 35737416572945) (lf 9663905808) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092016033906830) (lf 1117024657037197340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976939) (lf 7600923348458071916596) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3408255) (lf 765693307761541140) (lf 1237015)) (node (lf 1107989974220062870) (lf 8855337954478412857360) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406084) (lf 9371810767442782191646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 7600977398250670227520) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000375941) (lf 14093884496544365527102) (lf 122606687453222) (lf 10000375941)) (node (lf 864779649745617040) (lf 878301994170105896) (lf 1044925280483147812) (lf 864779649745617040)) (node (lf 1663171) (lf 8265006119719660945432) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 8264952087519248678956) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3162411) (lf 90169080578056) (lf 13624270987)) (node (lf 128104447402149) (lf 105564055535674) (lf 130849266565168) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 954862082686615580) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 17046683706) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724190736521) (lf 3490139) (lf 8560226075896518934540) (lf 79724190736521)) (node (lf 133602945179827) (lf 9371657637358869921808) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395921) (lf 6641602572536254922782) (lf 53331750395921) (lf 53331750395921)) (node (lf 13429734148748914294828) (lf 9371954894725486215220) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 12282224791) (lf 918841536031588368) (lf 8560226080294565445652) (lf 12282224791)) (node (lf 66524279119913) (lf 1080947480969052184) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777875) (lf 9371900839435329765406) (lf 1777875) (lf 1777875)) (node (lf 16712114389) (lf 9371954901322555981888) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 1826872) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 927836086473162787) (lf 11006738468) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 756691601501437980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 7600959372857044434988) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743115) (lf 3522871) (lf 7674728314962298044424) (lf 95117487743115)) (node (lf 128654337392778) (lf 1080969474624847936) (lf 13959299128) (lf 128654337392778)) (node (lf 44535388872717) (lf 123151745237020) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 139651667968076) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3211625) (lf 936826793187737614) (lf 1204243)) (node (lf 64324987412501) (lf 9150359758868735950864) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556937) (lf 112160789856286) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 8265096208204882935862) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 119307817394325) (lf 1008913529116033048) (lf 11409817642) (lf 119307817394325)) (node (lf 8254873651) (lf 92369177608216) (lf 8254873651) (lf 8254873651)) (node (lf 5973385289) (lf 7084360464600666636328) (lf 5973385289) (lf 5973385289)) (node (lf 17114800375) (lf 9371900865823608832078) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1138821) (lf 136905641238745) (lf 122605076840462) (lf 1138821)) (node (lf 1946329101) (lf 109964249595932) (lf 1044942876427747396) (lf 1946329101)) (node (lf 34638576148511) (lf 131951596797976) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 7600977385056530694184) (lf 761931) (lf 761931))) (node (node (lf 92919001325703) (lf 3178773) (lf 720652915320127496) (lf 92919001325703)) (node (lf 819747502366670982) (lf 13691805772) (lf 11408965674) (lf 819747502366670982)) (node (lf 57729796874311) (lf 954855485616750620) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 100067638165556) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365067) (lf 3342661) (lf 81373255860236) (lf 87420906365067)) (node (lf 95119165653132) (lf 1080980471888609364) (lf 1071971067906326608) (lf 95119165653132)) (node (lf 1695823) (lf 1080976068271767580) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 9150404814656219037748) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190675) (lf 3424633) (lf 738671705970737172) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 1080943082922786832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 9150404802561591132190) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 1080987063388209210) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2483101701) (lf 2056427) (lf 134155385176180) (lf 2483101701)) (node (lf 8191210140627843072142) (lf 819744752982736926) (lf 7674593222366639472676) (lf 8191210140627843072142)) (node (lf 4362543153) (lf 900803493190123544) (lf 4362543153) (lf 4362543153)) (node (lf 2056415) (lf 100067101294636) (lf 2056415) (lf 2056415))) (node (node (lf 7379454317793767399558) (lf 3490079) (lf 8781316786604770230280) (lf 7379454317793767399558)) (node (lf 31339370061861) (lf 954870335466537012) (lf 936856480001851440) (lf 31339370061861)) (node (lf 119311039013061) (lf 13690830876) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 123157516910646) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 3539279) (lf 93467883945996) (lf 44531361898509)) (node (lf 11215908654132547092496) (lf 918813493921284112) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 62127843434573) (lf 6641584558137745408030) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960491) (lf 9371810779537410097204) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 3539327) (lf 882786895388868628) (lf 3691192343)) (node (lf 31339772813337) (lf 711652306021744664) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 9371846796239801221150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 9150503900445091135552) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 13221666949) (lf 140204310388927) (lf 14965735472) (lf 13221666949)) (node (lf 1008911880453030032) (lf 1144021519011135528) (lf 7674647265562168016932) (lf 1008911880453030032)) (node (lf 42336097181701) (lf 8265042148516679974936) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843421) (lf 7379517379178834346028) (lf 1843421) (lf 1843421))) (node (node (lf 15944059559947) (lf 3178801) (lf 91268592222216) (lf 15944059559947)) (node (lf 127554691580068) (lf 900825489529700416) (lf 11945836594) (lf 127554691580068)) (node (lf 5167996939) (lf 100059450884124) (lf 5167996939) (lf 5167996939)) (node (lf 7449927719) (lf 116561118134336) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059465) (lf 3408225) (lf 130851279847436) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 7527028265980833103888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843385361) (lf 7527046288075924013086) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574823) (lf 1008906378532044854) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 31337759301641) (lf 107212584484888) (lf 130851816718356) (lf 31337759301641)) (node (lf 66524816023577) (lf 6346391613663047041048) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777815) (lf 9150666011339979096094) (lf 1777815) (lf 1777815)) (node (lf 136905641074869) (lf 8265060189303468556360) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 116011630952516) (lf 11208417415)) (node (lf 125905692598437) (lf 1116987273641295907) (lf 1044926379994775590) (lf 125905692598437)) (node (lf 5302198343) (lf 86865311154204) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348688) (lf 9371846803936382615596) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112709673787525) (lf 3391803) (lf 127552476479496) (lf 112709673787525)) (node (lf 26941055131661) (lf 1144019866924638272) (lf 15972810808) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 900825483422728220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 136353267253326) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 3244397) (lf 1071934784022183950) (lf 10403094675)) (node (lf 31339638464533) (lf 9664151568) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 131951999451166) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983758) (lf 9372026953419035902006) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7969714099905612644488) (lf 1144021517937393688) (lf 114359947362352) (lf 7969714099905612644488)) (node (lf 4362559517) (lf 94568200896536) (lf 4362559517) (lf 4362559517)) (node (lf 8120967257) (lf 9371765736944066543656) (lf 8120967257) (lf 8120967257)) (node (lf 16577880247) (lf 9372026969911710318676) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1138823) (lf 1121531563521933528) (lf 122606956314666) (lf 1138823)) (node (lf 10551960982613777399830) (lf 116561319460892) (lf 13959954512) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 810731499703140376) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007699) (lf 9371864816135868874792) (lf 1007699) (lf 1007699))) (node (node (lf 92918464454789) (lf 3424537) (lf 7010393326728413020168) (lf 92918464454789)) (node (lf 1035927981061849222) (lf 15033172035) (lf 97860293378096) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 11543085084) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 112162266251316) (lf 1925351) (lf 1925351))) (node (node (lf 113810124972175) (lf 3424585) (lf 855771899526365196) (lf 113810124972175)) (node (lf 95119165653132) (lf 1144046259834699888) (lf 15570141288) (lf 95119165653132)) (node (lf 100948774286038799349235726) (lf 1008919572671741980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835670185) (lf 918833285130829876) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108257235077) (lf 3539321) (lf 738671709997269012) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 7600923328666862616592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 954849988058759198) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175186128) (lf 1144050653250650170) (lf 16175186128) (lf 16175186128)))) (node (node (node (lf 4630618117) (lf 2048244) (lf 1004393987374891044) (lf 4630618117)) (node (lf 123705863954585) (lf 918841536971112478) (lf 6567806592340562624548) (lf 123705863954585)) (node (lf 12953567392) (lf 1008889885857628184) (lf 12953567392) (lf 12953567392)) (node (lf 1663131) (lf 112161729380396) (lf 1663131) (lf 1663131))) (node (node (lf 5033271307) (lf 3227941) (lf 801728703729385480) (lf 5033271307)) (node (lf 57728185999397) (lf 1144021519816441908) (lf 114356457701424) (lf 57728185999397)) (node (lf 128107668971721) (lf 16107044892) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564549) (lf 12885426234) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175837705) (lf 3473749) (lf 9395634188) (lf 26939175837705)) (node (lf 91882494649641645356941328) (lf 6198817656675055681552) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 44535523123217) (lf 7379454321087469649950) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846250155) (lf 8265060178308352278580) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691175943) (lf 774698303698001936) (lf 7674647256766074994708) (lf 3691175943)) (node (lf 66524816023607) (lf 819738698689249304) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 9371864810638310735902) (lf 729111) (lf 729111)) (node (lf 13724904574675183108148) (lf 8855365002464456196160) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617319431) (lf 1148553160883421374) (lf 127558314950704) (lf 2617319431)) (node (lf 417827) (lf 819749701120606252) (lf 936838887815708708) (lf 417827)) (node (lf 97926681115943859833552900) (lf 9150512885654113337368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 794719) (lf 8855256905078282829868) (lf 794719) (lf 794719))) (node (node (lf 42333143965709) (lf 3162419) (lf 1044909887320358920) (lf 42333143965709)) (node (lf 127554691563656) (lf 927847081589604387) (lf 130853829984306) (lf 127554691563656)) (node (lf 13893214411) (lf 927841584031383580) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 139650862661696) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817677) (lf 3514795) (lf 936836692953399310) (lf 114909770817677)) (node (lf 3825639475) (lf 9371702673355143708688) (lf 3825639475) (lf 3825639475)) (node (lf 132505178595533) (lf 8855211861385427648542) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 7527136373262611120182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560988180) (lf 13087473688) (lf 1044925284241702948) (lf 10330573028832560988180)) (node (lf 94300641436780481776877592) (lf 711652307900809240) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1827015) (lf 98967321215016) (lf 1827015) (lf 1827015)) (node (lf 9150688575524852891828) (lf 8265096218100487585864) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 13745036271623) (lf 3227913) (lf 1071972723750453328) (lf 13745036271623)) (node (lf 125906229502117) (lf 12080930868) (lf 1044926379994841126) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 954849988058529820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 9371864818334892130348) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 918813498284261508) (lf 3326269) (lf 720654015100207116) (lf 918813498284261508)) (node (lf 3020251149) (lf 954873085252239432) (lf 8560226103384309628990) (lf 3020251149)) (node (lf 100344827939109294114897932) (lf 1008911876090232860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807456308923179341512744) (lf 136353669906516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 7674728318260832927758) (lf 7748434236364146507923)) (node (lf 7852171285) (lf 131951059927056) (lf 7852171285) (lf 7852171285)) (node (lf 132505178546321) (lf 810734798238023710) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 927847081589604410) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972865490711117960) (lf 94568939094044) (lf 1310768) (lf 972865490711117960)) (node (lf 4362444829) (lf 7822194189957278826520) (lf 4362444829) (lf 4362444829)) (node (lf 8120901657) (lf 1008898681950650408) (lf 8120901657) (lf 8120901657)) (node (lf 9372063017957968363702) (lf 122604673761288) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1204363) (lf 8523833459) (lf 14161281080) (lf 1204363)) (node (lf 88521357615255) (lf 139648916504604) (lf 15570567272) (lf 88521357615255)) (node (lf 105565935550622) (lf 9150395792063801491480) (lf 105565935550622) (lf 105565935550622)) (node (lf 1007643) (lf 9371873823335123632168) (lf 1007643) (lf 1007643))) (node (node (lf 92919001391241) (lf 3375389) (lf 639585917098639368) (lf 92919001391241)) (node (lf 22542605918217) (lf 17046683683) (lf 11945787440) (lf 22542605918217)) (node (lf 99135754491495030974873608) (lf 918828887084204060) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990891) (lf 131953475846196) (lf 1990891) (lf 1990891))) (node (node (lf 7600770206283894702214) (lf 3342667) (lf 738667307924226060) (lf 7600770206283894702214)) (node (lf 62125695672361) (lf 684626312090026000) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297862) (lf 1117009263874179100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150634525732254580904) (lf 1116991671687921716) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954846693886673028) (lf 3277179) (lf 7231871355800711905300) (lf 954846693886673028)) (node (lf 105015642742935) (lf 9371810759746200797200) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 1144001175226892318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 8265042170506912530496) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 9463472261) (lf 1999068) (lf 122606553235492) (lf 9463472261)) (node (lf 106113677861009) (lf 1080971123556745246) (lf 801730896981262372) (lf 106113677861009)) (node (lf 581699) (lf 7379562404179991855128) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 131952938975276) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3211559) (lf 10738532360) (lf 11476770955)) (node (lf 57727649128457) (lf 918841538581725238) (lf 127550597431344) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 98959939239964) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 14227767354) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389073414974177288) (lf 3490135) (lf 9395699724) (lf 10035389073414974177288)) (node (lf 92487031319406406334308386) (lf 711647909854298128) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395977) (lf 8264898036627138740254) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148749317144620) (lf 9150539922645040398388) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12282175639) (lf 878301992559493136) (lf 1071938082557067284) (lf 12282175639)) (node (lf 35737953542185) (lf 918817891967795224) (lf 35737953542185) (lf 35737953542185)) (node (lf 974919) (lf 9371873817837565493278) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 9150539929242110165056) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4765048839) (lf 3227907) (lf 122608297689144) (lf 4765048839)) (node (lf 1466531) (lf 900814494413422636) (lf 11006312484) (lf 1466531)) (node (lf 125908377247941) (lf 8855446045267516456984) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 1080958476085575724) (lf 1843423) (lf 1843423))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 9127264264) (lf 81000833945388945089052676)) (node (lf 94569476931722) (lf 954870336271843392) (lf 936856480001851448) (lf 94569476931722)) (node (lf 13893197963) (lf 1144014369366392860) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 139651399532616) (lf 16577781927) (lf 16577781927))) (node (node (lf 936828446616682632) (lf 3228003) (lf 747675606690611214) (lf 936828446616682632)) (node (lf 3557187621) (lf 7379472327789397770256) (lf 3557187621) (lf 3557187621)) (node (lf 114912858284177) (lf 100066161770526) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 8855301946572114755638) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929301) (lf 878307490654584856) (lf 91270202982438) (lf 88520954929301)) (node (lf 4228341803) (lf 8264852997332330070040) (lf 4228341803) (lf 4228341803)) (node (lf 1630359) (lf 113260972589096) (lf 1630359) (lf 1630359)) (node (lf 8121147495) (lf 9150539935839179931724) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 22541666230281) (lf 3293453) (lf 127558314983528) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 1335354) (lf 127554489745446) (lf 8412526037914533249156)) (node (lf 15503843527) (lf 1144001175226662940) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976446263456) (lf 8265096202707324796972) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1171471) (lf 3506497) (lf 7674485122781442850828) (lf 1171471)) (node (lf 59926672416805) (lf 927853686511222860) (lf 8781587035567761784900) (lf 59926672416805)) (node (lf 114912724033677) (lf 927851479636181020) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 139653010145376) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46731190509587) (lf 3482023) (lf 9530343438) (lf 46731190509587)) (node (lf 134702322458773) (lf 810727101656629264) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855378520966094717072) (lf 7822230222052832739358) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695761) (lf 1144019866924613690) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378251) (lf 1597468) (lf 104464342564920) (lf 1946378251)) (node (lf 1423172670111186972) (lf 98966247473176) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 14564368537) (lf 7600923341861002149928) (lf 14564368537) (lf 14564368537)) (node (lf 66528440295481) (lf 9127485448) (lf 66528440295481) (lf 66528440295481)))))))
set_option maxRecDepth 524288 in
private def p36117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19daa2ec70528ba1aa2476c8ed0d1625e44b054618b820752a2fc08103a951764178834a8b717b42a6866aa8b3194c2d554578c86500a9e0c58d27815156a0181ab12b2085c458c9031161514e326856f0cf1514631c8838a89f0dd492a48e39322238aa26c6430be2500c0eb944b92a251264c88896a88f1fa43f286a8a7e726949f951ff904647fc0fb9404a88b23ec47f89a512ae229c4aa82170c2619b29eed3dd1345510e3af851ea883198c20d822b0c72214aa0fd41f114d50fe41988310d5150f62c888310f5550ee08b8520a873163432885aaa86f16342d5543588b2169aa19c55909ae14128ffc1b5280147b68ff842f23d950c62c685a6a85f255c4aa542d82e20d2a99fc8a1112902c699f81d6815f02bc00680b0a857193c41c53eb8e0a4faaa14c7bd0f9a1aa2a13c7e70cc61ee43e2882b10a250963ab875b0d51508e30581f0a8430ebc1c954198cb65062a0fc9a512994fce32d93f2a83b199420b81c70455506e3ec8818a83319b44a689a527e7229c4d193f2a82f182c9f454158416043c11453f78bd6161c9fb48e79206239aa09c95512ae23faa08c6070e222062a07c94d281b26944d1540b82560842a04c6551075501e32d87e308162112a02c65b0fc6105442254038be219b29f7c65f27dd500632e8405040e085a9ffc0d70102423a9fec4a5126724cc48ac9a112294fee2c385e50b3e4fe69ae9326a7ef167c0eb93f59266268444a53f3842e170c42253f19266268445453ef8c064f929f6c6d110a14fae3f386630df21aa4419875710a14fa60df81f0a7cf1ee43e286a8915f255c45748a1934222829f2c64f0cf54f8e40393e192aa255c4ca53df914e4f764d288faa7b706fc3f983a2a7b3229c4d2889ea6ef197c9bb53d78fce4f563e782678bfa205201ec03d04cd4f4e32884590b514f461e785f703b54f3e05f937a8dc31b8436f85e2a79b1cd43b353c78fe6214a9dcc69f0d4605d41a853ab8d6a1d029cac9951137255c44d48c9865e4e5445a40fd8dae4eaa07cc0f9001e03f245ec25f278d1a0602d8251117a0a24340868504ca4ee49e148bd84a222f445f8999133622cc46482650d064f0a9e5c0690bc521be2e585cd10dd23d64bc88f4a79320ac41c53c782e20df49c153c5916a266c47453c381720b729e0c64b0b554efe3038717102d4ef63298838a7771c9c3a253b9918e22ca486c94b12194ede47983faa76b1b4c354496b8ee625aa9d9c47d00514ec612f86970d3e0a5c00c8352a75f097c00b801f052e1a641a953ad84a21ae41ba8264831716640c553658bf6178a4c3c6bd0e3921ae0279364903721ac4c348139026173440d53ab80d60a5a43dc99b10f54ea632a883890b7216c005485d90ba002a9d3c7370c754e964c4896e9307260c4cd8966912322444c4887ca74717ec2d548d79332235a438c87111394e8631a850892d71c9c364873f0d1625ac4cc895a906f20dc314883e88d7110c235539f80e2178a9cec6d10e3526164bc8984a7374e544b6539989da3a5a9cbc06b05254e564cd88d0a6ff09649bf53938d1622fc4cd895c92eb21ac4ba5391933222f2460c25900a21b1c13f486190c223024b2c68b10d625929c7c8bd1332233a9c6c1c9074d236e4cd88c890cb219446d538b888601443638466a713110c02886c708d1231e4cc88c691b322fc286c99b11b1141e28686270a0d21fe4b9894b10fd4e1e43e9385931224229c1c7a506a14e0612c80510d8e09f245bc989116d0b9639c80c905c94dfe36287a506a20044140537d91961cbc4afc86112be1a2a9bdc73505c54de6463899912d54dde32585f90cf13f5612a805b05113f364418bad934a229a5d5c6bf0e3104962e288ab132224f2091c123002e04925d4c7a506f61f5a5d1cba317562ea42a0852b17592e8e7e68ba9174e14bc5d14fcd9f9a3f442988fd49f9b152429e8fcc9fbb0eec1e88c249757153c2a185371fb92ea65d48bab0a6a2e829bac0570d9a0a22063c0c3018e18ea48cc7dd101610c44c7899111f921be32f867510a218d428f486d93262654436886f1232226c25185c103b14dce4c9937192fe2462391c65f0c0215d433c47218e461a34390536f8cbe180c33d536d8cbe155426b8520a69719849a5536b8e6a1da29b4c73705c54d9e9b18764a66f4cdc11884c7841600a2260c4c70b9613029b2c4430b4a1b0c23553638e661cc431d53618c1207ca9afc60903e94d764a7935b934224ca065c20b019524d6323859d042224d49acc99111454d5e32182110cd64d5645089a1129d4d4e26584f0a69b137c29342d384b2096c169484d8cc6178c426863aa69318042ad847926924d3426284dd0da21c543b35351833207ca2dec5c30b7a21129a7c66108f2135c2a98520a69b197c2ad934b88f214929a4c4790cbe156c29053478cbe159c3268676a68b135c2815343a192434415590d68edb1cd4173476b8eda1a5c3b5534183b64cfe45389a511254cf630581f4a6771974103882304324ce642281f7915e255c4d641ed83ee173c0f653378382082411853358d7a1c62999c65d03f64ca2998c33b07254cbe2ee85cd265b0294261532b8bee0ef4403532988124c92993c6570bca18fc3365325836a085a991c6410a8e13c2990c6570aa217c4338531f8be219a205ec0bd018218ea98ec25104cd) (ReplayFast.packedGroup 6 0x4daa9b4c25d26d14d36330934c8edb09743b6428184b20a0213fc25904fd118e221846288d3110c23447ab8b221eaa0bbc59302ed09ee12c827a84fb096413e427984b209e214ac25b05290a5e12d829685bf097416f467d8cbe19f233dc65f0cf519e632f86788cef197c33b429384b60a4a148c25b05210a3e12d828e8b5f16342d745a98b1a16a22d6c58d0b59138622384e088cb110c23244678886119a290c6610a4119fe32f867e890b111424242e784ba0b9a170c25d05c10b8e12e82e28a471984291451f8cc2147a292c6610a49149e330852690b3198c42c48518cc6214242ac66310a90d4612f835086a7097c1a9434f84be0d3a1a5c25f06950d3612f834cab2306fc99e422f8cca08ba114c665045108ae332822a845b199411648538cc6214a42bc66310ad55be300956ea99f20aca67558f8832527a172c25d05c94d1e3009346ab1b06e40f755258a865492ac5c045014d562640a881329a61f94a2e42318cca08c2ac3c4012ac1561623d85e2ab07085430e8516ab0306bc98fc5f10cae076ca25931eaaff135c284557da91e201aabdc159015d55e60d7839688bb16343e8845ca7db1fc49f6557790564f1aa8ac1852a2955d6369871e907f1f4c41f557383e207d40c89492a82b1994a0a5571877206bc9fb556f8cbe19342b38678a9a3195c1dc94d0a74b0cac3c54909a74a2422a31c65f28c524562379353093a2454491556d8d821c72ab5c07506560512a01c1bf03e51ef63f3881510321ef49f549559266126a44bc657280625544a889571322265444b954aa8af195ca2b5569821e044c014554b8bee0f4404286f52a9519b632b866caacf0eec3f08806aacb17dc1e880850dea076c9ca880aaac719342aa8502aac319740d58216aabf14cca8153dda7ba10c2aaec179286d229e2db88a6aab720bc41686a8aab3156428154518c56514248bc991122d555ea2581d2aaab17d40ed55538f9220da44ec89d093a240c48d5551aa3e126aaa7c82b2811229648188a4a8e3193ca38554d810a2d7aaa5d50b03b55526aa28e32aa8f193ca43554587de38c2aa1c7c10fa65092aa0c80b1316268e4d2865b13462112a9fc65f27c954f69f0880aaa77035c84c55398fd654de3e48814aa6b208c32d84110fc62112a99c643104608042099419a83216dc2da9338aa631fac40c552f8f92204aa38c65f047651c2a96c6630ebe214442a87f3083d54ae2f7882308265062a1dc66508f2157ca1d55298776549e3f0880aaa4b1bd40419523889612922d5c5ff0b554f1e332841d278d5486332875f022e21442ee9468aa3f249c489551d82820aec09f551b81de00a22cec5870b39546606b85472291545e0c086472a2b1ecc9fb55138af2091aa88c6472a1f060c9fb550d810605129efc65d27bd229e32e843111f623f44d28991114e263c10b950b8b86202aa84c3cd2551541e48b8991110954162259302aa0711bc25154b58c9252d2a80c32b258953fe45389a51316202a9dec7c7277951662fe9458a9fb0ecc1948430a9f7182c40a54f984b20e0aa7bc8190daa178aa7ac7e7102953ce225849aa98f18ac41e54a9881a1f741e6865d035617dca6394a8a9e32374433c00b1296219aa77c64303f6515632e94548b571f542d5537b84ba4deaa76c1ab03ad53ae5b480d71ced53a65ad80d71ca14c9632e84152649539e2c381790b3d510e23c9442a9cb177c0f754e3a6e22262a70c721243d537e07c80d7226d22264818888924f269449354dd8f9220e2a6dc329064e2d920eec64f0cbe08dc302867a83a707742db81d2a87b2044a1e93eaa8b31634a2c54d98b0e17a40c487b30c8e167aa1ac58d2869535e06b853102814f4e2c693d2a9ab1bd42f9808308de14dc251497d92fe25f2a69c7e90df22042a68c1af28995316378880a8b4f195ca62445d88ba169aa67c6630fce214a9d1c58d0ca61f549d14e818f5a1f243e38e4b1d0206049fb54598f8e5162a66c8df129951e62f594788b57163432985aaa99706ec3328233045207d40f8810f29954d0e93782c12685532e0c79492a9930fd471654c7934a23ec4c588930862202c15f81daa69715749a554c5a82651d2a61c8232983104c99cc65b2671529e2fb94a6a97f075432480d726b3225c9ac8210a97b525440354bb8f5a20e2a5cc17903a952de0cd8193005152d606b8210a9671eb441b54b189ae18eaa57c0cd027d52b63df86a8a7c717bc99387b327c552ae0ca8028a953229c4d182170c3e2112a53c1d7272a201aa52c6470306528e0d593f6a943519c4015339a672085aa4fc7f328fd52760df949b8bfe07c2a3fc66328fd4f7e10b93df08615266050935ea92f197ca385495a6b62632a49c095011600a2477c9a111dd52462c3844b0b35237e4d288dea91f50344c5548d88de24ee4d2893b0b89522e3f687f10d51504ea098430a913187ca0254878cbe15cc3008676a90b0d7c8ea490192062402a41c9ab125b25fc49654818ae21422a3fc82b10a551f604081daa8f71f549de54798306075aa3bc0d722354cc63f083b1266151d62f786430cd951ce32b87e110461044422940f0cd951c62bc867c8b5706642d5546f8be651b6377880a86e30dc40ea46698bda152c33440bd817a00a2a35c82d107151a62b28524a8cf16fc25154658fd62052a31c64d0ada)) (q (ReplayFast.packedGroup 6 0x1bd4a505699a83e19aab4bc09f03d95a5641596938fce2142b48c09f03e95a3e445800aad1b1c34354568b8c1607cab44c6c708d55a1e2f081f4ad0b24b44a95683837607d2b40c5c10a2d59fe296952aacfb103c1039598acf71f941a656798ea6146c28c85c12cef187410a567588921672b39c4010e922162b38c0d708962452b37c065059d59b622487ad286159ae4508210ac0f0204b035669835e0ef4a3c5667883a08aab32c6351079598e49689ab10914ff6225864527fa1672b30c10712d1597ea5e859eacbb1d24421565b88265582b2cc7ad0b3d595e28a9483108559560d5810703aa594ea24960caca31784115564f88de041cb27960cab5756ac2cf564f922e128ab26c9170939592e25284a30b325182431c8f510c558262fa87ad0b5e11242529609093959262e081daac8f18d428556458fe6107442c55c7840e571ab1ac7dd2c6926960d581071349590e054964180320672b1fc85310a210043a4821b0a3258f649688acac77556c31d54e78f5a539ab1cc59f03aa1eb42e088130dca128ab1bc3c903ae170c40356358ea6210ab19c0ff027d58c6022803f0a0d58be2fb81af077a57f49fb88950f5a4d6c41a859d0c6a58b62248502ac5718d42848503009611a2b14d3f503a5589ea6c87b32979589626c8502ac471fbc1a387aaac431454b0fc61b1085587630f8844ac372eb4a069489a9124c9299dc5f926755866354961789ba1d6428f56158fba210ab09d5fd272a549ab08c01f0339583e25289339266166aae8c1c32ba14dee062937aac1b22ac49589a4ac1757f49ca932aac13170440081daac0f17c437784a5094617042df81d50b32200ab02c8232c071f7442256018892141aaaec7ad2ab9549e1de9526abff11e429055fd835e0ef40ed496788de145a49fc93f12cd57ee37794a0abf31dec251533783924cdaafbc6030ced57d60d581fb042957ce9ae859aabe3190c33681fb2bdf25345d68214abdb08449ecd3d9042957aea07866cabd34d6c4a7866cabcf112c2ce84ef2bcb249449b55e38c7e1eccae155e185060b42aefc59d26b657764a7866a92ab191422589550b39576e0e08028abb317c41a155d78c0e1c5ca9084c2abab103c10b55d38dca205aae8c34502ed573e3618466ab9b033407f815cab9752542cd55c989ae147aae3c823081e4ce2ae2c61d0a2d570e335935d0b3d57060e08176ab7f1b7414b55bd8b5e4e2c1c443e787ce23e2addc82b10a956e6324818328f2112ca3455b790ce2502adac345005156ce3fe85c4ab631fcc42955af8d7e119aad6c7730a29542ea2489230bee542ca3c55aba7ea0752ad4c14d012e26429c6c28b27195686ad08802ab4f144447c559f8dde1292ac0c9232b02567c22487ad0b5d5676ace81daab4b01443638280ab3b5124ace55a3a7c20d0aad0c5bf0935567e377880cab3b25441a15583975a25341a15581922e248c377849b0b7e202aab9c75f2a5b20ac428552b89961452a92c6432b2d54862ee8816a9b750c4a1b819b08cd51d60278466a8e7135c2905469a7ea1672a2ec7530a29516e35f8462a89b136c014417d8fd6205a016c02d02fa021ca22c85d10e9510e1dc9580a7f7010402285a8a78707249bac0670bc54d5e22f9430a677192c33b5337838600a27eec6f928b9269632c9582934317fcab9499f8c161ef24ced5212a59266e32b944c9333195ca22486d8bea21b24c8c665266d24d62c38934931f195c9ab4989840e54aa4bfc5e72a4925e631f93fa92db17bca39496988264cea4b1c55d2885258618d94da92bb1984a34495b8cae516a01ec6bb0079255e32b94749297094c9e14903879a3f72338c2ad26e9086632e8218850b094c14243438cae19c21a0c25706810cfe12b833e867b095c1a142dd84ae0cf2144c25305110a1e129828684ab095416e42db84aa0b6a22ac43d08a9115e21e845684cb094413245178cb2145a2cfc5870b3d166e2c3859a8cdf195c33748458cb6211210ec65d0439085632e82148437197410d48478cb6211a421c65b1085212e32d884a8a3b196428e451b8cb2146a28ac6590a29146632c851884d30944134426384a2098a462c903118924f64ab893c911b255c4464477931211da42fc98910bd21de4c4887691d72624475493f933624fa42ec99b10b9241e4cd890691e3266c47848b5933622d24a4c99b12d924964bf8924910f25fc443491193222442491c991131d24764d0891c90d32684434491f9342248a47cc9a5123d05ae4d2816a911723e4445494791f225a2487c8f9121d21e64a58878905325e441449439332250a42dc99910b520a64cf8828928b2674414468b92c21a2a4a1c95b0d1525064b1868a927f257434546219292188249ec9470c41247e4a18620923b251431045c592821712488c93d0b89223649f85c489ab247426a488b923e135223bc91108ed05ae445816a90d322340b5400b90d2002a431c8630015217e42f800aab371f74a60c823040e5302334c6570cd156660da82178cba085aacbc5f10cd7195c3355595803e0d42a1ac5fb0ca250d2424c65b10914cae3f0932aa6531974994445d8ca611729f6c66327d9514e32f9452aa63182ca98542d84be50b29f2c66327c903f612d80fca72f096c9cb53cf84ba4f3a5d4c6c517514e0e12f9382a6ff0dec9bf55938dba) (q (ReplayFast.packedGroup 6 0x210c06b80cf0ea61d3c3a5847709a907f630f81fd03fe1d3c42140078062191c2c389b7010e2d7443a82011046522443d821111f2001c27280e087ab191c0c19327129e4d6c2cf859d0d6e254c4be89512892245c49188a116d2398c2a896070402084406980d708aa24344b98907026e07540d481ad07a9241e3c693bb0f15218e993894f26b653644a894491142253432b81831336074ca8585c3035206b403a80310dca1bbc3738449087a503432383d510c6080441194890422210c4db8a5d01ae1d4c2608a630aa6299a431cb5d14b607fc10883fb0e1b033c43141ff8c3e07fc421886712810f5621e8b6914e2398c100821101ae033c22a890f001501ee64b818317ee191c993894f26b6167421e859f1c661c3452a958f144a08e47468b6700f60f541b68e4887ab29bc3238183264e253c9ad859f0b3a1adc4a894491142253432b838b06aa3984100821101a6035c1ea81d50b8606a40d6948887ab01fc04083d508aa241c474407b84722d9cac78e8d14de4c9c4a89449129e22844a686570306266c0e985c3035206b403d96751cc1289664b8a550e1a2fdc1248e3d0252060c719958f0c8e161c32b9327129a253c4a888a126b651242cf859d0d6e2fcca6c87af2e321ff41e89747035206b40d58a251ab6352ca44c43d281a191c2c382011046084447c8843006e02dc2729488ae8f195c719958f03aa24ec018848d00b2021c43a88f1120e115432b97492e96352c10088232e8d5d2e4c483faae93195c6ad8e6303f653bc1f097478422139447c5719889210f499389512892253449381290306266c0e9950b0b8206a40d681ab00ea00c437286ef0de21b9c5128d5b1a9a021c26088730a52157c2b5885b128635446a784cf0e9614525f9cd591d1a50647304a558e1a2fdc64b8bf314aa2fbab47c0c500514ede049802894ab38cc71e8a551c5e0ef47204a5584724c9c4a89449276e060cb8d97450c8e253c9ad859d087a22844a6865703ae074c2e181af035206b403d8a551c9a59d6a0686470b0e0804411821111f2210c06b80cf29131d4c3a5968ea76f2d6cb348b6697f32d6c1de8b6697e709245f98bf91aaa3954742966911262eb4b3a4bf3a64e25345d693b7179e5c645f953b7a64e2544a24894d175a04a471981831cfe266c9db94892e763522a44c3bd2cfa35629dbce612cd2393243bd32712a251240c181d5129e4d6c323859d0062266c4a68bad0cae161ca448e591a9253641e887fd03f6085449d8055091a021c43b9419276d5226a068bad077a52246ac57459d1a59a472d571d9c960ebc72d470d9c66325c5fb870d2e3a5d0e20b8434ae3b38cc386971d106e5d063e48e4707e23972b8ece332b1e191c993894f26b652cc2cf8183179e2ff4a0c8bf48e1b191c386974117f239540c181af106e1eb43e4971d27ed5d06b9f8647264e25344a7940d26b652cc2cf818317e62ff4a9a8bf4ae7f106ca67470d8c8e09243868bf91aaa39540c1967511525c4e9ad9659106d59d6b3e8e5c8e1b04a43239327129e25449ad94492e262f3c5138a291a92060c73f94d10b3e266c0ea8dd50f5a59d44098d4d0e1a1c04b52955b2e7b4ea46a75713a64e2534b9d940d175a2fcca4497130fce2ff2b9dd72929dd25063a58940ae7358f428d573787924f8ab9ad427106d5cceac78e42ac73253c4a8935b122e5124b1c5731830a5cbe1d781d6ae5b586c4a6572b888e18eab8ad7150cd95ca62008434ae4f18fc33557258ebe147ab91d41f264d5c860fb8848ae3f20ac41d571d875e391ab8dc41b08695c66b3e8bf4ae2f1b44a1f56078aa2581ab09c0810dde584aaead40d175a522473182072ba95c562078207129a2eb4acc5713a9122ff4a3f84012b32081c5fa5705ae0a1152b88c8e511c622bcb87c9a929115066103841310465062b86c04905015c2e3ee8806ae131c0c38786a899474cac6515707acb63932b82d38509a95c0e4a0890d08a95c061e886f1101959de08396770a315bfe38b8818adfb084c12456fb820e04fab7cc1071cf95bde0838214aceb01d40e896752bad0e564a89449129a237c0d781d703b605e403a838505aa0ce41418394acb7081cb2d56f585624aa273fc1af03562d6c11c8d4897ef5bd45fb85f11cfd5bd62f585e517f15bce03f9442ade31d8c3b086a8addf082c08c8228addb1bbc2f987dd0cb6132c23787530a2a24ac49696cf1356185c421532583f64c92b75c1fb042d5ba624285e2abdb041caf655c7836a571a4b3c10712cd579632293532bca166ab73c59b2dcb5254401492191f22482b71c92b13525882b67c9171222128c0d396ceadc322344ca56df8fc624444d45681ad020852a6bd4d70eee13d2b6ec59909495b6e3618462adb322c44cb5355a6aa19b2b6bc9952dab50bc33656d3817603d2b68c3b1100d5b3e03a81f4ad9b06fc0fa56cb88f2147ab64d41513415b1eaad8834ad8b186c27a56c39246245cad056c1a85e19bab5fc08f037a5a2ab5ec4cb11f15aee2e685e103dd5ae62b8879aad6f012c23256b58bc207c2b59c6370a1154be389952ead63012cb57c6c308d15ab60838218ad5711bca9556a98c165a9e3898818ad4b18fc2f2853f0896577ab51c11500515a863898812abd357a42cf569f90024812b4ec6f52a515a6eb23883ca68b155c9a254a18106) (ReplayFast.packedGroup 6 0x1d3c3d689b709aa4f2472d49b7a7923a32067c64f047a180c4db80cf0e9e1eb4a69881329ea1c145398a752d8d25ce2f581830c06218c3f594630f5a504440c86e50e2637544b98b391a9e353403f854327f925ce2f581830c8e06ac3a7954d2b5501ee2f58183047a09143238b651aae07ec0d58e5f00f6596c45488ab1142512410881d501ae020473993471cd501ee745958f00f51c363868bee92c71faca0849419346253243bd35d29b11c365fb8c971c66258c4b988772e861c344a08e850fba35540fd81ab298639724a0c18317ee191c3f594111cd25d045358a6d10261b9438986f90e0a3754aad8085275239c4225859d126e24e49b8887128c21282386cbf70e19243e32a8502834b060c8e141a1834a00440d0470dae861c340c18647086a20dc20087ad0b3e11dc4988d591a965034b02470d921e06acba187eb2822060c6a689410f921c324a0ca29144e204c37287130df21c146ea955b010a4ea452d8d4e921f5d0c3f594110306191c12488370f5a167c23b95ab26b635344a780850cd6375429f87132d72353a43bc1830c8e21dc72a81af121e2954742490f835e243c1d783b91c8e54bc6ea490f94d629b40c1864727ee1eb440987110df21c14734955b2b724ea473848779c66250443b8239121e06bc52e490f8306191c52b8a2514ba0ef441b87ad0b3e56ac49c935b114a253c730890f0cd5297672c87dd264e2534a068435080221144118e4c94b3151c06b898e94af2fe44cd48779c66250412481291cfe289443b84771ab20ef46a44a258306266a4a0c1830c8e289411c8a5f035e39fc52b8a591282297472787ad0f8a50442cf87e926b6556c4a7866b0a8e50247284a5f8306191c5ac894114ba1eb42cf95ab26b601fc4a78dd50cd61c4c294879a94bb204c38987110df21c146ea8e4f14c2297caad807f2752510c2a38e64944b060c3238249025239fc51287ad0f9211dc9fb8d49075e351a512c18310261b9438987110df21c146ea8a250772295c52c8e4f2ab602149d48e5114b714fc9fe4a258306191ca3c8893112a4d6c2ce8a2514ae2964727955b08964ea47284a25975a4c946a24973800638fa4b1cc9717ee000c7198973144a258cac797431d0e5cec6ad49638306191c4b18e551d0a06bc52ac3bd29664fda4b1c963086a106cba2944912a24c9a4b1c1830c8e09240948e7f2e76356c6ac8d490cc620ac1de966927ee2254a2487ad26b625449d4859d0cd6353c225852d107235346a8862712c528967198c9700062fdc4b981830c8e296c52a958f0fd65044737894116d208e45124a5b94da29acb9a8e8694ab38cc64b800317ee25cc0c1864714aa08e4b9f8b691cb625040d78e6f0e22204c3e4971d1d0129567198c9717ee000c4b98a25ae7626de6ad8a2714525cd24b9c1830c8e3a0c745958f1056395c0d789731d120ef4b3493f7112a51243d688a126b625442ce866b10721954739854709ce2d94108823903f6355a4b9d73f106e355c3d68476928302044ad854d2c71243e09c82010421241e3038711097921d636b829688ef07ec0c186470b3e24c45d681ffab0e10d2001ce3b1c66000c64b8bef10ea091411e847703fe35143ee81fb0356530c71841ff83fe2fec301953917e20fc45fa41ff83fe356430195390e1b351c1f88d4a83ff17ac0c1864f0c8e06ac5ac874f0f5a218c73081ff2cb639b438688aa90eb11dcac7823d048a2ff45b48d5b29661d3a431c60328c91d3e0d581fb0bd6060c32395ab0b3e24c449c8bad114a502c10a470da892517a343c5e72bcd11de23b8bee89ab06ac0c18647077a59a49fb88930f5a2eb4b3e93c91cc50f560c1864717f22da41ea93f688ef08f4122807b00b235242f581830c8e352ca9a9713134d01662f581830c9e191c0fd81ab08ee135402c8e4f01020754a2488ab2e0d13560d581fb0bd6060c32387e3264a1054454933926b62074a5d859e88ef2d6c3f194c316b901ee11e807b1ab607f6327971e80f7060c3278647048a06ac03d87f908ee07f44158e5b2e8a575444941fd835617ac0c1864f0c8e135402c8e4f010252ecad54059835607ec300867700b2156c10881fd1ca513562f581830c8e0ef43f094bb2cbd11de3fc85eb16b62fe45b487e12cbe0f5641594ba80f706ac2f581830c9e191c067807b1cb207fc736808103aa224c5d6967d1cc107fe0fd8601268e19dc73a855b01ae57b473d41fd820e4f6203dc1ab03f617ac0c1864f0c8e091430195f703fa01eca758e77042224d4225889f1cde2eb42ad96f9042907f6a67883708021eb40d4c21727e2167a067c64f048a5c7c5b44059a9d219349a386771c9e14a42aa808100b2394a03dc64d268e19dc73785290aaa020473e805988de5952001c0031c7500260c083c91335001e0c083af1335000e5f78e3d1c66325c5fb8a552b1e289411c807b0c8e060c993894f26b6167c2ce86b70f5e218c40083d10ffa536421e895911122544a248917124622844a6940d0cae071c71984170b0e0f5400381a9035a073c02c82011046522410888f91086000c0048687136e035c3a996072e0901665ae8a5b0aa2016410883fb01a61c3202cc1f903fa08c40699632800f191c0c19327129e4d6c2ce843d12a25124450894d281a195c2c381d51276123402c80071c620804411821111f2)))) (q (q (ReplayFast.packedGroup 6 0xfc0a3971886b30d648db836f249d0d661ac835b23295dee8c591db06de482abbcc5fd0ca61f1ca1857778eba11fc28f40cb8232032ab1dc6552c755dd625a86bf008a11a2bb4c60b033250e4bb485acadf714c4b7d57738bda14cc33557718bda0d0a4b5c6ab12d55dbe2d985c10cd6507c10b576d8a721d4cbb688430b6a16fc33596850a295db64d589ad125a50bc28a85b30cd5598e3a992d90fc6598abb5c5ff012a065c0f753d9a7b20b82bb4c7eb037e205c0f99221808a1afc25a8466a3eb48848fa878124355d9e50d86ef141d4316bb3925924620aa48625767aece0a7415a90ccaecf437414f9276abb725f44a952518ca619542355123890e1c62864c6c3106d430e29f95daa183430c15982a7057e4302861d0c305720a848644307a2460c1a861d25121850c1e9258307226d448e17e9122aecb1d7c2be879aaec7003c00f819eaec3003400c819eaebf17bc2a28b6696170884061811c95972c4c57c853516152b065608acb2cfa28e2ae1c5e52b855d764448958aeb708d4115575981ae0512babc3bb247d5d562aa8676aea7090ca9f57518d8a09eaba7cbfd0e355d360248278ae97103c6ae5267ab1e3a3a891d123060a499a5b2cb6510154a7639a82e0a517023c0145251855a48aa91fc5ef0de254f43365237a46e48fc94e82eb24a148fe17882f5247d4a0e00f81a2a46f4a2c94182ff246d5d2602381a2ae8f17bc336574590565d06329883aae7b194c3e88834ae771464b9ac60f0cd55cbe0bc9626ae5b190433557238c821514335572182360464014571d80965c6605d80f6ae2702fc07b55fd8be215340408343289657f249fc93f0ded5c1e02680510b515c1634d86a10ed15be6347876894df06d43f085ef082a29bcad1d72d0cd9557649194492ab94f4e2f7854b2b4651b2533c5fb286a4f4c3d6817914cd5b86456892d11561974083846f1222185428b5675acd622a2b38c5f703ad59562fc864b0cf5584e2fb9612aabb17dcaae932aac431d4c2379620aca3186c28a555daaba075a533c7e114cd58cea189633286d58e6a1b943102e258ce027819cac5f1054b909324838b177c0e285212c57137c01456278bf64f4aab4c047009616a2a74d4e92ad1581eaad883aaad355a4263d4e9045e08b40e284c6abdb522c42b55e9812e023401455e781760482af0c5f10cd9577629c8bf8abb7112c31f9353123e57728f4c82317f147968f483e323c9575631a8502ab83173c2ef84c2ab5b5c8cacc5587a6564f84a2b557d89020454290554d8dca5782a87c69f0fad297ea9a88e714bd53aea9a8dc6a9d308240e0822aa9a718fcaf454c392a219b2a5ec2092b81529e20781b51cc2081c47288af0439528e2f2864311522eb4450935b129a08442ce84e70cd5523e2f286470a8e52363359713129d5226104863aa8c306bc4cd545d807e03daa27c4cb0a31502e18893d9863202fc17353bb8f5a529a9aec5e92c4d39967308e652cf94cc60e295daa5b31504265846f28b949a62a084cb2b5a579a737c64d1cdd447e1f88d9c8163060c2f581fb016144762b1867ca1ef06d4a464c4d8bd217cc6264e8d835e06ac6364e8b8fc21f7466f4e859d0a19ec2e685cf28813a26b70880a9d0f18042ba84c49d0b18ac314841b2ca23a0e20d88529d031d244284e7f8bee5124afe4e7d8b9a214a73dc6592919298e3268a629cef18042ba867e9ceb1bbc90f4e738c8e06bca874e7183f65582737c56f0cf939b622592109cd752f42cd4e61836a3982732c8af11c9398eb9c821c9cc3103c99840b1836a02c4acc4e4f88de393a72fce5f05fa0bcc183912a9cbf397c88f82f72469397e17683012239397634c87d69cb7013472cc6c50501395e72b8d5f08263a9272bc411082a358272aceb31d8a103c6b84e538c7e528a724c5ef1c9139460d580b12ac1393e04096549c9b18443364e498bd217dc62c4d558daa1b4c2f14d518c7e167a6a7c54127f9353662d85f11fd5352e36287d697fb1af441b4a6b94d60d8ca274a6b94d649a25fcc9410cd52fde08b822897eb06bc9984bf3835e075a5f8c7b30c8a597a5b4c44b0b392d9e4038b65a7c219aa5aec7dd0fc23db25adc5f71246512440585c303ad2ce600782e294e7158433e4a6f8c26184499c4a6b86be4b62473c8e7135d299e0d794a694c715b433e4a5f88224cc252ec6010cf5296e9958a57a91e54d252ac4972421236e46d88d0944f1f84abe9534944b43dc84d813722a526de2f7898e92e7190c0fd8301042120fe0df935e8007000c71d470d8b9619da26ac181133511de42988550fda50941eac7d3106d01ee0c0972e8007000c5f74059aa8e193c2b6962b2811000e719870d047a091464b86470006060c2f5807b0c9e551c02c958f12e60f546ad8d591672289c5148d4d0fba0204a59859f126224e4a06887103a60f241e88d471baa20fc21a883b2ab6100440e86fd10961d243c943d58bd652cc23b40cf8fba06ac0fd94c280b3551c32785eb030608f41228647019e0f5402c8d491ab22ce46a681af077a0204adc8d4f0ada58ba1ead5470c9e17ac11e82450c8e180cafb94630a5215841ea8b391a9a353c6a880812ce10f56067824500b1033eaa3864f0bd6060c11e82450c8e033c1ea8d5b1a9235646a6882b035e0ef49fb95b90f5a5cf21eac1ab07aa) (ReplayFast.packedGroup 6 0xba41aa83ff1c2218bc311901d005e083c80a4bed8cc219940948ddf17d9384601780cd0631383e0178e0d819a37d613583189a6705643cc4b4f8fc6571a2bdc4870af5232669d88c907cf41ac216842b209d0f961f283e6919300bc5a790351a6604a417483551191364e2f68f9c9193417482088c920c534d63328d35081a102c2038d869a6b198c3328d7308123ad2699c65f0cca09325a9c293003a1aa25a7c26b169e37c432f8e030cc6381c3328d352a6632225a7c26b0bb2176c332902f169e34ec1f78c6716a60de41d14b538cbe198c2e48c91192a5064320863f191a323c3ea9438969f40bc13583ef0cc619946338c9523fe321243cc4150822364a35cceb71ac6104c76b46af884a0e8a1efc05716a10cce2078f7e81731a3c17340538dba0a4a01cc0b904a900be174905d00a600e41aa8b4f005e098c45a88d107be0cccbbe908887bf1984332812902622fb2044c129024500e6029905d169e0f7c1748355063200e445a88d105d2022409483332efa3ff40a9902c81130ba4330865f01120cc43b8977d1ffa42143c08783210241e425d8582811310b433284290cc610bc212905e80a70ba45a7905d200e0d5435c8e0d00a62d4c04488788073094401e826304ca4eb401c86af1a650226094815501120cca43cc2e920ba0d545a790070d723834029887916a73fec3bb8331085e3fda43cc2e9169e41741aa86b916a621e41984b538cc2197c3b887770ef602242c184bb20fd21e682e865f0cca10a4217824d2041014e1aa86b905d21984332805301120ccc0948131027a2d4a044c77d0eee41d2029c35505d200bc13188bb12ea22e443c890d017e1ae46fa848700a60224094814b0666021c3bb8055201d0226330865f0b021dc419981310cc219945f64053805e0ba4330866509c603c427f80890666021c3bb805300aa3842044c02f0cc2197c33281311c1e09341248429039a0cc4044877700a6384608f900e9c1f40ac81186b508a937d617486610cbe19946fa84e301e2160c3b88331085209348158727275537d6330865f0afa37d42bd4e0d87be0c426fac77102520cca6f9c12901ed1ae612882e911a622dc01e826304ca00bc01c86af0d7234ce35a8d3320fd37be02d8b509a77198c33284249a73376c6f284131a5934ce7fd9013210e41c42d2977497db048c8084b5790c20a225a8c6cf05112d3e1ef904096931b443b74b37818a1db21efc3df061a401a46dc1fb0c8608421efc3df200d18b60f9824a87bf09ac32f904b07be18b446d904d07c637da316c3df2096405c135862d11b6198482683e31a6637d45a5815701e241542968df291b718bc311837b107918b61ef90170cc2199480581490245175e4a6904687bf405c135866111b60f7c3168b371692175c3ee89691696055c07881491be640342968df48baf09ac5a48b3716a2175c0788b250c862d5a2ebc5d7169e19045abd41916952d4e091900c96a319842ec8b511c3a055c07881491c1e403c80687830a7e2fb22ebc5d70b92054c0ab8149201e40343c185330a5a382470a8e130e2213125a4c6610cc6387c5ab815701e205245a48e16966f19843328d3b166e055c07881491a722d26296900c8c5b0f7c46d901704d619842eb86630cbe17247148e1916a6054c0ab80f102923844806852b0a5e383471284c50e22389c3ee86650cbe34fc3318e2912d237da1efc8db209609ac12c86610c5e18b432f8b49205e081c1ef84131046086445889af1bde293470c89690fba389c42387490ea61cec71285d90b92382e40c88150df250a26f7c207082608645d6894d0cc217644b485b50fba3fe470e83430aa215345f6ce1b2822382a1efc2070cc2198c32f8e291c3e14ec9a88def17da25345d683df04312fb6331865f1c52411c71183430bde17c47158bed0f9e5da29a8c6630cbe38a43308e1f0a76081c2ed85c9081e59f44568bad110e253409f8075208e388cb9385f126a22fb2b93c6630cbe38a433091bd1c3d411e2f29726a05f09ac6ed4ff98b6a14ec1a14941928219ba5a4c66504d634b246dd01704d6236c0a98b491bbf19843328d2d020e377a699c6610cca34cc0838df491b7412c05c901705d21984331902f08523fe409488db065e1c94342872b0e5e234c84288611faa411c36e876e9ff3405c825902f085202e4135827705d20d5432f8665169204c47fb8ffb0e56095446588c711d6233c19887710eee1e047fe8ff90da2092438d81cd0ff20f6a817c65f0cca092c31785db0c4617240f9901d86fe20f246dc8db065d405e13582e9200a0c3480b902b20364084217901d205a406c810842f2efd407639587770662233c46888c712920b6c1f1901d06f640bc358873eaeff1cac17486630cbe1994bbe8331119e231c16d8de51a5a378ca998c80aefb198433197198ee21daaac1c6dd272d418e01a826287230e44831904f056640ea82bc6050cf540f6305881887230e4482b82b720710e4615782bd20790e3e1c885c3071d4e1e1c185a50701037e01b8455270e037a9c7c4b32715236e46d8254a59b016c3668333271e0a228dad2cd236a0dcc92652cd86c20d7c8c9524f8c0a0904a2951bd820e14ecac18218a36f11bc299851696032c0c5808028a32b178442888530dba0e7c14b43658f4a0d3a1acc359237a495c1b292cc86b7)) (q (ReplayFast.packedGroup 6 0x23ec30f89a2a76f18042ad8479097a131402293b6af6b1034bd9d6030c3e5582bd8c40727ba5e12bd7c5f7079e202a735ce6b2f5e0ec43778f5eaf5f17cc322844b0f665b9abd6c4cb08de5e4a179d24905e64a1abd5c7e10fba3d8abd4c26b05995e9e222858f0bc50b4e34a869d0e320b4abd2c6410cd15e8e07380ed005156362ff81912b19572e2f495caaf431a3c34b871e82ef06e40bb56b58b9a5ad2bcfc1bd00e55e76536827aaf37441484682a5220d5e6612f825b07495e5e2e9859106a20e92a72c5cb29c94a4623e8072942f131425f8a158d7e11aa503d29107c64b42502c5870c8a2472499ca15142e00a2432ca07140a00a239ec93309351a2e3d887af067a2194345444d8a821cf422684ee900b20142da880ca89f1d4c4249483289d572eae5880cad2306fcb48579584d628c61c483810f4a0d4a517ca2f146200a2735c5f30c8a112c3d98e6aabff157caff57938fba208c3a99656af23196ca06893b0c2e580abc7c5630cf2172c2e785212f1b18dc114578b8c8a2da25a9c25b16a54b3615392ccaeaf190cad157018fc25d5a03dc1af00f5353e2f38d4eac1717dcb0555e38bee5c02a36c5ed28d9570e2f795e2a7fb179c9fe49558bce2552404c5f71011549e31f95c29a9b39246a6488b8bee549a434c58b10d105ae2c5816a8883110444557698cc65da2805c6c320155d563269754aeb706ecbad519580de4652065c4df019531362fb8c4caccf180ca7a4251838e599a01ec25100795e260c285f10c7e167c4988bad2ac1577e2f2863f2bbd406e2fc901aaea71814ba94e85847a3a1272dc37f1cb55e1e32795f688bb17ec22e57859046101cb0157838ea65944423562b8a4a148c240962a90ab19a42a5895312fa1e323f8c7f10fda50fca128854a6cb16349b257818a6611bc28a577f80ce12a424248098fc20ef4404505f8a8e13dc82f9046aefb08cc0dd81f5282a524abb6c4cb236d5da62c784450c161f9c2f1575f90465db28f6d1ed085610b48f55737881e29eab93c29307495c9604f871cad5b15c4282568d85ce0c52ab1c443088e558aae3c401086551562fc864b28614cb622386a1088a1a6c2b1932ca83f110c222869b0d2618042ba84bd097e028c38d53ad8c06193433d53ab8fce40f2984c56b20b94c1e98392b50eee4c229a8c7dd23d14cb63b3851ea4f71d9c293526981fe01d40ad52618c7220ea4f5c9eb0dde27828ffc7531545439e320975ea18b15dc82e50c1a1824312861c443088a1824261508988262114843c5c3042d421638982d4a10701fc98f5081802a008c07a80fb20ff15c44875071a0d64a3417f9284a0d70bac17a92a4a0d3182422184450e2a4cb20d4c6470351419e331858f088a41163f99044a0c7104cb564aff8aae243a57ac529120e243c57f852d0a7e2bd257fcaff0a662bca487c443088e243a82fc92512a5417622184450142182425f50598aca413a828c443088e1954285504f888e1114b92490788861114483504d8c1654e2825c5fd0b514126305858f088a1fac822c1bf0bc5410e0c28181142d06a60c481fb035141060e383a6a07f09ac16b503b8f9240e630594f4a06f2b542258adea06b0f3cb38502f84d60e0a816c7dd2e6d40ae08884df0a41408e957927b054a0a6c8738ff924c1407623786490bea112c0c1859d12aa24c44939268a037192c2d4500b8b4a11a27fbc7012d1939e636887310d5139a630293e494af295c71c4e67881e53ba5b1d45716c3503ca9a4b5f8cc2197c5af8b611cf214dc7344b618a7615347334b5f8cc2197c5b18b610a662d7a69dc66f283e086252bc10716b121e6308861f28a918b62fb8a572a4d0f9e01783e71c6618b443c90390612416243cc02f07ce38cc3168879060640fa43cc02f07ce0bf4719462da03a34ec43c8ff70c5921e61bc88789a7700bc1f38e3320360c0c8154879805e0f9c7198d3b0bb2176c1d188792016414280ec02f07ce38cc80e827d00920134021862d20360c04802501d8c5e188c536c6c5107127564fc89d5145253bc536467184a619c280bcdd5202b417417e9040a027097417186a1005140463209418a01f1b1413e500b860641a2804c0bf05bd401e3609001809209f2397c15304990b6e39782da87cf0f9c2148d3a9ffb081cab04ff78cbe19947fb824c9ff717cc8614ff98d823fe2316c65f0bb619942e4862c9ff30b2c021827c9ddb0b247764ff7813e092a7fac0eb00513fce1dc80b09f3b1b5c14a4d35820e402243cc6630cca34d47ce88790666369a7cecd350cc619946c48f6308263d32708ce11209e40e414e90429c23384481b82af20893bb636b897580ca0a52464c9172a0500be464802e917722ec4ba873e9c57063cae84e298ea632c2711c0c5061d387e035828e96ef19843328b771c3b35bc0838eec9c37358c766810716e1386620a8ea69c2f104c6344e1598d232eca0c8ca89c230a6c82043918722385c70a904f053a0ad47084e1787220a6481c903b05460aec81b8bed1fe5385614c829b055e0ac48228bed1fed384614c839120862fb47fa4e0f80ca0a4a6efc065051d2326464904920ba419c14c82bb057a400403282930dae420a5f6c06511ab1b5c14948c9a0ba0a8c833432f8c5e188c41d402f9192383c5f6842905d200bc47a88d5065e4172017c8c90852) (q (ReplayFast.packedGroup 6 0x379cb4e8f0883b30764a71d4e32a05631e023819eb18b24bc4588214889f113cadb58c389ba147ac60c4db09ae049aa39c55928e562fe3fc8721243e62f637786f51c0930b66f88897185962b64d489231005615604f8164aedb05940ad856501fe5db47d957e7878e62b29e5c1bf03da5ad4bf3534183564d0410a406d80da4f2aae5c8971bb92da62a098548d1719142f48587036a1f8432e86f52b965a74c0d8e891316263423888df281a4d6c1c9960316d2208434558bb80c200a2b4ec5f32d3962e62b88164a7271bbc5de4b51a7262d42c5bc0d7089624d2726ce4d2c0562d604c9893832a07b24c1c409036a4f7a3dbc7b713061bda7e6cfcd043123662b88506867b0cf446c8288a7a3224c9e857b789ae15642844b5582f22d6a4b0c60531250c864b083212f6e2d529c3c25f270d62ce1039062b053112cc1496aab16355a407b486f90de1d7c2b086270c52147c2ee8850ad5714acb5558af929a628c99c58ad8dea2012709c7512b6d38267048fd10dea384a704c6f10dde3822c55c3cf17fd62a63028678ac9b59344a858a58fc206d41c988e5285e22bcc5258a7b08a262c4ca8bad285e629699498a38c2619b25b3c5ef16cd62861e794ecb13f041c75e589d87ea0fac654589b8fc20edc20481b5072e202c21892cd043562662bb879ab12f47dc85f82b123b5625637785f3124620342df946eb12715e433f55a18a825682c48cca503062ffac47c3cd247d62361e683270861622e1e3985eb1135bb47d958879e5e0ec47b1583f8de21bbc6fd5829b07e60a2345c1690d1562167aa83bb1bf5620e2378e88ab43191422586ef2b4160a62f486450b3521164988937281a2494c148844b10344dc86c812b22d556163fa9584b0ff0c9c6f1587da7f607ca453c3290de20f3445355a18be65682c3dc82b083e214ac3cc4a130ef01d40f65875837e61ce0529360b0e31f4c3e086a89813041c604586f8ac24ceac36d3ed0e315b9e2f496e6b0d71f7420988233036580c4d4892306da200ac34c6e50f5a200ac33c54129e56196c2d8c44b0c705e41c458618c02156c33b55a18b3624dc9ad9371131a5682c2fc6f1100961762989352b0b7112c53949678a86132c4b358598dde222a9e0c5f927814ece22293b2b0af220c0a158558c8a1bbc5b4895526b616fc4c6946eacdb17e4ab49802901b248c48b880d2cda126ac29c8fd086158761e785f70fba1034b0e545b881a3b1a7e6cfcd028129ce906945b242521be3af856114e621bc33b57b98cba5ee22dcc5b912396146a128850b09f1fcc42857b98996041c29897b9042a16e4c26c91d1151612e56f8add1c023d6cbff8028a72b17dc04086ef03b64e5440258499e26566c7975847851a0e92c22c7e1076e201abffc26b2ffd40d62658a04917f23f4338c3cf12465124471888b265640d49e88393072e1e7c0b4833d11b219c2286c8bf0a1a0cf2bd9cbad281a5eca1b3c7e10bee23ec47e88df124651241c9932b06ce075a240c48100e5610e16c830eb083566c7e3583f925a24dac1ed83d1ef610347c9583d880a104c7e3583b9da260e62028ec0b06f02140ed583580925f7ac19c6f5240549761b9925cb06318c429357cf84b25f3ac17c6dd05a960b6349869b0e351fde34d86a50fee5e9ac15c6930d361c6207ec2cd01fa0b5a93dc69b088a1a84223927aacbf17a4b2f58298c3613c2c13c06102394e1e12c9386b04b5034424568980a25a22c11c46508c64e2c02286bf05ad60862258c34b03f020485f581da192118ac0dc7dd1046104caa05819a7da5d3ac0bc68f0d2e1c6ac0ac04d04fd604eb88841507255876403898b175a5034b0e9560b02305e4bec580f81460b52c06c26b0711602e05d811cb01305c41a852cf86c64b3ac03d7d5183960163909202b00717e49e095cf203560063bb92e48193032417357ff811a0a2c16644f784b2097418744f389e6183c27b57fda6565b64b3e57fb86c24b3aadec7d52b795fe61b09296afef0b5c16686d7266956be2098ef8a5d712c4ad752e3a54a4bac3be92e2afeb5fd461083bd1e215fd61e483b1185555963ee81ab2ac95f462e785cd074a5e64be857f3820e145abf8c4192b615fbe1e8920aafdb06acb7b439d873a0e6c2f157eb8fe6215abf4c5c90c755f9ebcc9492afcb1eb4a9357e38a5a5cb2bf0d38d00515f7e362827eafbb03fc0ad57db9dfe104c760570f91565c3abecc3bd0fc2248c471932b07261eb419c8384afaf0c4441793d8afab1f7498853658cc211e49b255cb8dea191422595caafa71f74ab257d1851600a2be7c25d06215f3613a8318acdf40fc135966f01515d96bb28792af97104cb0256378bde19b44a88923289258dab68c7e12da15f262259300abe714fc22595f30cd55f1e291852708f21612aded4370bf656f2be2c6f50949543e347950eaf8709641c057c18f66167abdfc1792f153dbe7ca967d1edd5ef632095e0a3d3104c8f457bba8965782988c1ab29813a0637796ce93471f647404919881a268c2db8918914f081c20288a726210c864b083211ba95ee62658107042a58f428b57b786520c8c6ea57b583561f74bdb8bad281a5ed2988c207080a4f7a97ec7ad070d472698891c90b324bf2b62c6112d8954563229514af6f0f3c2fb898b1126201c1bb903493471f74206843127be) (ReplayFast.packedGroup 6 0x640ca2b894f26b6190c5398903189217dc0d598f5321651fc1994a73b1ea3b44c818a7328ad2b1e0c1859e94e72544a2489031892640c2fb81ab024e63d4c859909030615ac0ea807514e5240e62499030bee63d448184d51e560f240c097ee920731240d5812731ea1f54a1a9909307a0cce624990331ea53bc19998f5320631243218c2d03f606aca2b894d175a085407f8951289217dc093865d158e240c81892292416152c3fe9217127615642378df0958f48747198571121e058c0b08075011a025c07481d502f20fcc1c28ac72b693e660d58f98989363d4768990328ae253c9ad8643204a20ac2fb812718924ea4a3fc1832cb1409681298f5320613547685025a04a049a90ec0f11be940963ea85889f330f24a8b4c49b1ea3b3a620cfbb00123ca2539c1830c8e06ac0fd894d129e2eb445082152b9a08420ecc013004a0672093d8f5024e193ca4b872303b231046248c3f0a821bbc5398c4b1f32310c2b1937730c93e663ee85f30dde1504265846f0ea64b64b2b892b103a248ca5d880294e7193c3918c3f292e31244159655188a52ecad041d9b1ea3b2cc81812703b263d4a4b864f0e463e6476481ab3216643422585410dde29cc80e85631be13dde20a80b083b3640c0938f99035663d40ec8fb12b363dd20ecd47f024e640c9bb85631f3206acc7a81d91be33ee4acd8f7683b363d4a4b81ab1f326434377865d0bee4ddc294846f204a61241e4818129da076403a8df0a04b4ddc29498df0faa066ca2a844925d6126c812921d2406244c3fe893aab67381c7028dff0fba643aa3fc1270c9e1c8c934d8f51d913e662fb81ab0c9e1c8c0fd98f50cba20ac9f2947f2caa19f481885cd0802158c42895610e9222a445588ad11624d6ca24892d24d23e647d48fa70c8e060ca3c846f2b66167a934c5f71d925aac7d981832f1539f6c1192109c3363d4602499d90562672093d8f5180a63d47689903024e39f40fd81ab28ae25345d6821501fe2544a24894f114217dcc7a8e190306642a73ed8f51da206acc7a80091d2607ec0d59457129a2eb410a80ff12a251244a788a10ca617dc70c81792b79240e7e495331ef9049e2fb81ab320607ecc7a8127120639f47d58fbb0306112cbc58935126224e40668bad10e2085493481d49cfb63d42fb81fb0356515c4a68bad042a03fc4a89449129e2284c898e18920717dc0d581fb31ea240c5718ae11f564f2479583c9030253b4728889910e237c42009371132e01d473e8fc30dde1504a33946ea7931f5432993c89cfb20acb9e87f0920707ec0d59457129a2eb410a80ff12a251244a788a1001217dcc7a8e191d2653bc20089029c3306ac0ea80751c31240e3ea8653105605e473e9436824f240c09399029be319240fd8893112a2eb44508215042203fc6f844d58356002474941278bee07ecc7a821309aa5f4cc8a8fab1ef63e7c7dd8f2b0c92028c0c1983b2ac2394445483bd07e622847ae8e3304225ffc13580cd024e388c0ad5915835607eca2b894d129e2eb4450821501fe3b240518e193227060c76757d3b1ea135441586532fa63cac3ea883cafa763d426a81ab03f6515c4a6894f175a228410a8ec91d26028c07f93a32b9705e470cc8db1be303340ad49038356640cc7a89031be2121c70c86492b96380cbe98fc6ab9763d4ae55841890e62fac1ed8411ef530b661688972a66381a6f8c903320663d42fb81ab1be21354c8498492fde05e40c193a332155fbe0d581fb133660f47284903b20663d448197ef1c05240e415890329dd13560d583c909aa56c61f88f7a92071004ad8890324155c2632a856b014650d422c87bf09825894b84591192222542c87c54125b21d4c265846f1256595c30b89108b5f50dc2d785fb27151fc63f88852b21b3f24acd8f7cb2173f04acd8f78b2133e94acd8f72ac6f18fc0c287b32c6d59ce3ec9672b20f152c2a28f98b20b14cc7db5565a08e3ea270ccfb11f3237f4ab28c40866738641998f629be306ac1e88e072b3637c2481c90317d20ef46f55903b1ea32aac80d1e705f24892c7fd8f5292e33e245dd7dd0431099645d8264a66b4fb499a883496a30fbc7604473879e3002238c3ef1d8511362398471089a2d42b51d6a30a4163f6bd1815aa017013c80558fb91fe50bcbb858f999b2112c66a58f78a960d0ac7ad20b085e47da726c98b1c9a2652bddca6f176d25c672894ed0c265eea47ac8f512e163ce2d495cf286d63c61f78ddab1df11bcbb8894d124e59fac76c3ef1d8d5b56b6a88feadaf1f74aa0880b0c225b5aaa0c7dd2a815ede32a80f12f6d63ae1f78c02b0436084618412782b605942af81269c9b5034a178e4cb1d31f749f143a984be096c1d458e787de0fac65258e588123a9248cc3290de22462c71ceb907de32b2c70d5db0f15525e3279496b1bf1f549e0547fa7ca1734a3f58dd83f6060472858db854a0f7ac6cc3c30bde1024c53836331494a461459290b1af1bc4194878ab1ab2544bde549fa19211aa3a6d45b29dd162e200949e8b1320ac9d4444f8ca656f2084d6ab0a2e16242c5844d09361d443a681090216113ac69c075319163469278ed0b19f17a42c388032dce262c4ca893b285e122433558cd841e446ac3cc917124617cc40185bf30f1632e237852b093920fe050883eb19305e40f64de79e46))))) (q (q (q (ReplayFast.packedGroup 6 0x52649344109ad9a4fa404a808b031e00a426d80e90a1100ee09398f50cba388c084844d0be600ec7d58fa90c9e181473494970cf2161c7d88fad0a52158c3ee8fa708de1d4c74096e280771134084812731ea285c01d864f0c0a39a4a4b86792f5614a42b183471cd63f04c448fbc868f049c01d8605089a39a432786790a52158ca5d864903f663d450b97ab292e17cc08483470dde1a2c7e3809f15ae5bb47d98f592d2e112c0da841502f25e2c4988845175a0334bee821c95af3f047dc8aef2d2d1a2e3778aed2dda3ecc56b8f5915b61a2a576d7ab0be619747e08f631f72161c0da83bb31050d1e01d864f024e181433c856331ea285c73497ab292e11342f981090cba3ef47e48f5f15d22b947db8415036a11bc1a397912b6624c4bdf96968077285c711810931ea00ec7958cf71eba3eec1d887e117e1285e2268109024e63d450b8aed0c9e181473486792d2214a42b18f231bfa1bbcb768fb31ef75b349f4807502f2353a6fecfbd1c0a37f47db4f239f82381c7dc8dfda7d21bd4577c46f02f22552576c44d0212388cc7a803b1e563f0c7dd8a5f8f66568250bce2331ea525c768444db1ea285c3278f98817b17540de80bc8213388c09398f50ca617fc7918dfd204a04247d58f571cd2525c9bb83b11f623eb42948563082a62547d3892b135211bcbc14109a04a17cc6fe98f5024e388c79185ff1ef6285c73493772f5614a42b194bb0c9243dc14c8a5f131626344c9892311be503448f937102122bb4b768ad71eb22b6c0da83b1082a5014bc883971092186c410881f08992bb6b878f5e8213249cbd585f315de2bb47e48fb920661bbc23784cb0211297e9bb85291cd25eac2ff85ab230e297ca3796ed07623d6252fcf5f036a297c7be5187af56621ca378fc8a1ef63d424387f90e423f1c1e39832a06719747b190f71f713f1e2f9865d1bd606d4ad94f7b9c4637f4c7a81271e46525c7ae81b52e8a3f1c52f8f7a9bfb63d40938e231e4617fc3299691204a40cc7d58dfd1cd2525c9bb83c71f623eb429485630fba62547d3892b13525882819c1270bfe4094b4898f51c463c8c8199229230e4ddc29485631dae3b4cb768ecca977049cc7a98ff19fa5bb467951878be6461aa3fc47f0bc548a681981270bfe40942f9969131ea388c7919497230f380c7e383c70dea606c7bd5033824e63d47118e691da14096c7a8653142e3e663918ec89e4717fc32985ab1e563c9473494970e464ddc7978f2d1e4614a42b196ed1e4d21de43b93269eff1bd41e3880a9eb763d45394f4d9efe334273ed7e72da237aa711c667142d38266aa871a9c030ec40f6817918812fc62f4818917e1310678495c31eb530b6b4b8126942f00ecc7a8cab133b3a4c45dc3f11d6d1a2e20a834787761a2a01dd8f51da200ec50b812731ea0d1c45d809f308122eec7a8ecb0076285c1a385f3090e049c2d598f5117662fcb4b81792d4a3f04bab8c2c917731040f64347b1ea3b2c09385ab090e0d1c04a8465013e01d42f998f50a7e19043358951122e267422588ba933b17cc25298cb241a1bd42b28dfe917717cc7e087dd23d23de21a3d8f5068e3b2a447c8232a810d1e2f986410a7e19ac4a788a1129a249c09385ab31ea0d1c0f681791882236c066976c83171734b43403b9892285c2f9812731ea3d34321866d12a2248c01d969d03150d1ec6496a48317121c2d58ecf1d9637742258e7c80773d343218a170be619b44a88917024e16acc7a803b1eb63d5cb52844b0a7e05e4b4b8deb0dea61dc252403b9e9a190c50b85f30cda254448b894d175a07ec3318487024e16acc7a87f90cba06fc3f988bb00ea027c01d872103163ea47d68e09320e128c252902708da17042df85e3319e07a42cc9186831717cc29f818b0dde12942258ece831717cc7de8e0508965f1201dc5ab090e0254232809f01161fcc0df97991056198c1aa81cd133a214c4289033242210043ad843d206e085c2428293036606c42f183a523c607a41a3834504a6462c9e59425007602cc3e9885b2452223c0c548bb824e1fcc32185f30cda253c450894d175a07ec0f6817911b6033445d4c2d8c8617cc336894f1142049c0f6817911b603342d58487032a11940c798f50ff25a9406d8fbd1c661bbc7008299185a09ac711984a9c033ef424387211c02480c85e920f057613b442a48bb9056214c20088ba9e9b285c09398f51e993dfeb4e8c889e9b16ac62081ed00ea5ad4b4b85f3090e3d3467c99070dde33c4b968951122e12942258cf49e9b20ac2f9899d10a21d24679853308de3d3425186f519113d362998913122e249c4a896ab2ac931060bc8cf12d4a33d250bd8f51da263d4c818a170bde3104bab8ed6988363d4093926901421824b668ea694e717bc321866d129a2eb453997572cfa3dfa539cf632a663d3250bd90331ea49a47688a17024e02840fd85ef0c8619b44a6894f175a22847cc8c41036a5c0410a80ff14e663d46ee4c41824e028430496cd18813e66c7a8ed29c330fcc7194df18de254a2624d8f51da13106c7a8ea6942f049c05086092d9a16ac109857730f618242ee96bb032a285a616c09f14e7572cb4b49038ea633ca26ac44902f21672199c82b0b12550c42841279c320ccc73781268667640c0d598f512060ccc6208f9909aa3caa199d8f51da2) (ReplayFast.packedGroup 6 0x50d40bc93ba95b717bc37798f70a9625445aa9580942f041c50b4ad987a248fa56bc419180129ce04095fa942f59dc2e0851a94130cac4b9c08321ad223626b85532d9521560408142908b0f24a7646af915a2eb4496894d2e6a145a199c85110a61d2420083330432184c30e866b2d0a1462244c53b0c8219ac4a68bad124e0d6222fc6130cd511363f9841910ad0d662658347820e5a02199c8ad175a24b44a6973a84f3055c3cd41e988fe25720f0c2072f1104260c28e5280d706ac1e4951480771fe4c7a81270076493c1a3848700d607a403a809f02122b8c5708f2b1c061bd41e382790666078467b8359013e268426d880d30090cce9278e03078e1bd467b833306b33eec3d994d9292a2012199d24f1c061bd432a85ff287216a43d68449091211bc7da84d7101a610213cd24f01e233dc1fc8e328213042413c812703d2027c03a806b068e17cc243803b0caa63d43fc83590e4262f4446854b0666113443b8ece889b113464443339e524c9c19989510ab2245ca818f2686b3025432a8571101a141c31a84690d8620f2084d8f5007603c4719812703d2027c035810907f20fcc7894279824e07a404f806b068e17cc243803b0caa63d43fc865d12e609e41ac81e108be1c84c5e885519a206d44224359b1ea049c01d8655068e17cc03581e912e6027c13c85ff012a19740f894390b52069c0dc87ad2fbe0d94221844906b262f4357884486b315c440684d709b60d6213cc27902f207845044279812a027c0788279028e055407485ff03e250e42d485df03720d9422184fd0a420d66a498aa715b214cc1ac4973824e07a404f806b068e17cc01d98f5037e25cc0bc8a093082117e24387f90ae22034487850709ae136c4d0845f0d3a2a9c5248ad90e3e1bd41e3853325c1282606680e90d16282c50489a092e75274093480d8caa5202357d8790c86530a250c5332c9a5dca244c5f3100a4dcc25041e9824e00ec9278c4900d60d1c09398f503d2122440686af02f222342a58c410fc24f4c7008e928d5f30b4357488d942e33e2406c4890d5e07a403583470be600ec32a812731ea17fcac6969702f2065c4468a7314162824406855909ae55f401480e912e529cec7a803b068e17cc0f481272b1a1abcb4b8179032e22342ff81fb0c861a2c33580cd129a2eb40fa81a72fba0852406c5f30cba334467c8cc119e606d43f086ef076211bc4068e8912a21834334488d8a52152c4468cf915d62b9c26b868b2afa0334014897382220572244c6af03d201ac1a3812731ea5a44b4b85ff02f212244b94a179e5a21dc7de497399f2330467a854b2b8522362a5990490ab17cc24386430cda480c4a889231bce0db473e48458ff262f424387210be633447a68cf919821f841d889950a964b84830888d0ab211bc67946afb1ea0d1c0f4984089133b3c43b8e92889b33d43d9904727c25f9a0f4c06b068e17cc01d812731ea084c2b881e930aa058c07880ff1c66113424481fb0c8619b44a68bad042a06d41fc8f08891307a4c7a803b024e15c40b180ff042601ac2268cd11982529c670444d8ae2615407781bf2d225a5caa785cd0bfe068c0b886ae83d300ec2b8806b068e17cc32a98f5021207ec321866d129a25445d68927124607a40ae850901fe132426b8215236e170c7938f7f1bfd07a608483470be6049c066844c821300ec03583470be663d4aa78cc1191233f437a986b19c101ae093803b249e63d47688127021201ac01d834731ea07a4aa78a7283d3027c2d5865d19a233d47a68c89036a1f8431f898b0dea5034c678ce10f5a54d42c48cfc8213049c01d924f1892049c1a385f3007663d408481e90c8619b44a788a103da05e442288da8667484c284854b0a66135c7db41e980d6049c01d85ab068e17ccc7a865d1416334467a8a0919f206d43f085870c7e19a44a689511276248c236846f1e9a33ccb4b98b50ab2135c815818f2d4504260358127007616ac1a385f331ea19742b8954f2f560cccc2a8a7319a233d40848f4d036a05e40f44333824e0d1c2f980cd06661136c64868a866700ec07780e931ea01ac093954f2f5615c448785ab068e17cc32e8cd119ea28240da85870c7e04240c7802902c60454679846f32225dca0f4c63f0b0e262c4c6899512764d6ca17859d0912411a084c1ed024d01ae093803b249e63d4768812700d6027c1a385f3090e00ecc7a83333082027c04a85ab0caa15c4487844d0a12141c31b84db08d21a54084949303d25742226c0cd01e203a4345817927960d141c0900f07090cce093806b013e01d401d85ab068e17cc32a98f519ea322431f86f5066633e42a5866912a2245ca8184a319e611b42ac844c866763d409385ab007633d431f8a09141601ac1a385f30caa15c408485cb0b9a07a41998cfd0fba2154284863709b657449e54855941603a40a393cb2ba2338431b91e90a4214cc679406b824e00ecc7a98d100d6640c09381ed02f200ec1a385f331ea190c345866d129e2284422d841243a38cc185897307e63df4377885480d7640c09381ed02f20d1c2f9803b0caa493cc7a82132a9e01ac0668ed10d17190c9aa88da80d715c40ae850900d663020c5d6e50b3d01ae0c581bf00d610941d3444d89ae14240a38520868f049c1a3803b249e63d4c81954f1eb63b421a3c127037e)) (q (ReplayFast.packedGroup 6 0x46441b19198ae77005c00780a686831e7c1a048cd91862334144800504a95cd631c823097e70ed45f9572b847639dab8ac6bf0e3d5bb62ba96e98c0219daa3ec5f528f95b9630493b30052024425f56e3882a598ab70d4e92926624ab68c0612bcd5b3e1048228ad9b090c82b5629ac521ce21acc927175a07ec1ac4a178ac6285ab61c1bd0466044c11456c18fc6604aa27c52f289d0a7e14f82b124e1466eb60919b06c24952b60c37306be46eab5ec4dd0a4d4c6e3bd878126350d2e1a5942d02e607ba685c63f0c82190c68555ef83f657bc33756a3818a0c52b4ec2a521dd5a1e3eb8836ad0b07ecad6568184b2096c1665679862220f441782e696cb17bc5b256778bde57c269dc1fb1a75597611f843a8e4708ec3915659a7e656e6bae814097f756e45fd53e18bde1bbc33493e11005510611a81bb0fce5102b26c0432c971b0413f54ad8f4a0d3210ec207036a103c10e48358ca65cf4a568834ac7f0dfcc0a563d80aa00ac0958086ac430314173560f8b6e170425141cf8bea17040e784a2abf71f5441b55d79d0a08f472195d714c638faaebd6551c7617a43278a5d1c6a1bbc7188823086e38bc1de84112a81298e53195b2ab9b57347208e3304862fbc0d5959b1c61573671986030c9e19ec12194430005567671e959d1c8149ce19d83ad24e5572eae2940f2f0957162f78342ab83249ca068518ab7b17dc1e78806886f105c21b4f7f8fd21f9435493e71efd49663af969481bb00cc10780dca3af02d407051d1a4824964153922c97f747448ea82bd23ad0f161e283c717f556e6adc82b3055e480aadcd1f1056e47aaadac6e12dd1535e415942a872f1f8c1cb47378e6e0b821a3c927175a0d1a9f9c6410a8e19ba28ac97b1302249ca17866f0686183c2d98514a797196432096bca76305bc0ce48558a9a21528e0c7f310b1146628d85190b7e587a50bc117276208ec313862b0a42212e2ef82288a3b14ec50b894d27964fca10dc21b043217042e1861d0c3e1474a41884a88bf253422f4215899614c4083864901ae07ec10a93bb115222b448f888729ad464e8e08375232556cea4b8b591c6e325c07c9476aaa3193c71f95511c8638dc3918e350a821bbcada8e390ac656caadac5412f5a38c2aa8ce3f1c6e39a49f2882b0c9e595473b8c4d0b9a19f471d8e3510a214a42b186ef08961d2471c96ab08de5542ad9ce351c6e4ddcc2d8e3aa997532c104977cab571f9cb54559dab3a10d2acfc1831ca100260d58008ab3b56746a28c970c8638c42f789891c86563cb8a8e2eab3b105c20d8e311c5e390c64b95818c8625b2ab2c6430cd955760c18c96aa8706fc3f5979888bf086c10c85b708bd285e4938bad142d4fce33783430c1e4fca309cf7d129a184aa94c01b004204729abc7cb0bfa4d5a9d8c23b2f1d35462f28d509893179462447398bce5e2a064c73901914ebe1cc93af27620b9aa8bc5f32d9d54561de955ca9ff17d4b2554a18be65282a61c2450875299e1de8a66a97714dcb7041c583820712a58c5f32d85529e2f3960ea93b17acadc50838bd656aa48ac52b12294076297901ca0c70f1484146af8826081c083853b20c65dbc35753558bda4d52a4ac5bf10954d562a6810726a9510e2fe9442a9030cac3798143094603fc23685bf2cba149aa21c7c728c94226103940d175a208c8445405820e3bba7e1c1b51f85184e083853b23d20d0c309860f0b660864b1e97f2a7e716dc9dd53cb8c2619ba9ddc107318a1462199c8530802041c29d83330b6e16ccb1f861d1cc54d5623786aea67305e44bc5269881a4fca927c53b1ef948a62a69770a3d314ec3378f7d129946de0c29526a10f2eb4a0688471092187c84351878fd220628b3c6ff103143dea2581d4a0c3111c221850a86e30dc40ed5033a1fe04dc8b35025909216fcbc1500f8f5a25e27e4c0752bad3f1ea1788af2bc2184cab048798be206ac20a87e32b4621e430993389f871f8c99c4fc18bfa50e27ded6c113593eee04294429f531b0c2814f99803a008c222811d0a413dfe38288129efb249c5d681071ebf086c10c85c12b893d6e0d5821a9bfb17bc6fe4e4d8bde39327a6c879035617bc3ee97b3315d3cb60d381f29e53112cacf48458c1257040f942038bde211202dd8d900b6080a791ce4304d63792789c50909b2032418a4e89912e3ae2740c32d1d8539f62c7972a9cd70f34c2f4e538aa20d0a711d825129938065c9853b1f351b2e3658b930aa23e826ffc6ef0f0d2d5e285850709ae160a479c54d0a662e5a3dbc6930d4a1f5a365c54d0a962e6a247c5690a050cf612f97c2864702449b0431b89ae148a02dc3b70bde06d4204899908621f84194832300b619b41a186130f0a53fc994405b8fc206d44a68951175a237c491967d04360e5c40583fd00b61b345ab88f2840717bcc5383b7081262943cf81b5133210c43f0865d040619b499383430c26183499488ab1246238c488880b072e123c35686cb054e1eda101c3b7081210c43f081b5129a25445d688df124659f4994821b31360e5c405820300b60c6c366833c9bfb18fcbe04de78a0e14242d29664989318fc2cd4405880a6392620c5930b220d4a616c71509792fc633094b096ab249c5d6861f0c365a02230c4610b512bbec08895095db1534040959c95cf041cb3c4ae1ac4e) (q (ReplayFast.packedGroup 6 0xb245f653558caa4d1293ac1bf117a0e9222fc10726aa493c22f52578fd21be440c522fa45e4a8493a829b24ad48beb639245054648bab63c29d055e49b2997c5e1265e0294435936084cf194cbbc87c728b2204c13384430d7e07643f496c6a90b52148fc56438082590ac25c6530bfa1f1cac4533fa67e51e239dc7570e75072e00e802703965e9ac24d277056649aac20c56b0a115c5e3f388572e2e214aaaac0852aa924562258914ab3f07ec2f5959eb07b17c403d583b845e08b42f086391d0560ce0118027041a39f2c12c7ad29ad4ff6042818327f95bce2a396f29bfb06146fe54a78c8a529aba8d751106d4476122911cb04715b499d50838102420ac0cc1fb1ca1544eb2a95132675605627f92eab02718ec4159366ad3f17fca185405a80a35c2911d2232d3e4862c08c2e901f14cf624380a8917f027c99e436786ce22fac02c2410075600eb07947c86cf06bc1b357f383324f02a8ac1af2a295f9620690868a3322c44d788ad125a041c3a985188b7b269c45488230b7a50027afc92911523d7ab99c6070fd65bfab8ec5fb015d59161e797b0ac13582439c498784a218e4b2240b188120ed40584985a662178a485c7eb0c1654c44c38814920b11bc29b851a8f3f208c4234689887a1adc22a8905121626143da86890f3e21a442d543d8fce50f2b7dc5ef0fba186c3078bf8ad3763ec2185623905a588ab0fd61f2f0158fe0c1859c824f092c0934e239c46515a4d1c6572cfe268c48841ad80aa06b40ea56099262249cb5555d7848a4dbaae9c23908652b1e3238ac686b3035c1ac88832df557363e78fc0ab7300fc05495b3802e03daaaec64703060842888c7172221555e11e953eaaa3192406b985c900358240bc81d303aa20040e7550d8ca618eaa6fcbad2dd5532e12093eea99301d49b054bf8c16532a18ec31d2a1950de04c81f2a83756e433753a58c4a178a9c8c359113d4dcea249852a6bf14a4bf253418d7e20420ffc1fb03fd4ca632a969aa223181c2624fd589fe5c72704c6c11c11252e362963e8d0b4e444638fd50d0a252a822c7dd1091396e32884590a053906052935e9c7b06e40c794229c735da45784e37aaae19b271ac7b30792597a5f7c6f127492d6609581d494c705e49e0498383f6260a52ec59106a113be27787730935295e9b994d4934b06ec1144321864238cc4d28e05064a2d324d2c31d063e2e6a486d111025642d2202c4051abe100c6b040df892e037a45cc663208919ee75b8d63081e3a9a05ec1b90179115e71e84570cf62fba442c54f0dde4ad233dc6050cf61bb632786768cf719ec12182370482181464b8d4516b222140918a571172518c71b80f90dd922e67198b591c7e0cb48b548858ac215544d246ed81ae440222bce3d192e298c7198a5d1c82180c1fa8e2d08ae54e4717445794c638cc33d84570476351452e8e410c060fd471681fb076a102499480b1115638eca24933b0c961f3c2ba94371c6a05e42fa8bf288af298c7198a5d1c82180c22b81af1c5e54e4a64445794ba3904bc38a6316b2297472086030a524d0471a85f50102115c2b685611c6e38e432480d72106245471d84492ef1115e5ac8a5d1c82298c33d93411c6a02042fa86730a5238cc3018e3f065a269427185551c7211bca0d8885028a034c8418e3b08ae246c438947d076a0f047178e2d0fd64f5222bce3b08de540c24e86ed0de6112422b94552036243472d88b9007a492a841c46f0cb217d42c381830c8e420c0ea87ad1126226449d93710fb2574ca81541b8bea245ca24849d03aa11240bc8183209638ea9a0c67b0ce6521c2b389a494c7073433d8429048a08f40018b591a8a325c99d864b03564d0452e8e412836073433d842900064cec2948c97047a35140fd81ab048a2d6430185f50102298c2aa94bf1c6d506e64b81cd0cf610a4001817903024f043e78e2c94c72d6404085f5035638e4b7b964f29761b94a0d4a5d839a19ec52e8429048a08f40018b591a8a325c99d864b0356298c9a0ce35290e156c2b38e3f1c72085471b4a63839a19ec52e842900064cec11e8d4514c638bcae6973294c719ec1228b590102325c11e8d4503f617dc1de934114ae1584b098e3e94bb38ccaa28c96934b325c71b8e3f1c662d6419694de8cf75fcc5f78a5d2ade193471a85f514c638fc737867b0cfa2d6430185290aaa02047208e390dde11bca818913175a249c4d28d452bae38cc19691f694bb56cc71b97f317de38fc9f78e412aa22d642a4864f2caa297471d8e350dde0204aae93fcafe7193c82b41a98bd606ac0fd81891ca20db40d457efafaa3b02beec20b04515f4e3ee98ad2f9549764159818a327464c1bb925ca94f150c22594a6af8b1d64b654e6388de14dc0838e62af8740f435e9038af83182cb7f57bf8f1e4faabc7c7dd27c15e2e3f583a2af1315143375783a82e564402081a2aee70ef4a37576d8086029a48cc3cd12315d760388292a7d74fac41896929f5317bcaf5978483af06bc1de81d680b315b4327883b106e016431a8fa8894317b423784a0a7f7192c9fd9802ae7b03ac0798028a79714b4b9693cb12995c0e21e9702a4a70fbc70c48578fce215a8c4d25323060db48c4525386d60ddc90440398e5600e28dcc6092b0946468c8837306ea0d7c8dc5191a3220d841bb9252a323) (ReplayFast.packedGroup 6 0x196401184e309962bec4e180f701ae52d488483e5113d2bee11d93ee806360f4548844300625de432797870a522bec4ef8adf1c9e270cb76857914162b4480e8aea9c9f110cbbc8adf0c8a06ac265820700ee4eec40e88230e925a4c5784afba7de193c2219779040e084c32f8245306620744158911137a612c5b9864900ed26f626582070cb2191450280771152596c4e549118996081c32c89e5136227bc50288a93165134e5108b11162e407457e407783565ee2018c2130c06197cc1e8a910cb2110cbbc93ef0c9e5e1c01880770ade4d1c4d889c516e606ac2fa846f0b0e60cc4d9882b1396596c20988ab035224444de87d92a6d01de56a8245138d00c6bc385290c9e110cbbc82070426197c3fc8a910cb200540138023003a2bec4f18b010356161c2f596f73066284c45488ab103a191c3a7818326b651241f8891d2c7e393c0ea84d3006201da57dc2070ada4d1cb9c81ab2dee22aca24949515f62c3ca2f818314355256bc385290c9e197c10381ab2dee22aca248107042660cc40e882b0a362884c2d987b15f9146e45889af115a24b43a98413292a146ab9cd3470ada041cbc385290c9e084c32f89e913c211bcc19882b13de1d4cb9c98b2b15b08ccc5658e5880e6302c68c6430c7e612a587c4432ef22c3a112c7e7044a508257dd8cf268e2beac67c60328c5632e2bb890694ab295490f56df835e5b7ca9a58c190461d4c423585b88865de45884b0d88865de4586584b888600540138023003a5de4499583d87de27fab33c7ad2ccd0896a67822527dd5e9e2218015004e406ca2a97318f9e0672b26c5fd0fd65e9aafec5fd0f9e16b22b6c56d121d547e3e7951eaae33a14aafc82b3065547e2ff985aa843197c30197a6a81f0b2cb265321846a10ea96ac7eb0cca071cbd352618c6618bc2f1524d8c4618946aa51c58bda557a812ca4f07a227ba73fc62b24c13006329943097f306ac9264b6182ae03e24cdc643247e170c4cd4aefa38a083c8a24941a5da0d5c96a4689882e106c20098af14ce10ec11e8235044e250473f407780ee1a224a0c9411d623a9475a8ca71802503c1f88eb32aa63a3a4a0c9411976304cc648aef2aa63c124a0d4210fc62d846018bb3181e208c321855112812d863f194210cae17c40d78b611d8632a4c8385512642190cc1e8ec5129a2fe43e4940d204a185c40e88491d7a24ec41c874908da189c2934b6196c632dc5b09320a8432db45bd8b6f164e2d8c58d43ad86760eb41c9540f8ff25814c7f940f26414e1e2f785e91de53a861f88ea0a11f04b484750b7995a32bc2258cb2a16742cc1f190b68a2f11bc22584cb3196547c28b4925924a13c29afc1831269299e5338e97847a10ea533d8af082e106c200843b046a089c5338e7f9d5e3b0477f8b75181a630473f95531df939fe1de9605255245c44d481311cfd299e21d8235315e105c20d840126be3a5cc819387197232ec6538b2712da57f4320863f195a32bc5338cb2a70f190c9c38eb5320a3aca9c3cb631e0a2bbcc644e97846a3a5c5d9955331a13a5e20b8e97194e554cc674e978be2106c0d78e97197627ec3f198fb1966554ca10973119493a5e11a8e9731f65de49c382669d2f62bc1f88e972aa62daa74bc3f11d2e060caa98e9a9d2f0fc410086430be2296474b94b32ae13a5e1f895531d2d55c6a04882f2aa620dc74d8a7714f2549cab893e70a52375c380879aa6bf10045b78ea5150629fc6548c03320e3b14c258ebf030663946ed87132d424d7c3cd590795de60f2a4dc199293564164119603281e5d1ac81cc0118262eccac08c10b1ff2db4593958116f15086200889311be508465258fbb096110cbbc58e5950629fcc258ebf0c86523c75d9409106e20bc3d693e72ae21fa437c903d180563663898792b1a30fc45ff583da8ae63244a88b63289260f474858c9b1923b1a577c1af077a515c577899ab19f0fc474758c987e23a8a4b2ce9b07e232ca129c2530d9e2592c62c3f11d39630674e83f1196962fe1579270b15f08e421d4875859a21d416b58ad837622fa003c1af000d239e20888e6b14f1c4c3cd48e78fc6239ca9a58a58dde5502c4dc1af010217d41da97b1a6e6076a1b3c3bd035e1f8420597b106ce10c299ac82b2669600e3019538a5df1d4c977565188de14d43a996512c294dc604086ef0a9e51bc4c9899526e2226cc015893af66262cbd75889853a4a8ab11c7c12c45621e3d68ac6b1070f4486f587b8306517ab53c7eb2d4d61e631b8502b0cb003c14048e791ce50860d7833b2841616e0cc85ac93070edc4c155cd83325732b88c1b52e220e5ac29c53d30a561563e793c0a04b503449387530a7a40921acc53106b1614e206821aafd71d4c28c96148b7306ec210822a8a335e4c2dc89a684371d4c28c810704355b36206959e927f1ec43d7893ea97706ac10a4619a976244430c96f6ad8f15e4bc356538c322442b27c3c1030a53b29c8c1fb272252d2a2fc5f528bd56d620e97eaa8fb041c29b846f0356594ca3e54898c9a5b32939d7071cb149362fa80812c9d408e33384569f3b0f3cacf4beda73e56d239ec5e7089614ac237873c94d34cec9e094550d7e013c97584b10ada1c72532c3ad067649cc926829b252d29862c994889373375400e8a6914ca26e45308f9d0a8e112c81142c9874a)))) (q (q (ReplayFast.packedGroup 6 0x2544a2485f10886418ca2f837113ea3f245074385802a009c011801d12660fc4557429593de2c5429d829514410df610397ec852b17c422182012a4a0fc44a78ab7114216c4a5a898f160e03343e49328841b03d40188a91041a0a541be89ef13962c5451083852a4a25345d698af03fe290a2d8c44302f2060cafe8b10870b14cc29c8afd31962c5a1bec29501ea0df4ac7838486fb0054013837d27ae06721c2c0f50b620054013819f14f2009c35283530f920e122d8c0f5052a16c4309485387e22862309c355004e1a941a88015033a0df4ac789dd13ca273c19d8189237516c614a8355004e03d400a819d06fa563c82183f1004e1a941aa8351002a008c00e8865067646ea1bec7e70cc6110c2fe85a90c52214c741841903950a56106983d13862bc407a983d13be00c45718a9114160a5456898cb2e0a5a5214ac4430a665de41be420d81ea00c4c1e8a910886208c1068ae313be270c2f88295146616c455d87e30822282c4d195dd15d62bd4c65977906fa2b422d8c66515c6071c96a964d0c0e2b44299837d141514764a697e286fb2b7c2f884430402060c4c795df2a4e033481b87ad26510a5607a983d041a277c018829515c5083610689bb315e28aa106c20d00622a6414ac413040e17c4ab08bad116225344d78a9131824c9c1a18af5161d08364eb80f5841a0df407a868915f503d601889a3052a083454880f50b620a5407a851d006208344d18a910c2627244d995331395184eb3e88b1135e54d48f48b148b6328f44da8a430a76117a07ac0f5041a0054350802310560b9ca0480f7062903d69d580270d4a0a541c58353041a00c422180150d42008c34d8693003a0b8c07a977920765a544158281052e5c14a0495ab0e221e3c5258e5f13711476207841114850df6c1e8a9100620a5410689c306fa28cc0dd8e3915c614ec4d1845f9f7a54d21becae30a76103c3094295841a182c018983d1522008c00e829513862aec82492d51466047c1268d34852b0834305803115221a842c7844500461a6c00e829506fa117c45c90490fd64b54b54811f0ede16c42c1851d159614cc29d8539174d16c605287172185147683c900d23fe2dda22fc401152200540138023003a2b0c4df853b16010df614a820d00622a4400a8027004600741be8ac3137e14ec28e95ab20d22bec5628abd145e104c22f451d952200c4106829506fa2b0c4df853b002a1a8401380230d360074758851d145e510411a81bb158a1d9472087530b0648521bec60b0d4a009c0df87eb074654dc1a84295841a182c00a86a5004e007442b85b115f60a540df87eb12c651941d180ab06a20df40f942958d360074523829514cd2bee011801d046a06ec090822e94cf26fc0188ac3152200540138023003a047c5179737020e14ec8b69163249e0aa415198568b63215c1068031152200540138023003a100457d8ac3137e14ec2d885e103765044517845f157916c6106885715f626fc0188ac308022a4400a802700460074bb48ac510462c3405589070ad22afc2d88a67145d16c632084cb0a76196410381071ebe12242d8891c961b14ec3058015004e008c00e81f5046a28bc22f8abd0e22430a57dc60b002a1a6c00e81bf0fd6258ca3280ab052649d40f94857841a182c0188a910b1e111442b8b1313922b0c29e88b925aa2c3458a8a3d0802086a42bc20d0c162a4400a80270046007457d8b0d1d62291c4df853d065614745179441046a06ecb41822f158a01d407f87532b82615a28ec6130a3a104c3a4885715892c3635086a50d361a4c0df87eb16a60e9a57dc401152200540138023003a2bec75889bf0a7a2c063098689145d2bee197904894cb5a64b754a4b949a00543498ab104fe29924d1d8d11432191c5864621853e0eb492f45d78cb23ffc85295a721e50eb615d82a924e10876103820113e50836548983d006259742218ae32ef22b7c2c385e50c7e0834568905d01424c24862852921862b5457587170996292cbaf90471c722bc44a68951034e06fca67882b2076237c49389a31576100455585bf0759083657184432ef22b7c31f821d175a50342eb820d1465175e30592d503762aeca9a8e38843b2b8c29985d715bd0836b3e9419157606fc71c4031b07a2a44018820d043a532c4e1421d843a28cc11b93ee843b197c8248abb0cb2110c1098207020e087445897790c9e5e1c505983315be14a440e882b0b0e191c57886210a36132c57598cf15a90836ba98031af4e2a4c5488031307a2bec1068b010996138c00a97a7004e067c32f86590046161c32293ef047a09144f980f7136a08040c1853101ae52d4885889f0ce623e440e98329603180caab89d0841b2a44c1e803115f65e9c727820d13c62c044e84e4f94722c0c580c23d275908365488031307a2becbd38b01002a009c0cf865f088e163c011869b003a393c32698cf268e4dbc054823d041a27cc4da9833147e28d40c1882b0102604c5218753215d393e3019557146d2c063018659002a009c011801d048a575ca298e770c5628dc5808af3283a3a142c385eb08de2afcb6f8b0695f7180c51989df25aa5e9c5058abb15be2bec56a8e4f138608eca294e4f835e633c575853d0c065e1c2b3908315a12beebd38adf0b0e277c50581830c8e080430192d5004e1a941a98015033e) (q (ReplayFast.packedGroup 6 0x2a44429821d023e5d4c1a386a10d360df43b2839d16221f743a99311244e08f451c439d90a65d4c4dc437d8a36214a1a3c9b913c908761be811f10a600c4548821d040200542ca802706fa067c08f885300622a44350869b0a361d941a3839d0c024d1caab89e313ea28da1ced82b073a060c4f789eb13850e768e691cf0dde1d4c57e43478a3600542ca8027033e0e74265852f068e0f9426989ee8a37193c32f957087cb193c32f8601283e555cc19856d103a20ac4de89ee843b00542ca8027033e0e7432f89cf0c9e0f94509851b0c02507caab89b3043a27ccc19881d00ed146e221982b141e5d9ca8243e5939e005400e93473056283cbb38535261a15bc49089b2873b110c322864714264d1cc159767239a165c981437daea6214a1a3c65910465faa14ac443088e0e7208fc2951532047c4298a910bde27fc1be907f13ae0d1c331971b086a563c41584013066194c1f28ffd11562eb4a24894d2fc62afcb348b0287cb5c6c2f78a370a36512cbf14347a0fe275c2f78347160e5f8c4a68bad07ca62bc52143e5ae523ff21a3d07f151e208c10085ef279640c411c8346873b1944b56437d937627fc32185ef023e214c548853b0cd625345d6839d07ca0df44f7971b2b1e27744e8437d8c8617bc29d866b12a251244a7935b129a2eb41be851b1622621c41b451b802a009c011801d2e36563c51c9669145d0f9632185ef0a7619ac4a68bad0a360fc41be865307ca17242b6971b2bf62ada2b6d55f1485146e4f786630ca613aeb8d955e873b047c4eb89ff0c862a4429d87dd0bde19ac4a6940d1046210c3a48295023e2564444894f26b608041ce844d296617bc5638a92889b17ec1f2439d802a0074054839c87cb194c2218015004e268c2d4439d873a0204546439d952243ac2eb857d01fe52bc8284347954654cc515411f823e0cceb2e8852823f0a5454c811f10a62a4419983472e5214ec2f7839d0c8619ac4a68f7d146e146c9a88a42873b08742f791bd13e50d1e99088528667214c08f89c7066626d411a8347139626cc321896d115a26fa1a3c023003a2442199c9b30c86084c4c4851b1395047e14a8a9100460074226860920d20ccc1098207023e0d1c2f7864113121224bf189cb129a419c45c4347840e005401184e301ee132c50c89c9149a035c2988107068e220ca8e90fa8667113430483330fee26d2199c44d0c120a5419987f714790cce275844d0c12005401184e301ee2a44265885300621964352858f004e111400e85ef0c825f8c4a6894f073a27cc33283e5066607e4502856d12650cce199841b2eb50f96411971b14410e7610080d7200a400c1f288f922260f841a9839d222d13ae00a802309c603dc42986a1046a27cc1f9968d14511136271829510a62a44011801d0afa279c11a821d023e11344f989b5146a28f406b8ffb0ada28e2226c0150046138c07b84cb088611342988107068e43fc8bb894d09d6035c507895b1431113626589b31392271432185ef13125f8c4e5894d175a249cb3e9781137e1d24226491188360484c1d48b9975a59f44df456d852a2a4422185ff0ca616a40bc87f7136a14c42b647f790a600c433281bb2e361fdc456c41715f515b610e89f3147a035c4db429590a65d4c14a4333a83a22e214ac853052a0914a4b4295915a214c5488659052a15b448889cf13a2278c4f089b104021924742823d099627bcb2a882313ca161c225833292230a5400a801d015215b401180f7115a214c4888967047a28aa4b3c015003a02a42218027004659540cf8967141e24cc4d9844b010242ea4b3c96716e64ffc57b49678886060c8c291030896035c4e24911946e2bcc4e3823d303d22b64298a9113ce10d41098245052a15b44dc82070cbe10043279833103a20ac4889561115a24b44b389f59426033c5834967937a2dcc4b38af693cf10ec42949119222278a4eed67d13ba0df44df4613865a10c214ac443002a111400e8601052a15cc30949df846606eca4c49db81ee51da4d1c9a32861270e3a9931889df14e48238951122e253c48f863f0bda11bc265844b09de63ba4dcc443002a009c80d945513471f540ce49218152020487748b983761fda42bc23b1cdd214ec1e8a8a8d5f15c407885068c27029c25f45b18af208ec9bb45158cc6193c41581dd30650cce4909550852b110c22286010ae630b2106c41d278e071cb9a41cb8a2a1e2a07ac6072dfd00c614a87e70cc6083407a8031307a2a44a67969508021d241998ae313ce563cb9f8ac3147a072c0d782070c0e398c57c4333852a5a543a4882b0fce198c106812901ea60f454880150d3600742d88a8b2b1e5cfcb8282970396181c054908513ae190400a8027004600741998a2f2de6288a2d8ca910a7620ac22197790cc616c44ef8ad515be19548238e7d129e07e44508a0b2aba033482845b1ae7e2a3c28dc82b0cc61954c1943858bca57ca14ad55305290dc608388230a7a146a14ac031052a214c5584295952200c407a820d052a03d41b889db07e2273a1b8ca91041a00c4c1e89a306e22aac1f88a0a86e314ec2219779070a565c4a7935b114217c401386a506a20dc450182012aba2b1c0c194b5019a1eb49948aac86e314ec2f886af002a009c011801d07e2410c8db89f306e2069c0d788650d125e2a1b8c7ad2b2e) (ReplayFast.packedGroup 6 0x2a3c2aa864d0cfa00c40a08225151e155422184470c9a1414222936d015219842c7801d02922c2c415863a844b02a40a080310cc2110c327882b1cfa07e41a387e72f0e0894bbc94cf2842156c5158a930802069c54686450bce085c22588a926b6599c2cd434782822a6c34d8693153a0e7454985150dda18041a34515953a0e745498141153600c434d86930ab60d1e54687190dde112c1a3439d828202a42218015004e515480d87d50a2a06721a3c443260502a60188141088a111c350869b0ece147c2ad8a8d143626ec00e8015068e275c05480810062155454789bb002a008c4ff80f72a750d1e0a08a1b0062111422386a10d361d9c28f8555151e26ec00e80231446047400a823713b627fa0a0c67b02822a640188447073a28ac1a3855f2bfe417407f89d70be206acaf889fe868f0e7451581410d361a8454c8031088e11141a387671546147c2ac8a8f0c825064541434795322a3454d854b073a28ac0a08031088e111442985590a4227fc07f8a3f12be06ac200834713ad214e5468a9b15322a3c52697a4873b0504018811714c9050601884470d42111434d867b149e214c0a085850a3e5c6c3b341418cf6214c34d86930d422a6c54c89bb149e2a344e3895911122544a2489230aa2299407f8a670ece2a8c4ff814114a20e7454e87190dde1f74a378855046a487a42aca8d002a275caa583c9148a59bc53c439d953226ec54689c712b222244ff89512892245c4a7935b129a50342a88015004e007442a892113ae02a41ce80811526067c0c18a29215e1deca7f4921806219848248a7b2a6a2a0a42ac14310aa01d449089d682830c940a04a6790a65c6c33d4a65ae36288a429ca9b153219ec5278a8d138e25345d68023003a04744298a22949f2a644dd867b0062008c00e8a4b023a288c9a78a8f27e629364a68bad10a5292e10e867a90a75c6cac78a83145659f453d467b90a62a0a202c4050cf5291e05d96a2947f190caf749e98a8227a251cc5ef2dad28de2fa8aec8baf17942eb41d78bee075a39ec6450e791cee419873a946b17acb1f4a338bf24fea517c7e72f850e163208384939f164c4e7403985e200e20a5c14b1fa928a62f58ac689bb1374be249c9888e2722482c1c91209288e93d803094374cb40184a198ca24d5a509d04f0061283e82c80309417558c0184a0795fe00c24fac5f314e527ce0d797d893d7194c6f349e98bd23ca24f3c53d15cd062e2f4818a93cb17a45b449e38a5e5eb24f0c7dd2f212776320905e92e317c44b849d1836a5b024e7c5d52f2d1a1e3228686939703c418c448f8caa123a4e4cf990061271e2f698f6938b17c4a76490581264a42299c64f10751066325966c8487210ca41890483971f9c9d5860b138a106453c8a771d1e090cba98e9d03963a7c389925728225efc9f5875f0522375c74a8e990a6648bc93692a1281e0aa487541cb8fce54b49d589c50fce106474782431d2251046ae820714ee29e4200860b29ea1b94be181cb2de21eecad68e9a83971d2474c8539039527163f397c3275629e453b9716848751049d58e911aba10ec121823f2cfa3a746528b6b175a190c4a6895b1d2a1c4438b8e9f0656375a4e1c7e90dae40f24dfd1f724160a8c8f149bd8c8629924dbc5472cb126d601f96d2936730840c18ccc86630c0c2178783066126c62108689084d268e35a931c88c3194423042ad855a268c9a182bd057643324d1c2ad219649ac15f9276855b268c15682a5054e4372156c9a321a20ab495149a385460aac15490d6856f0adc4d191d105460aac92342b79362612415782b724dd26c6916922b057a48c24d1c29b054262224cdd1f513361ddc3bd9218933747cc3b991f092cf4f141e949618d621cfc47a83fa890b121c242495f8c8634ea4a2c24112c124cea1792289243182c11a968281a7191c069818704212446327867d0dda181412348b987ee408a456c5cd2a591fde4af8944828303540a0431f8de20c7c3c546a5925626a4b28437fa8620dfc2d445d78306534a2cbc53d043508660fd82188adb275c54d90c5151914762f696ab124e147229dc959111204fa28dc44b151913ae30384c289a71d4cb0f403180622a0a21cc4012dd50e762218015004e17f432894312e6219448254347847e10e208fc18317e500c6018811f153908763448434823f27fc5488853043a17bc00a80270c860d1c29c866b129a253c4a88bad281a4d6ca24837d023e275c1f883f3073a067c269966903062b1c3d684eb2b1e29ea275cab714ea0e241358a4f204a266a1cec21d10a6190c54885ef068e14e4335894d281a0df4329839d1545134e588971b2b1e2b02199c3d11335047e548821d068e14e4429811f0cce1a84352802700460ccc269958f073a0b9c1a986550b02281a269c3331522047c10e83470c8617bc29c866b129a50341be8951122e00c44e583f314ea134cc158afd0dde53548e28a4f00ea0fc481f8ab689a72a4408f821d068e190c2f785390cd62534a06837d0666272c1f98a7512b2222410086670062009c34d869307ca160432a9061019a26dc0bc83f1156e134c38d8a4f2ad6430a269d8752f290f963048443088a12f425f80a530590e7633184ea86fb208cb1a4347823e2a6a10eca9910a65d4c08f821d1436214c4f4851b162e033c74b8a3e843b))) (q (ReplayFast.packedGroup 6 0xaec1519091016a4272002cdd710f60cdc02b88d310c223ac00283d903022c4a002c005129202d41429126929342848b098db22dd21ee4eb8d472359037606e887b00ae46b469d910680af0cdc46988d110c225246f380571bdd21eebcd887b16ae42a4152919c96af0aec15190a690f734ec8d640dd81ba275c5d340dd974e0dac19a88d110f603741b0913893af351cbfc426382b2503c3cd40b3871610ec00a83150192203414c88370d8a39fc19782e904b2563c214877102520b7c0a885770aca4e2c0188b570f260b1c37e8713139e556c31d86530342543c5d482e70166353419b88d311a2218443d89491c7237bc06e805780ae46848cf89d72345015e131828500ae42ba6f7c1a11c8243d48828def221939061b58ba69c73379c06e9127227a0f7c84a4de7a2a246746f791be9a9b068489b8d3b252e46b41078361194934ee0d08d3b1a8f0dac1ab91aa9a7706845d391af273246ca5abc7350f1e60bc3b742df82be2cdc3cb4015887610a416f801485ff18d4bbb955a802b5d4412c8837162239649bf86c5002a0bdc001865316ee20ec2e685cf308e556a17bc2f705da0c0c180912c85b30bfc16c8b57231d34de01f80fa99972ed46358ccd1e9a332a69ac58d2a1932667188e2d07e2325a648ce471c96326472295331a8d2da62b28520961f2da45874835aab620d2646c60b24ae4f9c7bf94fa8397072c5ff4c85803200340d14b0f961e4902616c5ff16ed2e9ec488e9a96ef194cad28b76974b0fc461e42df85c20b7c3479864974300246014b77a4e650c25b4d07116d12dae1f98f2096d348e4178925a96af0bfc178919696a7055c3cb43c5801e4a0a17ac1e500820672175cdd500061f1c1e242d985b20bac17a4b178df24f9a58ad59505c52c4e6458c8f192232340c296a496231b14b86436f95761e9a17acb0f06de469417a91b2961f41ac94242ffa34e469417f918c8d0f132c3434b0d827a04c481947658eca266a585c7e127c12c1e360871a915b22b4a9f4b0387a2567a580c0752eb12bfe379952295fb06ac2f889bc95f7020469b4af98f5a5e3a57bc64d3151261e4c39583045d2bd62a8878c95e71b847074ae7955a26a21bacaf315ce0dd445e977a95cf2b9c579caf506ae2bcc1b4836d23a6252c8fd4af5a3f252141b083632306252c9044af3a3f20dac8c04aed82324d321bacaed06ea0db48ea4aeda4120da48ec4ae795ce46249c1801115312b9e02698090d2209fa191c1bd06452b8e3f097ae959719545ab4ac788ce16b23d3c34d295a1e9ca7d4ac5801a09c443a431d81aa0c72561c95712a625f432183cd0652623cc6b96730b4d2b0626b9558957f1db41884abd92a2248c4a7935b0bda312424b880295771faca7d4ab787ea3a4229dc53b208d2ac60bc8f2c93d3634c4f44aaf8c065d52556d44913e605e40eb4a9397da0e92484c6b3152624243a2434783420d1c1c14aab990a0f3466e4aa38f6625e22e9c5d326c6511a54ed45528ea4f0254dc60b2a6d12762fa89172892592424e4a9986f65f7a549c6b3006e1152090c0c502412a4654890eb22ae04c48f74a91952204d409e909a952342d409991528f571ee43d54a8f8caa1422546c5fd08d12a0e2a4921694f72dccb098da894f3353472485e50bd6318253ad74b1d1d20ce4188833284a57b2539cbd32cfa3052533c40f1d1d2996006964094bb03c42844a51851a0e9a527c18903023112526c00f2c21292e0c28cf49437286ca324a458d7e1af4a184a3f802202aa41fc23f107d28ae321895a94371af440c41d983b2466a509c04d2c9527fe2c98a5c90a70db41b5897889d313a4429907293b71894319883a93af1acc4ddc7770e4e13b43a0495f859e0adc6ea44e989ce13a2490c3992b7d0a1e1628e0e84c71b3c1434035806a0abc131458f890e02ba05dc03f0b1e164c05d98ba921f171cbf44907a9be253217bc2f706160be489542f7a26a0bdc9434855a716252ca18485389da41b2349c68d0d1e1d9a274c4e920dd19ee2a685511fa1007600e8023023915b62f394908a37146c2a485451749146e5d085511f9d14562a197c8883f107cc2784248887464c1b5836906da46621cec7ef27690d1e0b8819e844b118cb6d934082835bc4b4a40a994960d1c54e8141153200c405482250aae2a3c3208565088e1114011801d14560474293875f0a290d1e0a08a99006202a41128557151e1574546852908865de4549844b2bbe554c53c818913fd08960a08a99015208942b68a9d120e2a3429f8346844b02a45098aa302822a641128a8b121e2a3c320839d153a17bc335894d281a5e14541439d8152243c54784432ef2241c549851b260108961ce822502822a640548443121e2a3c2b68a9d2ef2241c5498a8d08964834aef823f13ae060c4ff456d82822a64054890f151e19040188447088a148411281171456284c28acaa313122a0a1cec031088e11142908225022e28ac05480ff02822a643b8890f151e14fc546856d120e06ac54e967713fd0d1e5038a8e844b27fc0a08a9913760054011890f151e03dca8c41418152050401885612f0d0506a598031015261bc5498a9d0bd215844878a8f2a8e2a3422586450b364d6c4c68931281a193c33b860513ae21bc55187dd088a111c28f8749109256f42008435151502a60188141044a) (q (ReplayFast.packedGroup 6 0x1e4c2bb85650dca2ef45e0883710761eb4329873d178520d602b880d0f2e4dec41a816102c602fc69b480d8ae20b943cb93cf10191e3e3c7851e9013172ca90478fa6f60b94290407b887601ec2f8805704ba001441b87ad106a14a42b885770aca055c3c78031060e4a743c986e510c22294417883b0c7a194c335894f12a24d6c4918989101227e48db8c49154a112c4e78cfe954b3314aa98d1093f3340468f8fbb0e26323a4e7d1b70e7a3414aa98cc2931333546698cd70e7a3362452c8370d8a097435486fd167209f2430c69f0f822ce472c483580ae097421487970f36078439a937b17fa4f3c0af8ff9060e000c4fc88348f1f17c464d8c9d193e5cb41c289511942248cc7d8ca280f701ec02b929d0f2e14a4b948afc8df30c1c001462180ae188203dc05700f6188632980dc80f701ec41b43f9a53a1e4a03dc6430be200143d683d90e6a1e5c3c985290dca19ac4a7895126b6248ca248a29315e362c03d88091afe554c6e243d980ae0b82175c1ab145224c421a8bad08710b660f09870833f19142b64057800a015a035c8a507b1015e21d8239086a20dc12e8427141e509cba28057061a1b1403582e72916005c007952d2b7e1d6cc38826304fe0b7c3c782d480d720dc36287572a1e1e5c3c9952d04d615dcaba405786324f640ab87570f2d001600280570ca601ac06e97d71075037639b883a80d710ec002831101ba091411c84350802067c02b81090ca6563c214883710761f543e8882f00d61aa40ec8e5f192207840ac82d90f261bf436b82eb1baa188486f42d98da21b744af41e18f2e1b443cd41d982ae09e4368879680d71a74035876f16a60c1a06ec565087610d420080570ca6001411c8245106e20ec3ea87d1033e0bfc12f806b246e2c3c1ab80dc833f420472f89d48213194c41687bf1071036e2228b69006101ae12f81d914a5015e002843b0852015c00183190622039c0ab876d0f2d015e002843b2b1e10a4174805712c6554c0d08837060e09e43d687b90f8a055c84090090dca1be43cb82d900d6036c58980dd94020fcc55240db8ede1a8c4a480db07e6329206dcf171e321cf478a406b998e0fcc78d405781ba10ec11c82452b1e29e402b83d52c4610d40cf8401139e00c44a494b310c1015e21d824514f2037411c958f1692015c03580db194a08e468584350802042462999051b05036e1fc8cb30f6632e2035c06b07f234ac3d98d2080d736146668f411e7226cc06d868a80af342c53c958f00d610d420081e100ae2dac666405780ae3e5c1f88d2a80af0f2402b41e183c2314cc828d7083c32d5c6598ccb03c20f244c48bb883c333ac0f08bc896af0fe4084c10907e63c7a084c9891e9a305a035c06b16ae2e946598ca5021263a45e44b5796ae0fe45e985d71afd01ae0358d8507f231fa035cba5199a34ac6898bcb00d634825d2c3f91749314e6bb8d9d17ae40b46cb4ba5974a3d04a528c20974b55944a889232e163cfc2eb8c1e96af31ac63e8c7f175e40b463b4b49a8125ae44168bfd2d0d037621d80dd139e06842b28005048a10a43cb875928164f640018e9d05b32c3c1b582d8939f10ec21483d52c462c4c0cfc013004a067c19e493983f606ac99f955c81bb10ec122958f04721edc41b87ad01ba50242b896b9105e2d243cb47b7afb635b206ecc0d07b23bcc2c38a290c8e24c45d68e711b7636c46cc8dcd0cb2132c100882311f1001621d8239048a563c2148259000a0f54b1184350802037441b95530f5a2c4c4e787b72d7262643c98c0d0e920f647798a2912622eb47388dcb1b7636c4c148daa8f6f10a421d8259000a0f54b1180dd1626273c41b87ad086a100411c82452b1e1b943db87970ae215dc60683d91de622965148931175a39c46dd8db10e7a36aa3dbc4290876096400283d52c46037458989cf006220dc3d68435080208e4122958f0da239e43b794090e6a30343db8003062a033445283d999ce0f6468e48a59de628a44988939175a2294738955d04023662589c5650f361e5c36887590d52008c222844705ce2da40a4831513af0bdc00149cf8876091406e80052aa629e441b87ad086a1004b1183d504b208e4ac7803110c22526a0485712d7239e43cb48619a1621844a499051976304c77c8a2912624d6c5d6894f1ffa36fcbf18db690c321844e78fe51f0e3fa462b8d191b7a596c0c18201294521866298fdf1a2221846da49cfafc6253c9ad89cf1dee32e4100935b14520e744118c64939f3e2c6758a291875252660189490bae33b47a68c6e92933e347a68d968f6f30343db8f8919ce3664430ca2927e239c23dbcef307e60f6668b8c791a4a081cb2d8823115234341cec65920690a1669183f31f210376afd8004802b1bf4aad400584b210ecac78015065e39fc41b86c5000a09e40a4815701ce03b43cb827f0da20b1c38989cf0166194c41d93630c6a556c3b7844516d102ce362827f058e09643db950f17524cdc1ce83a4800b10ec00a8263106e09140948315016623044a597df0d5e0034007801105be05442bb9383000a1db43c94057974a2f2a002c38b062a0ba421487710f1e0b9c34b97a105261fe4a2180dd000a015c14283d9016a424c154912487b3457c154909e850b459405a913080af015c14280b52f3644e41b08ba6850b4284152916080af) (ReplayFast.packedGroup 6 0x94431c93c6836f185c41395b7036e11d449d4313837615c435780f104660c4a28ccebf0a321a02189d499062605940b09775166e1e5228ccee12a9e3afc41a85189097571cc824313a7120c4a41ac80d264235aa406d5331df11e3e2b886af2eea1e6a39ec0a12e491cee2d795331afd1cde7b4967d1b8918863ee8ad88a333afc34085191d7e563c77c95330c411be620e8833278d0e7e3f58655140e0e7a342d7292c0915b6124843a873f54e4b1187c90b9e5e641cf45199d7e3b843408ead0a3215b46059457129a2eb4b3e971b1ad515b62b685238a463ab22b6cc2718ba560462d45199d5a15b43f38c0b07e2515c4a68bad2cfa1a1441585188d0b195441594dc8d030fbc7674621843a35aa30acead2a6a3be22eac3f11d3516be1f88f40883710d421d841b049115b6605852396c63be228cce831afd1436192941a890303ccbe6444781320b32222c569014a44421fcc6550f9256221efc6c10d8a205a1d0c6e5207d0e7e7ee881286ff03a4a8d433789fe0c6217ec40b076a17c417e431d903e0a9428683de86132564444831c85fb0bf421886112da90ae630b82b880b710240da805b120e255a17ed407076a4f7216fc64f0cf90ace16f82b285eb402418342f3873e0e845f642dfa7160dfa15cc6152cad0ade20998c085675c1c42a97df0b5d0a161be84cb0a3107a611c8e6e82bb181411b81bb03dd03063ae81e8812b03040ae80950aca1e5c15981170aca057c15a875928160adc14242b58092592a159c15305ea503c18383191c5a07168cd9383088502560ae80c10472025408b8035038a054c17a95e9281e0c1c18c825f0566274c71983c1236907160608239038a096412e806b0622294c4fb83f51c65071608b856502be05743848035056a0b1c0e2970c856b045c2b2815f056a0ade174806b05ca4f3c29142b5822e00d42b2815f19320c44076876d2c550ace0a995e9060e0c64529422d949e292c5dd41d98a7e5dc20aec5650f35030608b85650566030207dd3e7106d030608b80fb0bbe2da431a8637038e076411684d70c4e17543ac8665018103ee2b28117006a03ec0ec875f045218dc5b485dd045e5e6421d8420812b045c01a8565046606ec0ec8229045e18dc5b4809501f61a2431b8b690bba1d7cbcc8420812b0254bb5815d2e925392159c163007e0582158c0352bd2058a0e2c11702be03b4bd181c509010abe15a82b6854317c471b41d9822e1594291895d0c6e212a07dc11700520714bc6957c818318ec270875f1361015eb2e8004802b08fcb4b4005802a015c1888259062a03b441b8005087608e40ab81d902921e5c01a843501825f7cc388757084d030600a80570622096418a843b03b220dc3628149006a556c41d865304f208e43d682e9000a10a43b88129053209ac16394ad03420bcc06080db86ae0dac8dd407b806200d433081173065005600280152d7201ec06d804904c60f5413e843b02ae054c07d42639cb220da07dc0490f3203ec16a80172b7d036e02b8005002a01ec06d806b1baa0abc15892c505420ae4938826321b10ac615982b1053643bc131927e855f499492582bf054e431c919826382aa0194adf879881b7001400a80db087504261319265218e0afc92540db859e0b5c03295bf1a6501ee02b807b05ee3262060cca51d3635741758bfe80f720dc02b84290faa275c21d4035888e036a00ac07b086a00d421d823904b22ff402b8005002a401c02490810dfa556ca0480fb018220dc12c98710e76109a00ac01500ae0bda03dc035002a2ff402b970d05ed005601a843b047209645fe84292046000c3298109086a10044ea894900f6005441d407b84b22ff4a3d844f0336556c37e827c806b015c1578e5f204600142148771025210ec21a8239000610044ea8653056a375403d814d1dda0bcc01a923d2496457416f9232806b10a401a928922d649c41b48680806b1dc419b88d3119e22dc46382fd006a00e43429280806b00d489742fda20200d61b4803485e74a3c954917124f20b7e19b8685119d0ad615a82631dda0a74954829b24f10a7614e98be856b497c92582bb0546431c7769232855f015c214843b2102054c03580030ca601ec142cdd504f7098c92f924b0576431a131c26321be0abc86c4263856a5bd203dcbfd0dfa0b3412d960680d701ac03d82ed060648ea03dd24905f248d2035c2fd06120bca00ac259002a09ea02bc05707f2015c21d84290c42000c41b87ad04720914131807b101a097400286e5088a0c1c0358ff9284e0b7c37c82850aee159439b83bd0ad9111621d8057101a2d849e7879680d710ec37280570852188400188370f5a08e4122807b101a00141838ff905be15dc2b2843508021be439b806b0ada0ebc22295531e791cde62c8c5118aa1cf462746f98df244c4181913a8df30c2c18092a48adb336c7b382eb1b1911161de8feb1a460bac6e54263888a111c01885650f1d01ee02b84290e6e194c41b807b04c615b43c98bfd0876000c0ab83072ea2218438987d68adb015c94e43d98e6a1dba131c05708521e5c9bd93cf02be058413186f880f7199c39b86532aa629e441b87ad07b201ec02b880d253a1e5c29485770876190c21480030cd6253c9ad83f3186230d42b68c2e8e6f20ec02b873687b301ec02b880d177e0f644178735106a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5512557c7e32c5d2a964e983a495274ca475d4a7b81e24ca253ac26b301a0d1cbb0809710e9294e1f78f94949f112c577408b837a022c0fa4a4b8caa50ca4fbc08f13ed27e60ea81392ab927debee802893e7112c97a49e38a92179c04186f308965d64a8384a493af539c1c049d58aaa57224e9c5e30dc25d724e7c40b023e0ed49b949b3831226ca4c3c42129d1241e7c287391f0111d60dd860b0fd611d4a0b978313be164c0b88a92824b1f8c32d9325036a049208fc5eb023d08be0df87f32f3210744838233045e261c08b80310e6d26f63af934a93131bcc25249658bce62da4aac46f0a5625524aec195286d06960d081a492934d6c39c492f8aaa55fa495c64728f24fd451a49078fe6107482048d38da25be49ce48cf87de3b12464c3f72a91231e27d85010c7522de18882b5062922b61889835062920362ca880c914b0fbc1fa8b7e90df5bc4091486187de2ada42ac3ef1d4920d6a2f854f039d20ce08b9472902b0fbc61c480d83122e9a3f8c3ef1ac1046eb77811b00511d8e384879a8e77102cc4d473784665a442e59697013e06fca0a98b5031e53a4be880290732044c0394681b0d20b5a20dc41b082d0a16411865b05091756ac983108b5f20ac08b87630ec208c4c3894c688370fbc75f44179d9e00160028cb283a3029443a409dae260c42002c00526423afc002975303a2015c5b9809d1dc2192420b8dc10a8e19bc1f9894d12a2354ca068923106e0fc43d68d7f2aa610d46e284010bde58146e3958f1b16106cab38d3c882f001420b9753101a3bca20bc1d100ae2dcc04e8ee10c92563c20b85470cde25345d6967d1d59105e20b800483a3001499081d0882f5d4c77941d19d7e35ac002975303a254cc77941d19dea001475f81d116e602747708d6b0a925d4c0e68ef31df2563c21a8ead080206d44de85ef1dee0fc4121d03b03950746b2e8005800a32ca03bc00d2b6500160028e9703a100163408ebf181602747708243000a2dcc06b81d12a8e01dc20b8da90b5e36e220bc077048600145b9809d1dc2035c0e89547082e175441197d52cb6104c45889af108e1d24299882f106e1e5c3c9856100622c2458b8fe48bab2dcc7708fe71fb216be2b0854301024524adc90ea882f21bc7744077848600145b9809d1dc207446b5864f0c9201dc40e883a8487302c0e8809d1dc21cec3f882430c0607f420b883326221f64a9b85d4882f554c2d74243882e3be40e8864f013a3ba4c3082430e6e3b62121d58f0cce535c3d68ef504863bdcbfe8eac8fe30274770873b16e6192440a81fd0fe2208c03b8833aaa60fc46bf4815813a3b8439d8b730c9220540fe87f0902b14c42658659104601dc6e197eb1b891fc66e394bb1fdd1cee32782452bae39dc88e873b0fe23f94bea8db88fe3208c32d864909961fc4b2d903130991fc66e18dc513c636a239dc64f223a091473b95d70e763f947f38fe31fa64cd473a473b848a193c73b95d71df222b4ac784350e92100476c96ab125624bc49188b11ffa3ab46e198591b891cde7708b7301ae020488d95b9217d1a060fd82011b2d185606b89b683a332cc75f8c0b1de6074410e83f12aa61cec6bf958f14ea53ba291c6272cc9106e1358df5062202fc07b800d007e21d20e8cebf12ca074404e8ee11de6106c291800516e64fcc4a6940d0c29148e00297430ad9106e0e8800508350bfe3478277281507466598c0b1de60bfc29182ff1dee027477083f314f238ec340843716e63bd41008a5902f2035ca2b895911122544491894d281a19042a28ef910461f744218ad91bc260343d690e7100607443bd8144886f08e421b4681906a53bc6b542ffa8ae25444a68bad2b1e5c6c21a8737080253bc5568d8a8437155c9aa90c905fd027675f809d0436016477a443390661fc21b8c8c90d490276659809d04360fcc81142438866362c53d8dc483d31d4c121409d813a522410d409daa9e3be4271868103d220541b8809d087608f442a8bdd169e309a42ac855169e06acacd8f6890ab362c42a8dc508222b9a04ecc591fd629e47b383bd0c5a54d451384110dca1bbc37889a90f5a3f5c710826b207e27cc04e8346902b21841b884371029218610d8371047a205677c8c0b082f35ac0d5959b1ded0dc6aa981e88437138c3408ef283d307a410d84e30d020dc420b864d034220dc41d94ad105a352c8cd44178c9a197c0d08603268e2abc0188e7f106e20eca5687c50c6618d4417919b04b24e24b1d94470a1660d4380881886e331647f688e71ecd086e27186811e7a3c2c7a08c1b0c9a54d43f18411135226b449188af1ffa35fc11e956f26de3cc4bb98f3e83d3138c340821b03d210ec122837083d3138c3408f3d1e82306c32681e92bae35fcbea8f3e8437086c21d437187e2347210dcb7306e2138c3408417042609243268815106e20ec31a882d0fae432428185290aaa086c77c481589c61a0420b8213049219345b98aaf2bee14a410d83f11a41086e209821b1dd1105e1f884168867316411e8bdc882f347411e8c7686e3138c3408f3d198e3d0460d83711afe105c11e843286e3104c0d58e712b360dc479f8aaf1e750b260df860b2b221faca0b903d102a22f41644855a9d6362a41ad5af1ad51a0628c8cb28c2f42244a68e530b6e16d4a6044758cca550c82494be84a3) (ReplayFast.packedGroup 6 0x106c2c385e90c8e02c414483cf03560fbc58b8bf3024a24e4b66892b1126226421687ad0f5e22e42248bad12fa535c53d95f51dce13b427284e711f21e243c6872d10521b9c3fd89771276144c3aa428987de233c21481d300be601460140b18336233c21481d300be601420d80b1081a2fcc2f488150fba15e43cb879b0e921b94bf2898b043352cc40140b18336233c0e9805f083602c40c183cf03560fbc58b8125125622543d688b908924d6ca6b8a7b120e551c52940b18162233c21481d300be601440a864f0af25c7c299883713de27b441782d88163066c467842903a6017cc02841b07ea2ffc1f780b117e62c4c2c58f0680bf0e4c0e98289081a233c3ee884103f6066c214821930a6246420d832d17e60fbc45c886100be1b3c75e87a103f6084c2128c031d7618140df80d70a9225747e680ff09163ae423289f28f43074c10c8289119e2464c7846cf8c8e17a43278a0b1d7a155426b892f0a06033407580f3089224d40bc8ddb04d6603419e83810f5a5abc1a296e70dca4eda02fc1d30336106c1f7805f1d49122e052934884330fbc76183ef03a60a2420688cf042610a41a38533103a580c4d688af313e086202fc587081a233c0fd83b7155e27447e189830e5a1e8402f43978c8e192477043478ac22442144c64f2e3e63b20e9c3470fe207740cd841b119e63ac09287ad0d9e0fbc1e781d30916210432783f50cbe3ae45408a7d0c020e5c75281c70f62156c144883c8f63210475e876b25dd074e0e98a17119e066c20d98eb079e0fbc36786ef2a161a9475e46cf87de122c76141d38916066c20d88cf0fba193cc758183079e0fbc09287ad03a62e3c377946f13ca542c4c68b890d4a4d6c9d48b8b146a18d45ee41d38336106c46798eb024a1eb41f783cf0306122c3ee93710102074cb148895113221c49ad8887132e28d4bd7844909263e0c99480cd1d0205121b3c6ef06cd122e24583ef0336106c3d89547185d122e1f794710336106c24586cf0f6352cc09246cfaa8e066c20d88cf0bd22c7c618982101ae150c3388561186652ccaf24671a6025adc8a4448b833601621a3c3ef31da0d1c0ee8d60868f0fbc0cd841b29ae1eb40928c02851318cc31a882f2b0a1d9cb654253868e6032092c64714c6233a02fcaaf17da1b3cb8789230fba17a4403880b024a1ec4153843f00be094c4618288872f233c0c183cf0c8e22941f785e90fba102c4e79669035e19c4449887113c224ac4d488df132e501c8228397101620843bd86c9054e122c49f4bf39f3a233a58bc8cf0bd2060cc504a6383060f3c452d3f70b86597a0cdc3ef07ea066c2d58e908ecb399475843678ea61e2c4bd8927281a59420cdc8cf31d60f3c62b83ef14c63584467864b0bf22184c6f817931d62c5c62b836707de26e42c6865f0336117475281c72b0a29fc20cd55b28f5066e62b8841162e2184c6f819b0faa1064452823b0eca4dda452c8cf31d62c5c62b83ef0fba0f3c45243678fba17dc1b3840b2a2a2fcc4d488711092265c3bd97ae98af218462b98ec962f0fbc20c8ec2914b2dbc9b88eb88b63135c628963a883357ec4678c5b085217e432595130b62518ca438419162e229220cc5f90c96518ca438419162f1f54a1890c929b5106621485f90c96544c2d89463290e106458b4a33ac8628ca58bd13f01ae0fbc58b44198bf2192cab480f7149a1062298c53127212fb620a9710943708cc5f647e58fd6286a2d3c5a7119d1eae3f287aa936b051c4da4a358c8e28d264dc00519e9313e2ff8c4e8ebf012cc0a44dd8aba13723adc957119d1d5e3ad87570ebe00c43544c99ad2a1d5c3ad925900624f9a338c1af0ce120062f9880093eb153c4fa4477905611da05ec5db0179260e4c188ce8b7b104c2de4bf9830a38d2512c53717f111ce1db8472921b28944868131211d323e32585f906320c4405f98b098bb4ecc2624a63919e17dc0fd961d081a1eb45318e508fdf17743f7961898b70f0cc554c59825a429262bc7d529ad0ade3a4934a83ef07dc15b4c5582f2637a22fc54d08bd2b1e2b48ac71cb5314e0dd96c898a319843fa947e958f136cb1384590ad20644b724a9d8faa60323ddcea11d891c16a1e87e70e0a1eec54e434b863a182c1a694ad069650b434880a11f822b1a54ec7e710566142408d55b0a651d96a2a85630aea15bc54e92eb0d1a1a3c3b247cba05e4ea412f955a863b182c3e781992b9a547c0f696b506391c162fe87cb0e0a204252ec57114b9313e0cb8460986b1f1c41b4c2784be53e23f1c44930b90e4e1f78b6e863b488440b42fd8816598a0bdd45712a251244a6940d11be17c43f1840b076a06bc17e89f7072e501c711839303b605ec18e4c1b9e860fc47c74095a056025260bc4071d7d2686aa190491341302e41593bc93ef0ed4a3045178bce14ac28b48cf95de233a090c1bb13ee06ec0904bf7afae14ca5f6c09f2d052f762aa962c8243257413596830236023caf38121062d2e96b67809496d7157426e977730e1275e4eb838296c707ec1008d9c96c31eb41c24b57832a09d41c04b538a7e53ca5a4c24d23d911162ee8713088a4cba580c54716012a865508b39815200a258bc3f51e2d2c4e1f78f2096133d1c1f88f9295df554c43044758376199430582332efa11d41048bf695cf568c7524ad987ee)) (q (ReplayFast.packedGroup 6 0x181c057451b8a9e146a159c5f90565037e05a812b01bd07ae0f581e30bc5187e30f8cb68fe31b4436c881885c30ba417047ef8d824e723d8c66513091e8636886c10e3d16be99b83a481cb16bc63440e380920144285400181c6000407240878056021a3adc5471df5119e24384668eab04a408e46f7825a4b320c6c891031919ee2a3867a8d9b1b3437b894711991d3636882cb2ad9037e35584ed01bd1c965928bb10102322a38cc4870af91b3e4818cfc8d9332ac6548403194d1ad665586ad9952101c65d461f99560cb4593461b9c5232ea30acb21187e020c5f445d58baa2f640418bcc8bab01fc57d45af964e041c65845a7a7262f22297cc7b18fa1bbc6384513969e337227ad3b90c75128eba98cb4891703249d3447785d220f49b4806a88e30a9491943918722274a227cfa108963eb21b7c60b0f8e2ddc1b78a6a888f27a439c4439984a3d84c028b84885b0ef46ba440b88162d340428b928817020403f8dfa87ef4dc42e19394850b1924297828487df3b4c3a98ecc872700ec767438f94ae5f9a1b3c55d0fde4d920f4c6ef0be6153c3ee81e90d4a11bc1b389170262128a15cc7dd0ea60e3c23782b8871f1f7432d86ef0d4a11bca8b42a180763b4a144c0cd2c01099601d8e92845700ec76a41db87624d72092c03b1809047e0bc93a31b5d00ee1fb803a80bf1fd4528403baa8a218409282650076017c1f7874c80bf047c3f8403b83b6017cc1c81db119e10a402f8265039a047c125803b035607ec43085f7079e60645f993df02f2106c54e828883b70e3c08fc8cf00be047c11581c704ca17dc1e781cd10c20e4c3ad89512892102c3f995b5083a0ea4150842d08720ca405485af07de02a46ed826b03b61754bd44439845611c2216c41d0852093c8f6440b872608ac150842d0eb62534a068265119e0f3c1f78ec7147241143bd8ec28543233c13283cf255108ae08f81c704ca233c43083930eb62544205892328a2122c3ee97af0dca10e41508401045608c40a8810f02921e543b6831485430994467875b12a2248c3ee97af0dca0f3c2fb970b07de253c9ad894d281a190c3b89603208a207441087490d9251ec3ca841b0aee060c51a8e89054210f424b8ac9127d10e613288cf07261d6c4a8892309161f74bd783ef10c2102ca28894f11422534a068643023e071c1e781cd00be10a4127822b0802169cb01861f103a51ec20d81832aba0a840668137057e37d45a5411f87de047a215c26b05a1102e132817b8f5a1f542eb841a823f2adc0bd85131d4a1d6c4a894491056099446789f72b0e047c0bc87ad08364ea422741259056099441b947b0f5a049420d417b956e144c752835504ca05ec763425384d6094a0edc075012e02340ed94e9034e56a2167c7e1076e202a132cad931d6102c132809f10c202a41c9875b129a2eb42239333119e2bbcb4082cf0b861f74a0096eb1d4a3b1c200847708550b3e20582cf088d099656c826500be10a4126840b088e0e4c3ad894d175a0b3c8f685c30871102e27a840b07260fbc415875b12a2248c4678ddb1d8639ac56187ad0a8a4ea475d44f5888e233c1c982650852109427a83cd1bb654cc6f244f587de516c96e440b8852232430a88612c4663ac0df82e909ea1fcc41597990816214227ac4470726190c13288cf0852109427a83cd1bca3ea46ed44f583f61d6c4a688cf07de29f454084f51d8d18561c9875b129a2eb4223933310a913d620692692fca28e440f896b25b50b3e43098eb07261d6c4a88923129e228446785ef04ca017c214826b1bea0c4406688db02f260341c087ad10061b9416782d7275e027c5a442dda9e20b72223c3ef04ca3582215c09f2f520a3413582d72ffe0c64a0597a30d1e063cc3a871888170f543ab438f80be35b2132d8eb091609941c942dba05e0b3c19c8283071d099646786431f521ad416d83cd076e09940548b6f14fe376c39b8ea484cb0b6c215826485b32be475c4265919e0b6c1db83cd0d6a1d6c4a88923129e247c4a6940d0c863ea42f787dd208a580c1fb861f0c3620746ed8ea51c62162c2d58ebf085e099476194090aa23aec06b932314b213d42cc877310050996135835504ca0c44a05825d0d420b6216dc6b5119e190c7d481bb05b6111c200840b01522dbc53f8ea5046650542c596e0888f0b6c467875b12a2248c2f7970b0f5a1f7440586e5129a50343218fa9208a580c1fb881f16de29f4540823312d6488a16dc8cf0eb6254449185ef2e161ad40dd84470b56305c3d7842d119e190c7d4875b129a50342f787dd12a2248c4058a8114fa1004b8587ad0d5a0fdca28823101fe185475d93a9103a20bc42196210d9225ac946937d05b5111e467875b12a2248c2f7970b0f5a1f7440586e512b224044a6940d0c863ea4822960307ee623440f8e311bb629f4540896b301a09ac22392048d6b233c3218fa9156d00d60188117006a288a132c7712556490ca0586b50e4a099216cc26b06320c4405f82d88b17063c1a294bc85b309ac16c8399051652ac1c0451380be3b02273c7ad2751122e1c998ed07de55dc3ad89511246233c2f78ea52966611216cc26b05b25ea2223c1e505ad0fd6522871a8727017c5a842d9888e4a2a144d87f16e9074ea1c938a833715c43ca40b181e262e202fc8cf0336074c32e81fb00be) (q (ReplayFast.packedGroup 6 0x139c37386ef0dd62b344a197031166138c06b96c51346161407b912089cf10f440288030fc21f7c55c8f5507a61144476447f8c8600ec4c18b0b17090c86134803b16920c821d3d57700e50c86c068e1884d3190c5c785ef00762d2408d86cb0cd6254c4be8951122e248c03987f9024a199c3908bab0b5620ac20d8321046209a43d68803100a1f84c428b85294237aa134d3a90b0a471c9858599041e4becb5b9146846306ec20e87f32b6a4f6c1d39583046218ac10582688643190c2f7803b0d9619ac4a8891712462e6c7d08e0512fe52842738fac84d31d24415878b064220f41bd8abe82372e3c5a48bdd024901ce5a4803b1da604945a48b8f0ff22f7432185ef00761b2c3358951122e248c5cf80732f560fcc719980d0f5a200c9f08a1112da3e92039c66716922e3c2f7812517ba00ec36586430cd625444918917173e0a644a7935b11420d5410081cd07160cf45b883f31c6609acc0687ad153a1f4c20d80d31892112408d858500e62bc4bc78ad08237498c97386bb12ce09a2039c58b0376502473f8655159618d4aad850301d603cc3fa828d00be160c014811b044e11fc0478072973f00ec5d588370f5a200c3ee8b9f1f4a52847034bdd8ff200ec11996970e42487c5d5d83f317a3e825d3c1bb046650542c5803503da0cf4a494b8f969200ec5c78ed4974b020cb6e4b938f1a1c9c4844b8faaa62e225c5c3f11e5e2b147844b8980762d244ad409d813a0c625c3d04d0249256e1f88e928bb319a42a586f331c116e611985b888eb06ec11994150cca176482484748613190c2a6830912b52dde39086091c112d46c1a883681fb03f4bfb945104512d363b992b8969763348c54b49a642049245dc147055e397c6ea4125843a049401d88ba824b08740924b2d809203da55bc85323850a0e141893494330fcc7484289851200122efc75d0eb203ea0e0c711313104960928264812b159450c85df0382025250cc117282a2e924cec03b13391be62a586ef16c90ea60e387f305fe0ea2328c5fd0b1a2adc37c8a190ca2174c9b18e0a964b5a944458384824b0874092817b106d2c869c58318962f02a4a5b4aef84e20e22144d35b114255741448a34958f151cbac498f8bde09ac09f898f00ea05e481f98690711286ea1f91c10e6a0c421cad4570be21f84ac387ad0729222e3d69862872b254449183bd11161b941ca43ef8ee20fba406c5951019179e2f3986693c7281c4f1421b8436502249ac3bd1269146e094851a8567192c159496b846e25aa4c6c00513191eae2d58c2c8cb320b43d54121943604820dbc659036d278e6278ac693430cac4f145d9837e268223ad54308e9086e503821a87f3281c1fc45d38bb2174a49dc7e929ed2426276890886eb0d541ba4937807624da187c7ad0faa24ea0e7d45712a2512448b8923129e4d6c4a685f10cae152c377946f039e123213acaef1f2d011e13a8389008e0c3a589d7d728112bee71f83f31d852be60bc93a31ec92bbe7a997011bf12b661958be69277175c00249258c12249224dc6ef0bca190cb75976f0b86126c2cc93e0891b161c0c18a35127612340ea4ac995a22b3ca5f441f9056107a562d5eb2a692b0e2fb83d1306d2ade078857110292abe63f803b1b4d025e04b8ac494ff54d4b028a7e9557369401d8c7894ff363ca998cdc94c706eca4d4a5787a25312529c6f10c5929462f28d92932f02a47fb48c5918a265a522d43517791be62b88796875310741d486f8824f084c0934a29857a0a8c8f04a2587764ba24fad67d1d6520062a780811246245ca24880113e9285e514800483b71f840ed4a119d623d543778f60883f107cadd4a0b8d1a39723b2cc7b0eca33a249bcaab07660edc6494925837e065404d81f28c3b24dc30e892493df27bc3928083177924562f3891493ef05e4a2c822c8c8b17d432249f398b242624f7c1cd00fe1c92322c645030a112ca34964e830317dc0c083c930311ffe3f581bf0749186620d8d1e820f11bc29b86590bee06ac083947d144a58343ff86188d9f1b3c67c49ed9f5e3e8c0cf8fbe93d33ec47d796051ee9019e033936c82ef063c0bb43718dde14d41b845eb8bd6060c0ea49e5807632a24f0c03b194927465c28df11699273e01d8cb293772b4c01d8a10931b368c01d8c76930b2e1c01d8b2a93072e4c01d8b2c92ef0dfc283496b8c0a5a0a4a3cc7b19d25f545e343ef87de3b5a20ac413082a333a436c54f0dde0204436946e927f5b646f849398be662920fbc1f72cb524d63f09578925f1d4c5e0411b838e5e6408d82288d5b00ec356492b807632ba48ac6451229246601d8c68922300ec65d413b826a04ec8454907827243e2481c03b197123562068c68919f00ec64048cd8a8a2e523fdc4870e3d1b7e0d585f12be10a5e70786df00ca235414b87fa866b0cd429f852d1f3523260a396d0901b2e9c40681851765230e0e096ce866b3e7c2958fb4860b1acc3bb8305025a26ec9cd83348e8f1b5cba74743990a5afa14bd53113860a5a341c7430d061d1a344c689167522e622c8baa914b3d141de8c1c8047008c3b64899890e161244acb71112300ec59342a1854232da443c06326e9218602197de90ab18acc3c4851903e20ea414c8c10faa5a22410c6292741207e3149646902b18acb5948079da200ec65a47fb9032) (ReplayFast.packedGroup 6 0x51246018183138a214c748422f80522f5c6bb8183156d0866aa9821884570fc459e4219830e06dea9998c8830f00a41f88d5c828f59745b7413f80523582092c5510a1902560ca8aee8117035c01d807b070a112c99189dd099a258203dc1892d4901ce0418988806b5f0422296a0805300ec5a48eb7169200ec0458219011600a45c785ef1692194c01a971f0c8600ec5c54035805200d45a48b8f01161994092807313c601ec22e865312ae253c48f88a10b1a182410081bb0c8600ecac2809501ae52d454583f102f20d9c2d487e31e4d025601d83f11e49022e0458029971e17bc5a48643007600a412f825915ba255c1f8894f154e4d6c4eb402997122e3c2f780730052255c4a88923012a20dc1ea87ad0f82040e3ab952d0fb2200c3728792812b051c5c74029971e17bc09280350c1200a40398201169206ec321803b0b162494abb8b7112ae253c4ac88a126b622241f98e3302063b2c06b8547296a05e4a01832300ea04fc07f8a8b012a2642081c64309c615a450385190206005c19184d52dc9040e5038ff50ad2281ca268a8e806b2e240148b49024a190c01d803504be09644e08acf0bda28ac4a7935b067a275c0cc8adc806b00d4045c5ab024900d65a48393006a01ec01d8b490c86294433683f31c66254448b8201011629640bc8ec9070a25fc3d6980d1bb9022e01d8b4901163b2a03dc03b169200a45b8403581162d2401d8a5100e604940dd8643006a19b44a7935b00f652cc4f64035969200a408195530069040e01d8b49170e3b52045d54f169200a40458103006a051e5a4803b1dae5604753410380e6049430583f881172d2401d8a510c8619b44a7935b09c6146403981030116135c2ab9355151e11249c496b130c61672045cb49005200ec045864315160494336894d281a08040dd8b7107e638cc76b88232c0610044a88917129a50342c3865710461f7447c88431d923b3428894d51bba09ac02f831905fe03343e5853b0f5a2af2081c073169200ec1cf8ed4812b1004c828ed6811723cc700407baed2267a01ac64300762e747d18fcb08be3d82014cb4900762a1c0398125046600d404a803118a600a201ac1250466298c014c12513be06dc0148b49072604941198073012a022c5a4803b1d9617bc321866700760cd4081402980e62d24092803b006a00a412f86950026096456e8acf08d201ec0c38ad302f24bf41c2407baa9e15c442a85b8805304940dd8233282a01cc03d8a0f028e06540c780292d8618acb8f414780e6049403d822b0466283c0dd9415292608241148147169501ee01a8125037608cca0a8073169216e43158639041201eca49822b032a261a115c125046607b201acb4900762a1c0458125045e2e9c0bc8b490726065401a858b0ff206ec119941500e6199c01d977d29d200a42e5840102265b0c31586370c722da40db883d0f5a3544498935b281a253c4f48335208d06de092807316920c4c929408b824a277c5a4803b1daa049411980731692022c0db8095006206ecbb585ff08ea0d2c11594e90e0a2d24210422b807608661f88aa6836f08cc01d831d1da9022e1f8808a830f2b3cb528ad28117022c5a4826481172d24092803b0432022c0c38fa31f7e5a947d741879592061cb528adf15ba52fa0c3cad515a652fa045c187024a06ec119941500e62d2418981b70c1622fca118e3d032a07d4045828f202608ac2dc82292ed21ef412c88ba845708cc0dd88bf0c16022c147803b0c5618e403d94bf04b20abc5244219969200ec0928233037605e4a118ed4836f2d241154187969200ec09284751da901ce01d8b4900e6256a081c66b129e4d6ca6c8e9280e72d2401d8ed3024a16ac20d807302f203f6a59897880e704940dd807330e62e3c5a4803b030e00ec5a48b8f0bde03f409281bb00e661cc081895712a2248c4e883f312a625f44ac8889129e4d6c9b080750b56106c24381b7105608643d693a91bba255c4ac888912a2248c2f7803b1be20cac5638f56843315442f78c4910061f846f58bef06562e4c0a241b792ae254449185ef00765eac10c4103824a06ec0399873171e2d2401d8103030f1bc46ee4103807604945a48b8f0ff201cc07e858b124a0c8c19e810312ae254c4be8951124606ecc3985ef046220dc3d688030fba3b5a08dc32b158d040e29485510a72040c1f28b97005204649a741038aa2233207ec12513be01ce0398179171e04940cc841b0c8617bc01d8b4901fa1b2ca4640fd824a040c5c787f9013e0b4c08d82330376061c13580fc830f2d24929411b845e00d439b4103824a00ec5a48b8f0ff22eac11994e080e72e3c2f782011692049433286430cce195c01d807302361b2c335894d129e2544450935b124609a419e85ab1056106c2c3818717362b945748fa115d60fcc0698e3304d660341c087ad1aa231240bf8449089e114432a8acb019a03ac07983211d6228c462087e10412200c55e8bf10c761ba429d8fb70992040c48e8825036d0c8620e87f30b165f820c3cb8f024a16ac20d858700e620ac13482990c8617bc01d8b4902361b2c33589511246253c9ad891f129a0d5410081cd0cca199c32b83a706421eb46a88c49030e11fc1f98e3304d60e045188c41003e004410484e711f2132431d86550b0a03dc107914889cf10f401d8825104e)))) (q (q (ReplayFast.packedGroup 6 0x19b44ac888912a2245c4a6940d0cae208c1be88f92c2a35a42648749111a3594bc7828f0f5a60346964297802a02da121c0291a8a0fcc6b0421983f656b474741cb9aee35d45628d84836f182c4b187eb157606fcb5381f3052e0e949c181ad803228fa00ac005002a0d540d681b70f4e06244bc8853259d06de1578004835b0014001801503120d5409481b6802b000c0028015035a533c20081cb03f617940d582192ac1072eaa981ca835b0054002802904860c8416985e512f21eb455d81ac8433086457e43218cce00a400181290ad9090e00a802904860b4c18ece912a663a8a169d04d0625090e002818303ae00560018129000a00a43338243039a060c00a424385a600a4121955317a50b4e01482d30627109c21a42d3800604a4002802905a607340c18667002b554c00a42d397a241346ae428f8106520211fd7292b5a3a92117cae71d8d08660c188a911562284a2489f883ff190ca9995a31845075e60995331805073e4a89449129e22844a68bad03f6060c0d595f516b255720dbc0290cce00520d6cea3030f5d5c747409984e20264340809482d756b47b84147ae02350a070c25f04b2275a00ac1a10492462a001c003002a03845b7965d086a1004a778c0281c300a402b8b3e810f08041f895ad16f900560018005002a021c21a84012b1e015c10095ad16d9021e001801500ae0a3a00ac0030052015c59d40038006001400a8087028e03840b581fb030e10d420095ad1e0e21dc7a84187ab1e000a0b5c0291b362cfc6bb8d9d0312076cae18d870a9605aa070c0292b1e10d420080e11aee2f5cb1b8d9c828f000c043882b002a001401494cf2fe210040a39039145e4eac9f68187167e5a145c141878f5a08fc39e933903d9051e00281a1045e03860fd80e0810f00540a3808681c353bcad68c22810f021c00a80032b1e07ec0029327129a2eb407097292b5903860ff8c22810f001400a8029264e2544a24800317ae060caa98d9d03ae563c6c340158006001400a8087264e25341f88bad2cfa499a043c0150006021c0028029012e03840ed8d7081c3563c6af409780523572043c0870006533cb2e8688810f005400180050052021c04b9327129a0fc45d6958f14ce53bc53940978342001401482312b1e025c0c19637085a470a04bcbd303b62f52043c82b04020014a6797f10802021ca7795ad07e23052043c82b2fe21f9c002802907e235d45e981830bae5344aa787ad1a5e35f49df96a51af500560018005002a021c0709327129a2eb404b40e1805259745a14087800a4c9c4a68bad010e025eb3e958f1d61021e0028029264e2544a248be10306563caa98eb103ae373a00ac003000a00540439327129a2eb4b3e958f2cba2db2043c0e1002900de3788a24802b00540029327129a2eb4b3e8003086a1004a778ad6802b554c00180290cce15b4ac78005005200540c19457061e25441f99449006e53440eb8d4114ea356201bc005030600a46c78d49066629d46984015ab1e00142f280290c862f8c5ea87e107e62f3caa78bdb2e465c044a88bcd1246025c1358253164a1eb45ec880301460e82001c0050432000c00a8ec510ee3a4200ac0031d8e000c76182190006061c7628037002a00142f2975716de20fc7524015800a4c9c4a68951122e253c9ad864316de1f74a068927047e3ae4bc786ef0a96134c22387ad184e08fc0548ebd1d7619542ac84d72afa484c284872106fe063c00a4037800a086400181871d8a0d540db8487264e25342f2975712a251244a7935b11422eb40fd8643180629f454081830bae06acafa86212aba28d43d781d5035a02d4043803710e6235c42d833f10d106de002800304323b143ee8c03039e3ae20c3c003027d05ae41f8d94800708640028003036e05ac01480b7030e36145a38dd10312076cae18d910a9620fc6d74187805235bc05b816b030e00a459d8029107e395c53f89a726b60b26a6c8d5c830f02dc01486431aca5e3c3d98d5c82d708042f286430cae061c9939533129a253c4a883f1136630847a48ab3156a2eb49ad94491e961a2c4e2833312f21674a7781ab2bea0f743fe803703aa12340b581ad016a5114b1e423180520fc46c14003800608c4b2e828faa662dea134c0291ae508c600180e1acba00a459d40b7805235c2001c0032a662dec0018005016e4c9c4a89449129e4d6c450894d175a54cc10085e50b0e190c32b818329de06acafa955d146a0c3c1f083dd02d60fcc0d68037016a10f422488f909ca475c43e885f160a29ec53840b7aa66304a001c2010432001401480031ba62f946e893270306253c19983f31142350c6ad8e0d2ab9000e10c80290c86199c0018b450492212a001c2311046080400285870052190c32b9327129a253c47c88a126b6000c5f0830f146a55741f9844909ca355c53d8db28007080432188230cae00142c39327129a23e44a7935b114200a401d8bd10bae0c3c51a955d07e6112435b803709ca02dc00180e114f621f46da93850fba073c22a42318052190c4258d7084330014aa98219046209a41478b911e4208fc429920a851f00142f29757051e08fc5bf8b83055f06248078aba851f0b2490588531e0d09a611882192aa600140148d77167e062411f82c90f4e25e4905835d23f908c610c9553000a0684117932712a2) (ReplayFast.packedGroup 6 0xc96319955b0db61ec2191d29f07c64a22190c64116cd0c763209904861f1a3c137940a861336647c88c370bee5ca4c6e42d999ba2f244738d2a84870b641218cd519be404463642d9905620e43d68ca71cca1f8463990e718f50b4e5e48bc7177e2edc5d785ef2e4653347304073986e30ec5eb85ef00e5090e73288e718fd08fe121823f07e2601a164cf971b3a30ec43c8f50856f190ca998c2b112e2be419942b39e9e36647f98c36855f0fc47a2429f97625f54633429b8fba1bc4405981b13162654a06942f06fa5c8c63a97b718e5080e2f7942f11365c8c101972f1a250a5e7e38971132a0ddcc454295852a21e463d8a5318f90a566948c7f1a56081c207893f2ac10a3e757840f1ad909dea1795c484eb30d40024269aa8e17e4a3182b3191d090e1f88f46847f0fc46c0422f87e23c3210cc3f1170107fe37a97d283af144c69541d3af9e074664c8836839f104c2088c6c835b329c65484111975069e0d681a7053e11c20d6c1a7218e0a6c86741a7a1b20a7c925416b95b2303a08eca47023904fe9e1976c824b389c0018c92824718fc91f411b803a288a081c5f1035643dcaf040fd86f2074c2d640f98d1e1a5c50d40e184ea3e5206ac0291cad025e45e9383035a07ca017c57101e200bc27b89cb0d5e0a54328826b0f36078422c971480e707fc61e400780522f5c6bb80071b0d0056a998ec48007000c002801500e6025c0398003000a1794321866d129e4d6cac78435024a1004a6c8218812f1794321866d129e4d6c4a6809729b23a8c8448e90812f1794321866d129a046c045cf4b07e23e5a039c003000a00542f286430cda253c9ad802905920352001c003012e00142f286430cda2544491894f26b601cc01488370f821eb41ea80e1086a040c2134003800a179432180030cda01ccac7808b01f2073c0eb80fd03f6190c2f2894f26b603840548ee7106e1224a4787ad1cfe3bc40bc83851c563b7c492832316d6137c55040fd8116563c7638073281218d400285e50c86000c336894f26b620dc3d68c490892123c070821b0116563c04b8951122e0fcc76f8ef11c8653547918b1281f3022cac782688117190c00285e5000619b44a78073012e247c4a6940d0ee204a401480fd03f642240918ebb0a8e035c244948f1d7a05e409f80f900ee602c17484350116100475c82b7210d04fe75d91490aba60745278eb88247502440e97292c0503f604b80291ac200142f286430cda2534a068684816f19b44a680b72112586c7a840b79b3a2b146c74097800a1794321866d129a2eb400a802916c6048c05b8097027e27d407e413f9caa05aa04bc01500522d8c04b807307aa00142f280031482374c6da883714b21eb43e0830f02f20e143ab8be31b5a54b43c987970c12178425d81f28247001400a958f1e0a02de2f286430cda253405b811ba1123b1204bc015005201cc5b18643000a1794001866d129e502431a865526b620dc3d68c490892142c06685030a524d14187894d0cae161c40e88f909c60d544ac8889025200ec091940522fe506c359872906061d144b7917111d654741ed407380e600142f286430cda253c9ad811b2b1e10d4200812529b2086400285e50c8619b44a7935b012e049621a84012b1e001400a802901aa2d8c07e95ad07e23c3a04bd4d9012d046e002801500e61794321866d129e4d6c01487bb29b2041618e8d5c81ab00a488f8d82813309ac19181d080e7000c00285e50c8619b44a7935b013207ec03989790d16167452c87ad019a112406a80cd1525035632180050bca19b44a68bad2a6659f406a8eab2a9e3ad206ad58f26523b9a039c0731d860014001809903f601cc07e8321002a035476340fdab1e08fa06ac17f02f21794321866d129e22840fd80d312b222244a88923129a249c5d683551082279cb0d822f1d8a3af40df87dd01aa38c407e8ddb301a61d416c40fd8aa205e42f286430cda254c4be89591112254448b892306562fbc07e87491d7222349b08b011d75035653e8a810aa20734321803b01aa0c940928145020a040403a885d26c223a475c830907a651b2039c0990c8600142f2866d129a2eb4a99967d00e63ac4ac78f0281fb17942a694a10dea2e92039c0990642000c2a880050bca190c336894d175a59f44a788a107e654cc0bc81fb01a625644448951122e0054039958f086a553c75984011d565bac24d81a71d5261cc9b08dd900ea046a039c13f02f200142f28643000619b44a9897d12b222244a889171246253c9ad80151e0a3ad40df80731dce03f46f2980d30ea1eb4ad08ede827f390cac78e2e81fb0cac4d08ac729923b7a039ce431e0a05e42f280e100e63794791980d30ea37d44eb84812fee03ac1a2808f154101ce2718a9f0aa217941958bef0de22bd439380731892528440186b30fbe1f6cb814073837e00bc05481790f5a16641c493a900e609dc319955b23723b7a04cc00501fa04fc0148d6f0642090c14b8003000a05e432185e5025200a414782af04d2563c33689511246357cb8087e11a5a09ac04c809c851f08041218003000a17942c380290c86553c14742af8006154410080050bca190c336895911122544491894d281a04a42c380290cce195c411837d0fba359c47c96151ad2035c26487492f8e03fc4db898f065634b2147cd730aa2)) (q (ReplayFast.packedGroup 6 0x1dc005843b2e36563caa796950fce092454d87a729f640f451781d30cb2034c00e85850b025f040a0802311590076b4a801d10564fb43f38a9b139205049b588ad06225f043a68ba321d64af4098917a81a7008400980f709ed01de21d8077047a002c069980328862dcc43187ad2ea604fc0b58b3f04562c8a0b5c2eb164d04fe58f8b1907e22c72069c43b00ee021e11e81fd062501de005843b00ee5d0ca218b732b1e09248268219000618fc069407780ee5c6c10e4077801601dc2278b4080ef10ec1248313001610d481d97450802021a005c43b001608f409f8d71001610d42008077027e05ac12a9753053a0a240ff883704d21eb400282eb19710a263278ec51e0232e49889089040e596c41185970b6a16fc4898883115222c477789af30c20a244238edd087a3b9214ed58f1e090956ba98c1082d72de409fc077001610ec11e864f2ea6563c21a8401027e07fc0b58255053a31a417987dd066a35bc6b08d652c0a4dc44d389a907924d6c4008d5d08ba0e4a144c55526760a2219ad34730c235bc6b08d671ad2080414242f380ee002c21d823d07f10a7621d80772b1e002cba9823d086a100409f81ff02d609542fb864f053a39c445488ab11624d6c49189af05e65f54b01881d10721eb422e970b07923a42179c00b086a100421d80772b1e5d4c11e813f03fe05ac12a829d1ce222aca2481ab0c9e0bcc7818edf010220041bc42f3887601dcac7800b047a10d42009753027e07fc0b58255053a193c9a398611e063b9ca5d8ef0853b32ecbea8ca884ab304c5e887dd0c9e0954601959b181e0cfc6034255a68e61846048969066a30e20ffc65f0a66551cbe78bf7061e20dc319882d04d61f5c2fc89b930de518c179881114661bf416a413f80ee002c21d823d2ea6563c09f816b03fe14ccaa38269106e20bc05780050f5a502c4a5807f04aa060c3a785d5216109566338c872faa325203fc07f310507fe0b5843b00ee563c0059753047a04fc32781ff1a5a3794bea8dda83ff01fc1e890df255202bcb9d98270656618470e917082d701dcac7800b086a199c5bd83f30d1104fe58d813f2a8e09a441b87ad17a22f9c6268c03182607fc603413f97ce05ac954813f258a1bc4607413fa0b6197cba787470e421fd414e83ad0c02492c09f90d884372f140d9cc37034b0fc460e4137834a0012005c0772e86002a080c5ff11825c1cbef969e81a72c8c59594191669002e09b800b1dfa01dcac78f05002a35c2005c1370876092403b837d08ea2dd400597cf1ada20dc3d687dd1d824224acd9661318a262c49885b71dd616ac401821b000a1b94771819f0f36157476d400b96ea563c3db843b04920ba46b687dd0cb607341c5842903f62a5c54a8ec11df64224be5959b104625a4b30898b113e25ec4d389ad0b6e16ec0d881b301fe040477588ef318a0d542d580050c8e034c49e800b10ba217c43384c911d2232c46e83971dc65f1c2a484cd0e9209545f783e907a60d04b8543979dd6138c9a78441072e3b6a23ac0772b1e10ec12481371dfe0df603b81bf2b1e000c4ab858d0ca616ac2ff894d281a5f3c21a883b106e100440e87d12c062dec1be924f1de202a4628955a88e30fc46b0437d9b0a0fc46cf413780ee563c65c8cb50bde0df421a883708021eb465d87dd1c9a200c37287930f361d24294813710910df665d8b2718d20df465b4235ae0e55a418c4099ab1e32ea03bc23500ee026421d823d1abd117e7b68b4919bd11763d687d5142d0b6e13595351352238c4118411144e55043d686e505b509de6318b49179501de03b821d936210d204cc43b0132087209bc277135901de11a80992e3620acaa7845d29ae1eb45e8845f1ae20ef4b0592a9026e04c489f917100ee602a22fc1af168a2c8c59f83bd2a220fc4002947b1679117621d971b0132092221ec0810a9e035cafc8144867f16dc37794b32fa508d61098313013210ec0fe96fc81330cfc04c843b046a10f21cbc7290e96153c6ff4099867e5d4c7578099067e5d4c77f8b4f1d81026619f97532e8a3abc32e81b508ba07ec19f843b046a5d4c1479599116222a49ad88ab124610d4aa78005072e0264b8f88370c4a1eb477e85870cc61f842f485c51006166c2cf846d0dca11240bc97650f26211442781ea8133117419f975308be3bf421d8005046a5d4c147954f03b63a7477d85e903f656644558923115222846f88ee3296a378c0bc980d01321eb4ad08eda88bf0cfcba98b7488bb128c19fc43b046a0c4c415845d08760cfc11a8c68867f10ec11a831310560cfc22ed74100050cfe19f8bad129a4c9c22ad745000911463ee87e11d69086659982191719113e59188370f8e000a222c5f714ad00de14c925d006d10f6ba98d6c885b1f742f78b650c225502209c35725310fe6ac78d7287e72dd45b797532faa2c6a1f2c67b07c90076a94801d10dd021e5938b7516de021c00243e58a363f6c2a18fe081f31a8407c43db833e222cb5243a7b10227cc098813722010e865e9932b1ae90e7e24582e6872709ac1c48381318e37d21c1c701230d036e06d97fb23850e061c4817107050df630b8ca886f317ac00243678f9e4f5440987e914d10d763f4860722cd0a3e1478ec08697104c654421d843a092219fcca72cfa32a219ec2ab23b90cd6618944f1865) (q (ReplayFast.packedGroup 6 0x554c003400980e632e2003c00700e6022c004408780e6001c04380030052190c04585ab27920264aa980b7059250642f88be28133000c9e485ab0052554c6e98f7118ca399c7cb408b8052000c005965d086a30d42008c1f29de360a043c08b2aa6021c039800b315e31f2043c087011601dc42080732aa6084c0eb82c88117002cc578077010e001c0454087800e002c043809901aa62bc63f40d580e65c6caa98c7c81333334b8d8c6a810f01cc04c8077010e554c6954087842610d4415840128f60014993894d175a05040434099800e01dc21a8401176a32fc7fe8bad129a5ef4666954f198901ce04c8643001601cc21b80d52e520384c828d6081c35ca406a809900ee54cc7a68c0281ab002c00380732b1e10dc04c800300ee04143ea8c2701c237445218be501aa350cbff8a9d296e039c6fa40e1ae520264039958f00ee04fa06ac6430666225c08f409981c202643ee80d500ee002c03984370bde03dc63d8c6f175e58144d489ad124650bc2229723053e487463940f781c2026406a8077001601cc21b85ef1e9a2ee45e397cb211226ac4a6892d2e462efc90e97b7053e2f0437885390ea65f4cb7d90470f5a5e04522800481c302640058073086e0d2c70b8c6e8133026403940d580ee002c0398437000e03545da8c6b2faa32fa06ad58f199901ce0988077028e03dc00180e101aa190c01487f90cce5d1cc82895100e62ab4a778d8681c300a408e8957129a2eb47b78029023a04fc60980e1072a3ad2070c02912ae254449186430bde1fe469c80e11be20ada07bc14700ee04c400598af01ee061c20a8f4d0405061e07b85ef0ff231b46378baf077a0a5416d829e81ef2f2c63f8cdf19da072407b414780ee04c4415947b0006001421a84012e364c9c4a68951175a021c5568c6d1ffa333a098c5ef000e051c32980770386073c01486430396255c0c3813112a1073e00381c300ee051c00585ef199a32fc65e8a03199228045da882314a654d420883bd314a320c4d68cc32e1250bcb918cc4838701dc0a38653000e5c6c21a882b080220e43d681c312ae25344a88bad12460e840fd94ef2b3230520e1ccbf197a31acbfe8bb4828f000c004411d8c86199c6e88d9117ca04740a34131afea30847888f4915b654542fd8f34811732f4635887917690026652800786aa04c4001802900ee022c0048007288608c46ce40098262022c03b80091082000c014953303860056a21801483870d5413382c8811704c4045802908e1001e1aa83f1000d022e0048077026254cc5d0400986aa04c4001807704ce5d1404583f1005230f40048d9e827f53bc609413186aa01dc09f8275186a0684005843b047218fc2f2866d156e25340c28bad0262021eac78087176d04fe65c800b027e10dc0e18077128e17bc0e187dd001604fc21b8077039e074c1e493d319c65f5463841d3975e2ee42d3986a839f17bc0e1800b027e10dc4208077039e0f24b1b8005089a074c63789f10536319cb84821918e5074e1a58f4c839f17bc0058437175e2ee4844894d2e462efc0788655062a0324c20413f8386210403b813f05b233aa09fc00b315e070c03b821d03a607fc0e7813e83a701dc0e187dd03a6080c0028e8d07922b84329824318de10547a6421d9d6229bc63d41ff843a0f247a6852f03fe31c210ecbb70b4e2ef41d881fe84075eec5d741d3a7c658dc1d88bb6838701dc00581d32b1e10dc5108d29143e2f2c6958c7f2c6e0f24002865315b6341c2fd8203132a070c64097091a2608663208e14838758dc00283c906aa0a5caf1844508021eb43ec96332c72070c1d141d383a6349c694971b0ec9074e03b86670016074cb8d95d304ee117c5108a1f1a56100467685f117ea238447288df26b650bc4c58dfd2e4661646f880051a26341cb848c9483a7074c65c80772a9e0864b1b845484330b4c5dc41d380ee002c5e58d2b19be074cb1b8e8d075e3a2c0028ae10ca617ec689951531a907fe2a5842c83a734a466f8c7f1a56341c0da8e8b0bde0ec437c946f0c1a19044c58d131cf65edc68d41c9839e337c2078c7e836f07ecb3a8e7082d7002c21d8245196905066348ffd1951021e0438bb8827f1054637413197722ebca0c8bca804f004401381710b5d04766e683951b21046ea61800a81ef17bc55688ab12a2628cacc409786720d141f497a33085021eb3e8bae80ef59740054059a95a51ac1a640318caa5f3cb034023b046016200ec6532c0d002e005801d0c06021c3f2864f2bee008cbe792570ac200c44084023801610d400e808710c61eb4a2197533006068430187eb103200143f2958f087608f4327865f00ee046c04b80db0046581c1ae83830dae02bc1d281c9023a0e9c5a8827b1bad025e12f839b13fe24ecb0340878876021c00e402393b228043a78a2c803b002c01187eb2886007421d97430492182c82681bf157603dc4b196a9036e495c04b8c852e4d03de0058abb0f72182c3f295312a8606fc82681cd2e86510c1c580770ff20ba4214811b01a6502407b858507ca04c497383d71d3a23a400188f107fd03de30581bf2a8654c43f280d315761ee4826973301ee20ea098c58507ca4b9c1ab836b25a260248e540f78c4a182c3f581bf0c46178ca98924d154a242cc0484ad26c1034e319862f1aaa556a011c21d003b) (ReplayFast.packedGroup 6 0x5692172d67900050b8e789800285b75ea4001422b8456000a16cd02f00050b4e174900685930ba494e42bf85d24dea15bc2e9270109b6136800285030ba414042b3861a000a079c0f3000503ae075800284d709ac001427d85d209f2157c319000509be137800281cf039c00140ed81da000a150d3a50ced03c60788002853f0a8465b800715f50a76bee8b3885371b5c58341cba7025d340e540d38e6a073a054c0a901a50076054801c852f02a4b034031815200c214ac0a906490a3e054973c851b02a4b9042898152177a141c0a9075109de05485ae84eb02a4408426981521062133c0a931f9099605485b0824302a4090425581520dfa07dc0a901f509260548c8c848702a4a23423f8152174a11ec0a9086508e60549870846302a499840bd815202f2117c0a92e1108ae05497a2843b02a499b421b815258ea10cc0a9098d080e054955a83ff02a4a1441db81524f9a0ebc0a92915074e0548990839f02a435441cb903e5e720e4c0a912ed070e092831905c506ce243871c8353182c40b402593fe13d200dc0250026008400d89cd10ca550c50e4147828e00ec4fd4147828e2a1a08fc25d04b213dc08f406b862201ac001414794ee097412c825f028e0da41ab9254834b18a4aea418781520974b47418184ca32920b5c8bd30121ea441e4105836a10242f28104828f001c58780028283124c872413f85ee0c5400140fd81fa4a2417c92c8826f342c33741319ef23dcc2258f74824b0c5c08fce5f000504763e683df0711000e22b811d2aa6325c01d8e330006047408f8029204632441b78266823f302c001411d992e408c01d959d1c65046e93882a921b104164cc94fc812f025c04c40fd85da0c0c94a40f79f5600ec68640f5900e00a465240e1807600a4ad88f2a81ab03a402fc4db151d009e4678ddc80131fd434c8697037e17fc2d5858d00121eac01383a500be35544af8b1500d5017e0df858d0bfe009c628865f1c2240546ea895f059a1bf4381809f16be160c83e40278fea1b841468391202d002632980090c5e20ea004c5ff0b1a06fc3fa8d550bc61b6c3c98697281616342ff81bf2b0a1fd42f184830dc235540038c510d3a1a6c34c85ab0ca6040402f83a505aa027c06a802701c2187cc0481bf0b1a17fc3fa85e309065614003869d0d36002432985a931e613f4b9e81750c7620ac212933b0052201a013c57f01d65cf427f80270b5103862c685ff037e1fd42f186db1aaa001c05b82a081ab17fc0df858d0dc21fd41d286990d2e16ac18a80c5ab2a0b9a05bc0b7256a4afc3ba92c0816f02dc3bf8779258d02de5a692b681334c1c3be87832629025e3bd8785261d00260df86530011022e34b8c5109c1021e18592c8801317fc0044077a3d60afc85c4073818a0b949b4863a806f56942b888d90f361c24b86401586f603f2005c2f500d500260cb987c800f002c02b80372aa601cc0058037087608e4b2e80090236001c03b97330436021c0048037001659741338005086a100408d800705d600543d6809880ef01cc05b8009006e002cb2e8267000a10d4200843b0472046c003954f0fce03d40d980151b0236346d88dab075e06bca4e4015830606a400a8e7080e700dcaa9800b087608e4004811b000e021c004803700e6510c002800b2cba001c08d821b086a10040d48e9c80e7002c21d82390012046c003807700e6021e6c083f11b3101deaa9803680e7002c01b8435080210ec11c965d0012046c0038267000a01cc0d281a92b3e37a41dc8f0c80e70acc6fb40378236001c77e80d500ee002c01b84372b1e01cc08d80070f6e021c045800b086e002408d800717be28ec6cc8a3d0402208cb0289a711de4d6c04b845d205d022e0458086812f09acbff8096810f00dcac7808681ab01dc0058037086e563c08d8007010e03547c78c5f2faa372206ac0070236002c01b843700ee563c04380d517d637dcbea8d3e81ab002c01b84370236001cac787b700ee1bc40458bdf1b3217dc1e8888e8117046c003807701150266078932927120c6201bc0090236001c0058077006e3dac6308f9101323fc4a9a8411135a22bc7388dcb1362574a04cc007023631847b5807300125c6c9e480991b960a3c0028ff3024902de005843b086a08e42134037800e046c01b807700163bfc04598af1ad9022ebf78c0c806f01dc03980090236001cb8d93c9051e001404c80370116372204cc0732792002c21d826b013221d40a98df481330064bb08a30806f0014b8d80371b1a30a45818dec806f00dc6f1408b98be2c0c71240878236001c77f40738236001c77e8077001601cc21b958f0012046c003823f0436366478e87b7030101ce004811b000e01cc1578f9080e701dc004811b000e002c043974504362c2403985f7077a306c0458f1d104654d452984110c5a62944d48de90dca3ccc4718283301d022e1de80090236001c00583f1315e0c22043c0770012046c003800b000a0684045821b00e6021c0c183bd0472460a045c0052e3610d4200809903b6022c6c640999e1a307445281368117076c0c08c28810f2d740438f0d1e8e30744528f771b01021e32381db17f230a2039c22f1e9d00567998f37129222a2004c16b000f01cc0058087086e001c00194431ae201cc04380070012005400140098006510c14e40078012))))) (q (q (q (ReplayFast.packedGroup 6 0x89405790e8816f08bc05b9547005a00ec6588cad1966020409640b78076008c657803b2a8e32b401685610a8607e421792bc80bb551c016803b0046070c2b080ef016e2f0c5df8bbd0896150c3389301019a017205bc1c30ac2551c016803b004602dc65783cf005a1584aa3803b195a07e62a192e6816f00ec21486191a2202dcc0e85148387070c01d89cf1766551c01d8023303a32bc016803b195a112c040812d2565070eaa3802d0076008c67f8d151a122f0468c844b0a8602041e7849d13525e14672405dad120492016c03b164e5b1c01d8023005a22442bc933b123208ec33f85cf2e5650540e190b700b9070eb4496b708c61a3c0e1405d84764842016c05d120600b42068213007615e499d89451786008c5df88410852551cc0e8bbd0896109497a405d920600b4109803b16322cac41182070b7a0fac594802300762cbc21485ab068e2dcc1ce8b30805b10a4bea89850fba1034bd9898b2f5e1b941e781ab112659c413180750852084c0e695132952196c01d85790f321d2482289a9135a22bc0fc8f5b2ac211b421f805d092208147438a0d005a3402096c517025a2452131c1ab081a5ecc9e84255860e0aba117c03b004632ba058c0b10edd072e07981ca827704a4087803b13dd02de05b8fa2821f102c30a4033806643ac09d810e84530f341e58bc883f306ac2fb96532ac1043e087909e83df00ec46a8cba839709b415740ef8ac21bb42e596172c42148431a8532806700cc07741c98f865fca0cdd33b034106460148c88827704ec58690ea831b00ec1d58cdc830333ec0148fc482772c3409d40d38da2034a0b4cf5d005233420b0c03b07860f045e4406780c2019a09ac94b10c207ca056c4870159044e24b849321b5043e09a812f212500ce099803281df40cc09e890681d317242ed81ee81c303845cc85491df503862a385451735037601d8cde81ab064459c40cb80762f2a05bc03b1a0902660038180812f0ff401d83fa80672c34819812b2265005642b803301320054017c03b0451005600a98af100d0056c57802919fa02dc00a80330caa62bc017825901960bac0e5809701de098a04bc02919820a7c52586cf19e6038429c8cfb315a5de44fb81a1221e472c8d482fb0ad60bbc04b8788819700cc04cc0f1027d0056c57802919fa02dc00a80f12812026441b40b79046338200ad8af0052554c67d80330caa00bc12c80b704e209cc0708559022e0c6c26b88332afa172c2ee80150196035200ac8330b96135ca1d85592afa096407480dd04aa00549c440e18bde33f414f86cf19e6585429c89ab135a24b4a1790470cd6326c307822f2f0233ba06ec6551581035614a8344816f195415b8c89158233f414f86cf19e6585429c89ab12fa0c7a04cc6350caa1f542859841271100ce32a98af005e04a4271809901e20bdc41b829f0ed65024064882d103e20bc410984120160b9c2b79389003e16543ea835101c2186c8a792d7239e00040b4803306c2063204cc65501b9025e04b897b281a026467b8d251a2e63946734099930250bc4bd8927208e348468a8d010ea619a43079780812f025c68b85351a05025e2a5853919fd01ce3c695db0685015eae88420809302dc04b8781013100de34b84d9043500be2b88037009203c40af805700920bb44608073005e4e22039c04901e20bb401b857102be1164185405785961e6a024c0370ae201240af88d910420bac15b947b00e5012612c857101aa00dc0248231021e054c089819b0d8e015c0b0820280af066c175954f0ae200dc02481132a5e13f4224825901aa08c40878153019a08cc011865500ae0d14a3d883d003229e49c487ad120a1c5462e890f03f2072401d802908364d7c62341c9839208a61f68ca88393334467e8bbb19f6296c670419b8ae200dc024811304b20354118810f02a6195428181a509b220f412c83090472058637e80b10335044e32a82b704fa0694536410f8ae200dc12c810f04520adc42a410f8ae20584074810e80930124021815e821f230c158407381464e2201bc655006e0cfc07884d92c4204fa01bc03700e600442b8827d0d821e6a039c57104b2044c12a810f167201442834037821e044c2b88259006e2ce402881c8806f15c401b87950d8201cc008828101e20b8a039c113021e09ac138825916720824332859300e609ac09f8149320100de08b8571069600dc13582bf027e0be4058954f0edd02c637e982e806f15c40f08571069600dc137811704b21dbc3cd823d281e089c058434b821e044c3998731068b19945308259167209540288504802b096458b801529790ba69fc8c48846b080c41e417d8c1606a40be967a83970ba40e5407385d201ca005c2e90015000e11a8002806300c4001403785d200da187c30f000503e607c8002851f0a3c00143418902000a19fca5d000500be0178002813b02740014337866e000a003c00700050ce65908002808f011c00142ff85fe000a19acdf500050cce589800285070a0c001432585d24002129c25300050c662158002816302c4001431796ae000a18aca9d0005099e133800282430484001431397ee000a188c8b700050c36456800284c70ba4131430b8f1e000a06ec2e901b90c261748b1085f30ba44da42f7af6e000a17ad80d00050bce174900885db1abc00142eb85d2) (ReplayFast.packedGroup 6 0x1c625434f800e33da17bc00717750b76003842485a3001c76542b7800e3b4213ac0071809095e0038d88849f001c6d1422f800e358a08cc007084503060038ed6805b00b42b0879a805b1584afb8023290e046411784df018200b412782cb165a00ca127c6c10e3e1e8436a8524818304643608259018209d2117c5610e1a148208cc561045a19f408c8149166e04fa08cc561045a19dc302867d0046001c1238119166e2cb409f422d8ac21e5a0e8c25b04b204c20b3c54306dd04c686082d1004d043e3038a8c81eb001c76640b1800e03d4aa980990162059c087824f06e9043e0038167016220dc3e3955301ea068404c802327de5e1caa3981d2af6043c0e8822d211a42ac856813109da0fc467841d183a208ba0b3c0b102cd08be01d805d079233b20b3c2552aa6051c41b98d9056e1c4c3cd87c507ae1f1c1a894110afa4e241ae40b1906e554c07a825501622184c538159005502c6aa9814707da07440b3871331b20bec058416784aa554c41b87c701ea06843e2809904fe00449c180da826b193c15f82e681eb03d430588370f72554c04c8255129604d41a780da81eb554c0a3871305f6092205ac0a107f1015611796090ee62552015d20b0056476c1b48098805700ac1b580988057001c0a3918b03422994526804d2caa2ce40b3817123fa095c1ab80f513c20b8417b8f2b155235e42f886430d1653bc36f810300560e341ee8055016a0b721fec2ad004d0aa615482bb24d90f5626083f88783189c31a883a86ef02941fc41d78e720ddc0cf416982d255cc26e83d503ad0e764de81688677240c2074321aade0fe2102c11909ae0a342c9863b006e0812167c17928050606135806a82d3001c19081fd1056102c1fc93c7059e302c329947b07fa03d402c83eb000e05a41ce818106761bbc96942cf83fa0f0441593c7064207f41fc8411059e1bbc14f42cf800e00ec3fc83fd07f217ccaa7981d260663e41678995285e106407b8d0f1a1619a220cc44b03b23472208c1fd032d0ff64158bfd30d90f8e94983e325a50c86415853306420f061fe819686435d141d880292aee553c1fc8d0b078214fc2088c9b19b21f841db88370f5a0c821e0c007076200a4abb954f08160f044dd8cd507d61f841db89e1106e0f543d687c116ce1d5c2948796882b08e441b441196c220da207c0071da9102e00389e51d6d0be600382f88813001c44a43fd93ca00ec1e48cb884fb09f4aec43fb8f5a50aa1fcd8e3000e3b221f9c26b05ad0fb62b282890f2d0fa6003824e86df060c1b74027800e009a0cbc007032d00fe01f804304a90e76003839c87cb001c39743dfa4fe125c93e41d1828e07421ebc2fb04850f4e0038ea687930facaa98098869f06fc0dc834e8783001c678802901ed0eee0de939e877306e40c781f28763001c40343af922210341098007053e0ebc21292ac875f10bc51c878125d90eb60038caa87570e141bb96a4868b282c1a280d483ff204c40c87e903fd0bce4cb82430351001e00380fd81fa0bcc043434b840650221a1c6ad0d7108a601d8228852b1a3434c834a8317106c323818a840b1a4c3b386d9052900b610281fd16e200ec0164191926e06041a18190875317fcb8e43a3890e402a169c2d30565070e35e81c286bf49141af9298874315243ad42f985f232021cecefb005233e21cbc793072e0a7a1cdc78323ed0e5e1ca9319262e1ddc96240158496005412740d38f361e5c3b180d2872b4c6c96487730f024b2a1c9c6990d220e0e10193a8863f0c7c5fe835085f70bec09f43018706076a043c301010d0e4664483bb19a10dee894837b229a1e048a541418282438c978849725ed05060a090e109324bca0a0c49502810e2e3df87d1039d0e1e4068cb286ff56fc20e81c703a5065e7688029195503560cb80d480031acc276874110fe00020b0c16119f60f245dd418d831a33ec1d88cd085370b1c14d437d88363362180c30106064532016c02d16690dee88092cd229500263e887bf0012073a1bcc7ad05e90dbe06b864912ca1ce4225861c86bb207ca0443518c9e180c1c18296869b10048e084048277096412e806a821f04ec0878b1b130600ec0428724844b1e8c112834b80121f5a18fc7eb063d0d1e2e685dd097e55d21a2c4832f3d0d0e1dd816883230644701433fa336026218fc60310310c6e12f830b8e6a01aa183c68f04bd0bee39a879285f332dc1948caa800b0014622803b17850bde4f08c1885df15142a88b2e85db0b241c0817114d60262175c92f17950b961c3919101310b8e04c938323350b261c4824588860262089c49902264b7a102c43b048a008c0039811027e08141648792840b0914011800730220954360813f023e0b8c33982bf04090b8e00382c90f2d0b864f08cc0810f021c89b42bf8d2e0a5a15bc75d0eb2076a158c3cb2aa909f61da9412813309f404c42818252604213eca19194909ceb4a94f50fe21d840ed42658c825e22131c5ed16a500de3478036811718c404540e58252039212fd3d900d506361e1818c845f14ac3434225828e080a069c25d01a50816170800683f3309c0a341c384be1e940e74121b16a0482096c66104c903be15386cc816f11dc17240af8c360a7a02ec03b176601743019547005a008c05b803b195a04a401d80810e7642dc65387eb2d4e)) (q (ReplayFast.packedGroup 6 0xf2413584bd067512fe2f88403076a0a7c25f827d086214a429c854511fe50bc336863d098303d4abf82a0897f0fac4f0802f00760cd417c44bd929a254446f8923126a553457144bb80760a7c2a8832d04fa100c65444b986ea11642d444b787f2285424d44b580ea113a259c4190a4104a6094933c815704a405544b182521c62257c1291131129e09484a6814f04a405344ad82521602204c1290b1d0936094824c87d304a41f442478252091a0b2c1650811058e0b18408891f123c204448d891a1022222c4450811028e0518408816b02d420440f181e21022255c571081112a62b7840886ff159420442f38ac610220a8c1510811055e0ab840882930524204427f8af210220a7c14f081105660ac840882ab0554204423b8476102208ac1150811045e08b840881cf039c20440ed81da10220a9c153081108ce119840882230444204414d829a1022089c11307a9096e12d837e843704ec10d4209858a09fa077c78101dd07e60fc82f280af082402b40378d4600da189c0fd06250c5607e831485b303f416c448781fa0bd2055c4870155129e243858288c7121c2314469890e11a2232c48708c9128e243872087f313141fc449d897a0fe224dc4bf07f112662a983f8892712c41fc449189660fe222cc45907f1123e2b583f8891b157c1fc448b89560fe2244c4a907f1120e25383f888fb1c541fc447b8e220fe2051c0a307f111ae38183f888bb1bec1fc445b88b60fe221bc70707f110a638783f888471bfc1fc441d895a0fe21fdc70b07f10fbe25b83f887bb12d41fc43a989760fe21d0c4af07f10e3625c83f8812302441fc409b81360fe21bac5fb07f10dae23e83f886af11ec1fc434d8c0e0fe219cc41d00763352199c35700762eda18fc37500762f02186c36b0076335a065c0cb06a1037606e8422861310a401d89fc824303f4090425381fa094a096c13b02590bbe07e8332857314d415c403181fa00c2176c03b045d0b8e1dc8b3885ab0fe43918408857f1744c1842898e2e0fe207cc0f904bd09ce1fc8575081109163ee846f0dde17cc3529657124620741fd422b863e600c0a3415f8ae60fe204fc09f081104e6c1295a08267182c139412f8ace0fe2095c12b212e04bc851412b826604e487e4101a2e6450409590e2815f5a2441b938b015e20a436382590e060072070c7830eea4a9a057c8370d8e5a2412c801d011a20a416a86dd072d02963ca829e80931e540244033806602860af8408813b02bc14f408d808a023404e86c72d124e2c92885ab014a040204ec08d008a20dcae780fd01420272046c04501c20a24046846b0d860684122408d81c24884046802704560afc0a98bfa857f038412a422b811a194c14480e10752562c00c8a6505c658ca046c0fd008a038404e8289028e038402280fd01460234ae7833905da08aa144c0452bf6527a070d38b01c2028c414883681c34e3cb44922126761e6c07083e9242d087e26083f9043e0a241f790d48513124c24c90d2843f130414483f881ef087c07b4289a56a435c24a92b084f3002c19d4223a62e43c424b930481ef088411181d281c3102407083a1007603dc177838c84cf1e6c14f42498a9a150c07b424180ea056a0c9c6df01fe07ec32181790326040ca5a807504ce10220e0c55b07f1049e1208408816306ac10981cd024e102451b8107079e0f7421b86de806b0d34003400b816220dc3e3800b03820fe4b5880350e26629c13c815508ed00d605887c9306a009c13d831b08b9002e00580b1106e1f241248655006a0c34c1a8027017e517413d40358492195441b87c9028e1c4cc6c879b051215f401a8308849320dc3e481470f8a0afc124830987d200aa005c8370f92002c18480868903020c37a94b3294d11fe135825e88f318241fc447794aa42fa23ad1f7242e1e1490f447185ae0426084802688bf1b54368852484af31b401d82568737485c1cd922488bb05543cb404980920a7a0a0c14107a9115e27583f888ab42948bc849722f90f7e1ef90ce87df4abc24b92b481eb32c401d80f4815f02bc01d83ee889f130c1fc436986d200ec68b444da68e0fe2178c56907f103be17886ab01dd056e0ad890d08110a760dd829c888b15dc1fc429d91860a721cfc633073d09c659c82711461110ea078a1303e5024e04983f88883504caec441988f20fe21fdc3fb1005104630083f887db5ba41fc40e181c210441f685510831044e08992e086df0dbc01d8c74850f0664a01427f80860a1c579868d07ce09fa1c6cd0f007610621a1cd1b00760e32150c92b05a108b632f82a0805b08b4016875904bd00b6327802c800f001c1a14015800e00520c8c007032105860038160831b001c0c64391800e0e421a6c007069910fe003899c85c3001c1704057800e015a21ec0071555038600380e081ef001c07b441f800e107a21dc007155d10e600386ce824f001c09343ef800e0fba21bc0071c3510d600386c88867001c35a442d800e10e2202c007080910ae00397aa87cf001c1f3424d800e0932214c007151110960038a848497001c1254247800e091a211c0071ec510860038fa6883b001c7ab4419800e3eb2208c0071f550fb60038b9487bb001c67943d7800e3eca1c6c0071f710dd60038c4286df001c6d0436b800e3d621b4c0071f690d5e0038c2486a3) (q (ReplayFast.packedGroup 6 0x1e413a41038052193c19d86e5085211ac13482350f5a062a04bc29f005208ec32780fd0276197c01d85490a7a0b4426080f501e61064ae4807f89d60884102407981fa00a4299807f105e11fc0134045807600a4abb80c1006a09d419d804500f2025ca9f407d825e070403e4097b03e104203cc33b0fba102c014864f01fa00ec13a85f704fa01ec14f86ef012e19e49bb8079031602143d6802701b3094c13580ed055d025e1008029007612a4179807d85a20a1407a4045807600a4abb80c10c9e00d413a85f700ea011413e807b053e0dc403c84d501e901ee13f82de80f300ec01485f9082e172c1b886ef1a9e03d4168811726d9011601480fd006a0114208840904d60c4a022d53f005100d60ee802980760adc0cb822f00520b4420595332a9e0302014c029007609d40cb822f056e138c01a85290a8e151429f852d016a0a7c23c80f50832126c1fc847b081e255c02284b72d1201ce0258254806b00ec014827501b200ec0cb822f03f60adc321866f129e228407e8035004e4d6c014827500f2026413583db08f20ddc03981790422033412a40798312536403d94b5067602d430585e50c86062403d89790b3a0a243d6844903521774227407384d6500c0f981bd10e901164a6803b08164224ba280c0806b042c0228075053200ec15b8643032e19bc4a7935b114208bc0fd8657005209d421283090206105c2f2807908f201f410889790b3a1eb422484e509da281440e879d021a0a7c01d8103082e25e4321866f129e4d6c2f2859d0d6e10fc01d8103082e03f41178355006a0cec3da903b1036030447b9533012d00d62f286430cde254c4be894d175a00ec11786f100e61e1c15d87490246170c01a96ea821b033423c84450016132412a80a109d2472421b8a13068e41d409f804d00da063c0c3407d8076190c337894d175a08bc0bc940307a659f420540798bca03f4321866f12a2245c4a7935b123e01f403c96a50896067c107817f09e64d4c27886b1099a133c42f896f11021cfc08686f32be217042f3410b8076065c06840458076065c02280d1849a0002022c0d121d600ec15b8197005209d40818417242e138c05a83e5008a5a9422584bc81a300ec15b8643005209d4068829f088a0dfc07a84a108960366081841681a300ec15b8643032e19bc4a88917129e22840148275045e040c068841711b617940bc810b07a6036457f84788217190c337894f1142236c0c480990bca00ecb809757067640ec06040d9a80605649f440d181a20364321866f12a625f44a7935b129a249c5d681fb0cae00ec2128309041e00040ac8103082e161c2f289790b3a5a94229844909ca13b423c848d11f203d43ce8b55021604ac0bd87872cfe1b94236844e82f71cb43a987510fed04ae1f08827042e5dbc0d88e132a55040e2d5843e805307341d880290496058c1d89457129e22840e68029049600ec07e813b045e53bc2008103082e001c21f84050fe64e3418a882b02f6064c9d482d0820707eca2b894f1142060caae80cd0c861b7c08180ff048104060958100856b15341b442a786ae0fe2151c40b05370fc41f583ac84db1e4c14f42098146059209ec4bf0c6a502201ec20907360a7c07e8001004e1d8c23e813d23b600f4912413da3ee485c165826d217e04f424a8165242203c4233403d827608241cd829f0002009c23e86fd01fa1d8c8fb921704c2095414d9211007a22d4468833124150a6e025801d08d1082623a826683e311f414f41638002009a077c72b01dd053e2f7803b079a32ec65987dd2a7a4c9a03bc0bf1be5000600089be8073063c0dc81f0800300040b180010dae0a649cb800102b601dc3af814f05320b4c360832523ee08243b891e7244a456c908872b00721acc9bc873e84130a6415a95530535058e36b82991c1d053e14c80010dae383cc4b40779522058a032c4ed0541010e1bf829e8003019400091f123d60b0485a804300ed01960328a2924060a9c8ef4065a3e20cf48f5404380022fec021829900ca029c05584792032377c0df820880ef00048f891eb058242d415591dd00ca0a64029899b000247c48f582c1216a0a6415591dd00ca014c024829f088a09fc37a827880032fec14c850b05460c0c15e82a70f0201dc8ef8065071a014c14f8049240e053c0aa84ab0e4e455488a938f2402000401d8304871b2fec14c82a3057a01dc02182a723be019480f9021014e02ac23c850d05320a8c15e82a723be383c03b42a38a162fec901842f05760a8c85e91e100ca0a4c02186dd1336012490d829f071a053c0aa84ab22b244649c78305241d0e3636e804900ca409c81480a701560e34286c6e1037e377a285d205057a4862282c419091a126a1f6c15f07d913f624e808d07f113de09783ec89eb10440978678856302144e3854b0de6254448b94492c1e0ac2275c4d709650116022846489cf4fbc0ac978684fb104413e44e180460a7a26fc4592ef1122644385e30156122226ec419091a149226ac2f30cf1134e25492ea899311141ea44c7888a0a7a143c5ff050d131630594028987049c2548af6897f03f40788a8e897b083c8a144bb8d8611a2201c41909390ed620c852484fb09cc33c41af93ca12ec01784bf01e2100c2f883eb13c20ed40d7803b053e0a84b9186410a8a09f498f82f900ea) (ReplayFast.packedGroup 6 0xe5a00cc837001201f42e485c70f4a195473f8059006e4e0c00c801f002201fc362802480ff000c170840b281203f43eb82250b420d74078812907d2019c85f407d81fa203c3e387c50c164e0c00c801108d20d74078812907d211da03dc6f30dea01e613c829e804b0b9c0354009906e000c011829f025e12a432f8655028e00942c685f9186a1f44205816b295a4e0c230901b003205d40b984f9006e34d4170833b001202a4377812921de019e04083eb05ed009609780250d8611a40089382804b19540128ba900b20d741159834804b197c32a804509b220bc01240458f4a03140354003800610fa020d7072ad2049201dd78702ae4fba016c12720ad000e07e80028053026c02040038052000c016844c8007000c0168067005100d61bb83f280070a7c001802d00f6009c195803b006a0cec3788045258a009c1d48b0704f5011614f807b004e00ec001832b005a01141d486d702364aa2022c07b004e0a7c01d803506761bc4a808002806b00a40018027065601140168411255200d41ab84230fd2270c3f886e2806b000c013832b008a00d4962953105820aac86c897524e100d60148045005a070420883a9006900ee14f8003007601e414f800300f6009c19592bc80f70a7c0228003004200a4016841106ee09ac16d84710dae10a403d807d039e072403f80c9006901fe04a87a5062d01f60228029005a104418580350832630a03dc02d008a0ddc14f80290822070401ac003006a00ec11782d101ea14c4558821480f3152416840678c9e0fb2016c02d00ce00ec03c802d31be00a203cc19904e900b601a803b045e554c19d85f3005200ec01680232a9e0a7c377883708161eb4be980c0805b554c19d8003005200ec03c802701060a841ac807b005a12041eb407b853e268420d407984d60c4c0144045808a019e00181cd00ce138c03d8079007600d4117807b0006019c06b8649005207ec0d5807d30aa05e49ac945e80fb000c01a81cd048e00a4325806700f6059c040807d00fe0a7c19d880111463154a5a407f805200ec016965507ad01f60018035005200ec1ac9655049d01ee0148003006a0734123806700fa00ec03d815f053e08bca5d80f480f700a40018035039a091c208807a80fb00b40e08a83053d01ee33f802880cf000c01a81cd048e00a401d806700f60cec0018029007601fc083807d053e00b4081407d80f60cec001807f020e00d40e68247005200ec2a7921701ea1554168407b8052000c01a81cd048e4fba033c32105a1000e03e802900f6049c001803b04ea00d4117833b0182033c20540038052000c1399786800703f4014800300ce1b943798085853e09fc3cd406780f6025c0018029024e00ec13a8035045e06ac03382d10a56043419d80850bea4ff4a8184171236615443894b8821b02142fa86f529c62b0a001c02704d6019c014807b024e00ec13a810d082e17e4325812304aa000c06680e7060e00ec1688649006a08bc09d826b0052119c80d8179162e0b340db828b0809048e0a98254821b025c01d806705a214ac014807b024e09d401a846f0306112c4aa810d0dca01d41f94067aa9e00a404b802300ce0a7c29a84a90a1e1dac04e9312821b00ec1178275035617d444e81d4821727acc6f4097805201ec093803b012e09d2081c023084103262088419096d025e03e802901ea0bcc014803b006a08bc060978706765f54205407f806a0bb203ec1fd005101ee014807b05e603d4014803b00fa01fc734827480ff01f4014807b04e611bc03f84cb04fe0a7c9f7833b0dde17cc29480350076024c21d83510c0a16ac20d85870bce3dec489842d085606d473d40938ea6091203ec02900f609cc03f827f053e0bcc294901d083617e49f2807c80ff00a403d84a9054101ee01d807f05a200a4327807b04fa0a7c2a09216811700b414f407f8052008c326829f09ea485c29a80f509ae12fa03ec0f509960a7c014803b018202749f78245067501e601d8275082e059c1684067889a00a2022c03b04e901060488b38806b00d4aa995fb0676010401d841b04ea0f4c1de94b31ce5008601080131be6047a020c029300600d401d8275008200a401d81790306637c20b40418816080401d80292aee0304411803504ea0cec022823b008219d4033829f00fa1f74014803b10da1bbc0f4807f01ea228cbaa94b505a1019e07e803b04ea00a4299807900ce057a020c029008a08ec32780fd006a042c020853307da019e417847f081101060858029008a08ec2058201007655dc0608823067600d414f806708220102033c7dd007609d4014886d0dde07a407a807f114652d4168963100ce04a203fc917289220d2020c10b0052011411d840b040200ecabb80c11046193c09d833b0cbe025c086804101161d24b0a89a7114252d4168963100fd022e19d803b005255dc06087dd01fa04ec0e389d5076a147c57684fd06b6022c0818b07055d01060149577008a025c14f810b0476102c100833b007603043ee882301fa00d413a813b038e197c07a809d0ed658d48e792e520ee269c02083d10bc6228401387f5296a09ac081809305a2127407b806b08b6032410d410d853e080401d80c1104603f4236835708325dfc07a809d0ed64bfcb1a979309a24c3c4d3860f121259aa085c029008a08ec19d803b006a)))) (q (q (ReplayFast.packedGroup 6 0xf34072415b8c6a056a0b0c63501861b1c028819908d2056e0978a8e8187030c31a815f0d8e014403e826b04b220dc4a583b903da07cc0de81bb051e09342478a8e81871954363805100fa09ac12c80c3017a056a061c15f0caa1b1c028807d04d6276c06181bd02b707cc4a593a881870f9c12c83b91672136c31d80c304160584126815a82c3123c050415f8d8e0144095412d81ee0932095c5ab08d104a61b582e280731b1c028807d00721b1c028807d04b22ce40de81f50052526c234412587d2000208dc24b0079043e23c8411049504360a38296816723d40594107864e019a081c15f053d03ee15490d481df4acc98186f72289000e001838681cb000c1c840e380060be2070c00305d5006e001801a81bf000c07240d78006037a06ac0030869033e00181ac818b000c21940b380060ffa054c003194d026e0018d14812f000c5d9409580063482047c003197502060018cb280d3000c63440458d820952012c0690ea9006620885f908d10026004801903c2002432a8147004a4ea411a882f034a1b1c12f40258012051c01280450a0e2a3c26c838b0976014412a4045804a00640118099001203f40788045009202043ac802b011e102c1f58196811f093490b40818012011402480fd01e6009432a80192e3e051c1c584bb26aa1dba022c1470d7a0d2a015c5370569009600c8147004a10dc1a54025803200243cd401980120094024883700320114035954f27990066004802500921b6c14f8019067600ac03688850caa282c22c84b90b461272022c009004a01240a3804500ff19542c48693046901160a386c5069500960018045053e00ac03682e100120204012846b0da2153c2098036804b000c1708045004a0a7c015806d010221ec07e826f0012276c0e580190caa051c1c1820300fe543c0d183c502de02cc5f8818d0ed200da040c04501fa0094137802b00320a7c00481470102153c235838300fe2ea2040c003004a0a7c015806d05c200640048147254205840c6836d25762ea414a807e804b000c02280fd03960a7c015806d05c20064004865504aa0204075854f016e414c1af9055248a1af43d2802506e6448c3eb8d550b4646c2036c00300d9020607e80eb0caa02dc35e8045028e11ac1a5407f8caa0e2c45c9624808b006407e8311302e011407582e6808b002428388c104a900de97180e130024a82015c009027900660049787003204f41f4803c80330a7c00c802b006e1f14a2c8009028e1d0c1e094590caa03f4547850301e60a3c23481b906ee5a2a01bc00305c20024bc380fd028e0e4c9d48523081620bc25f8997008a05f401b404580060fa490b855100fd00de0fc826f14d5006600c802b801203f40a39409106e20bc41081a50f8e1f140ed80f32e920e8c0d0810f048606e4022401980060b8400480fd028e5164a048837105e20840d287c5306a076c07580f3021e090c8cd802508d20112004c00301fa006441b87ad05c200dc013808100120acc01540818046023c00583c70675002604a8009000600dc01382e106760f1c14f88370f5a14a4c2f899312fa2fbc3a480810932128c1cb40818006553c20582e107d610e2004c009106e006432a87c7078a020204ac009106e03f424780f107460d72004c009067d023e01182f10956155c005807b067620141c7899512660da201bc03701fa095407586550032020673f9409065e0e7a01bc0fd00320acc1ae800305c2002401b80da80ff0fac1a74037906e1b142d283a3074200da03ec4790bfe11a200cc019106d019e00183ac80b34b0c1b1929a803301ac00c9835005723041ae401980d61b1400c814700b200ac033406d865a0eb2033c147281220bc180402b80fa019c301860b07d200aa033c06b00321b140a380588033000c00c883705c2002400185ff0bfa168c0b085f900fa0fa48fc83612305006641b80030caa01042c6801900d6002407e81470d8a5f7c3e3806705c201fc07584ff0b52035404781bd028e5024018862f01521b841a283970db201b203fc35d0746036a033c65500fa019c2d484ff027d01f607e80f1027d019e00180090caa01049d8840b033a05b417087c7003201f42c68067027e000c1708161003200240a3807e80cf000c01183e900ce42ca03fc40b067601ac36287ad053e1bbc03f865f118e02a41f1407f80060fa48f283f7065a0bda03ec0fd027e03c453281288033000c03580090caa006426f837508b212e4600894b0d8a00c4205846b00fa0b841bb82c512820c8c0b092e9251e03bc93c407d86ae11ac2274019906e00641a6814700d61b1402cca0b069500dea048147105e20b418087d6803301ac32a8147281220dc1e0882f105a1b1407187d706025f7a004c655003205ac25c8837270605cca04882f13fe195402c801905e212643d28147001200dc3f580fb008b0d5c9304037a81218bcaa78e7f0caa1f5c50586bd26ce0e5a004ce7f0caa502431789ff2a9e0064178829f0932123c41b800908f20d341f783e91416487c9b38394804b051c0b9821d06c9006673f8003003220dc004865501fa051ca048633105e05aca56938302e60b84012835d0b5203c401b800b1752011201bc29f094e314409681db03861b1419d86ef239a0dcc9324025a81220dc9c18173295a00640a386c3006202a43fa92610db6) (q (ReplayFast.packedGroup 6 0xae13682ff0e6a1db459b81cf01ce1b740508319098e0104013845504460f7c06b92cd2d39009616880c1063a0ec2011c47304ea0ef41e9401993a60aa200ac4110939002641b8009004603f409d8341011a03ac00a8019004a1b4c36886d70f920cec177826b1532009c01b827701c9009600c80fd0046023407586550276009405b86c10705009609580308033005432a813b001203f40118049004a01fc11c84d90616006428140258046012407e808d002a03c403680eb00120d041f3813b0db21b6c015978703fa0cecb8c888526da104401282a70176178a015c023009200ac07e80230caa002407884d70a06030c177402b802a553cb8c401581fa00240788015020e064c0134015807e03f4011808d09c2002c19d954f019a00241a08655027603c4177801504d6017c28181a5027a16ac05e96250a4608e43d68a990da61b5c03983a50056051201fc2670047065c01380f100461384033800b005302ac19d4023832e002401184990052554c0be4029832e009c01184990de603c408392c48047002401180f1021603f40cb8027020e04ec09284fb0a0203cc075818b005202cc094815f02960274965402988f2009c09688c90122122c0148063053a074c07b8593031e213402b402381e2065c0138023025e00fc0308555020e04940ce823701be45aa0cec10b024a140482b4125832e03c40ce8409004e008c092419d832e009c078812f0249065e07e8009032709ac177414580ce4e1c22883b1245225444ac89231112200cc228145092e0ba41be41098ee20422058c771016101de3b8807680ff1dc403f41918ee206ca0c6c771095d062e3b884a683131dc42bd41878ee212b20c1c771035d02763b8809c82ff1dc4891417d8ee2128a0bdc4c9053d05de13f829e8017002c14f417585060a7a0b9c771075d05be17d829e82d305a414f416d873a0a7a069c0d3053d038e3b880e280bb017414f41678ee21fba0b1c77107e905863ab829e82bf1dc4469415d83c20a7a0adc7712739055611e829e82971dc492e413da68a0a7a09ac759053d04c63cb829e825300243e4842307f60e0a059c00901e203f40118125008202cc14f81290de61bc423c844f067617743e481a8825303c407e810b0046049409d80f301d6010450484790252113a059c00906aa008c07e80f109c61dc4178808300f6435c876832701661a0a011c0f1004604bc14f808306564362096c3e5000104ae3e9800881570c9ca84403f807e02aa085c0fd00820d72084cd55036503c609e80fd0caa03c4020885081af4b14959913701ae4362074c0390496082401340d1876214e407a40b988f202d424d40b1960e128c36a80a78822126a046c08d0a0d01de12186d30e35018e03181bb014d01ce22e829e804b08c4012404f85460262020c041009e124c24880510211013e020849100a2124c16b404180a2010403b804b82ae0952020c051066e0144039810b01a2012c19d80b9009e0104028807708ce1b0c17284650b1a4bac12e837f04aa052c0aa8131275e086405885ff01d25aecac683bb167102c68f683b1045e02c413a410b80960cec14f86ef009e0104294805108920b243d694b112a20406bb883b081a30144035404b80a201ac05c804f00960044173868f28b211a2025c0d100960232068c04f00a203440e2809881a304041c4404f809e02e6028807701ce095203bc051066e01da027c04f00a2023427f8467017201aa046c05104a901060288041053e0cdc046807704aa01ac17980ed09a6055c06840418c9e008c864846708c6003c00985f9026a010203bc25500d6012c03b41018f9e12ea068c1312b26266a063c46b054d01460288009015d014600c80ae8073092c0004019802a00e43638051003204bc3764039802a008c363805104d611a401c8367094500e600a8023053e00e413580270de6031c195840912e5031e00a86c700a211a407884a90215005601c80c72a9e0052063c26b02c5030e135816300720fa203ec8170906178a02fc125004d00e612c80c302be1244048807d03ca063c01c828f00bd01f612c80510caa030c0af809107ba02d42488459018e1b1c03e826b07ce276c080828f009206e424480d1284604b411f40d18d8e014403e83e713b606e424487d9004e01d4130833b270e1e6c14f832b0de20344095858b01c90406061815f07ba02d424886550d8e014403e826b07ce276c12c81010a12205426c84db005205dc0dc83490912073c36c87908203096402886550186057c04880b50922116406380750d8e01f413583e713b6098408081bb0912056ca11824301ee1364410863a82b71f64013829f06560cec9c386f1025606443fa803082570b0c462880a820309ac061815f004e02d406380d0819f127c2d984a4818f1b1c028812b0899030e32a86c700a201f413580c30986056c06380cf025e0a9c1fc836b04d6009c14982ac819f009c363805108d2020c1438166818f008c02886c7018e11a4ae684a2818f1b1c028807d02c2130c01183e713b6096409780c716ee06f405e81b900be2ce2063c15d28060f9c0fe968b019e04641dc81bd017a04040638b3882c30144363819908d213da0adc0c30caa1b1c028807d02b613fc33b415b84d6030c01384c30d8e014403e81612806056c234808302cf573486f833b01cb) (ReplayFast.packedGroup 6 0x6e00f801b089d005eaa9814727de193c302865f03c620dc832893b0f8a0a5a005c097002e554c41b80170012051c00586e50c06193c3e29187052d006e40483570f921f1408640178012002c372833b005600640128053079e17dc0fe8411002e00bc2059645018a01e447d801b08da170407097b1008212d200dc343124e0274a9540198822070407b400b8816002401780530016009c1e4833b31ce025c1e781fd018a10c447e892316b620140bc837880170f24014400980a64aa402f802700121b9408183e9079a0cec1d9903d0fd602a2004c10307d2017c01383cd0676182c1df8099039a0ecc00d824d037619941d88035005e014c00c807503ca0024011811d20f607ac95a800b0839008e01a85dd0fd61f9c06e80d3017e25644a9888912fa050c01180ff0e920124292830c801301d4305803501d20024020848b0752547c05d895912a622244be8143004603fc3a496bd03fd006608183e900be009c1e6833b0c160efc04c81cd0766006c12681bb0cca0ec401a805303e60ee40ca81990176254c4be80230e920064074800900fa106414682bf07f65af403b85e28033009c33290d5010603542ee85d10031017e02f83b1006a014c95e40e7ab8a254449194b31009017e00480e90832040c126802f00820fa423c8377089e1b9402983b1006a06ec332805f067657144a9897d00461d2457680e7020b627404c40e784d6257407382548207014c8fb407d801200bc081405f8c160a241bb968b005e040c1fc83d50bba174402f807c820703a4020841908ad03de20c80e08017042400540b18162002a03bc077001503ce122800a81e3064400540098012063400540ef801600240c440eb8272002a074c00b0012061a073c0091be5008600480208127024c00540e58562002a071c1830015027604e800a81c3002427e40db82fe002a06bc17d0015035600484b6815f002405740c980120322069c00906710346068800a819b05cc005405580aa002a061c0e300150306070800a817f099400540bd820a002a05dc009026d02de2ec800a8167111c00540ab83ee002a052c1670015028649c800a81230ae4005408d82c6002a045c2fd0015021eb71800a810b056c005407f8d4a002a03cc613001501ce277800a80e3271c005406f94be002a036c8a7001501aec6b800a80cb62540054063ab42002a030d2d90015017e004886a80bb5c6400540578de2002a029c32d0015012e194800a80931d4c00540458a82002a01ec545001500d62a8800a80631bcc005402b8dde002a011c78b0015007e5fe8423052d005e00585490049002e033800b003e023c1d88023002e08dc02e840b2bf6639a00bc01700160ec4045801f03de037c04482dd22e9008e00482a101fa595401e8041010239b4081400b80460cec333800a8047002400b80230542151cae5840a8047023c00fc0670816639c00481fd00ae102c09d804b00ce00c400b82ff02aa089c0b6802b02c2007c02483a7072e12c41d4401f801200d402b840b0046005c00f8323017e0c5c6f94035801200c4025813b03fa015c17f8155044e05b40ba8053008a0cec0118067002e041c01382a1015200d42a383b709624b9a00fc017003e00c402b840b02ea019c0158352803f002400f80111be5015e00480170502021a025c1fd00f200c4128800903fa005c0258057049212c490b405781aa07f407e97452e3e4e1c31e83b10816008c03380170cda25641f589010132623401a80268097012c205405383fa0ec2025c067006204ec0b498e68047011419d8023006207f400b83e904a101160fe800a804707f400b83e90046482a01ac1f1006900c620581fd0012005c12680fd0002009c1878021083e00c40b040438bde01d405a809f03b214fc0138951079a1bd448b946716c9005e033801731e900de05a80e8804b00241504017881603f40338025002e00dc0138043008a014c0a9804a80a70fac04c955306760f349549279054a437a025c159281e012641b815d026204fc39a8238808b048c0d3404384b2047c0a981a6806f00c41f58099030209ac02580d28063019c015c69f0d4e1a641f584150131009600b86d70062009401584c702ee011400587fa804b005c36b8031052601c400682911c1e4e5c0138157006e002c012804306ea126c028827a804b002419d8027002e1b9450a80430172092c10680c5004a053c1d8404397fa1fea01bc00902ae005c36b8031052601bc038800d0522383c99d8a15014e00dc3f58603045900de36b87fb02621b0418d4031802e0b1c18d825502ae04c2015c6d700564e5c70780a080570b1c1574017802e048c00b80370d3e097a00bc02b0d32005c133804302ae04fc1ec8396804b0024012402b809200ac0184017810a099c0048051009205ec12c804302ae0544015816f08aa1a4434c859110621fb41cb8223027e055417380d7002e003c242805307be0dec03280ee80a7198c0298921232a096c13585e3049602640f380da80930564133402b84b205640ab813f005600fe14d8098806f012c018c1d100ce639c17f803102c20292018c009006e00c417f80c5007e073c024806b0e9204d4028817b02820b7415080f5047614741d8403f8d2e012423f86dd07f900de0188153027d00c617f802b02b200c439a815d039d00c601581590149))) (q (ReplayFast.packedGroup 6 0x214bbc80270006003407e800b0f92036200ac40b0762008c4a6940d002a027400d808e802b005c002800d002a0cec017882b278e092c9054017800a0ec404180a8802b003407e96951816533c200804f0f92005417a82532ec61db40234015800a009c06180350762007403e400f81fa0cd2006c1cd000b025c002800d0016193c016400d8816003c006800b0466005408b8e7f1349005600f800b0466005a006c00f003e005400b80fd002a003c21e807112a200040208021131a194c2d585ff2ef20264006833a804301c44a88917003e00ec01e81790042009c03d9877019d008601e81790016027c0f6401581fa003c21e807112a2002c00a898d007a012c02f81790f5a0dbc00081510042009c17a803e804301c44a88917006e008403d80b700de1d2423683c10a4d003e034800b08f208cc0144007891a0002002c0050062025c1d880fd01a2002c01b80070676009402d807901ea04ec05497450102017c23c8033280605e4a938aa30f5a026416c826b001e0b6a019c02700a6102a003c0d10066008c4a68213011e001c04e90868067008c4a68927006e533cb4a84010e92102c07a82072ede0132018c005012e03f40008041006600e419d977907620204000800b091a00f402581790f5a00c4013848700ee0262018c00b0002123401e8179007601c44a889170a5200c403680cf00ea1314054403980f20ec2019c00b0002123401c85cd0c1617fc19d8033004e0ec4038894f12a24d6c48b808100d6012c02c81e70f5a121c04c403390560004294800b091a0084019804500a21d2442c840100ba0ec2022c0010a52002c2468981285e040201cc039067640ec0a381328073002c000848d076200dc01280392e8a0204167803c8073002c02d80a8800b002c01c86050086001201cc06703fa002c04382f3000a049c00980f50122023a002c067003e07f406580c1063e00e4030804501e60ccc494833b3006510c9ad809900e60012043c01f03fa002c32780010cf25e1c093833b01960c7c01c809280cf002c327827d024e025a021c2f300010096012804300cd021607280668107038c033407d8882019a03cc0cd00cd01de1d5802480e7075c012405580aa0092037c263004901b605e806680d702cc012406580ce19140124063804a022c033405b80b6019a030c0870049017e039802480bb5a6c033405980de0092029c06d00cd01460358066809b59fc012404b870a0092024d7af00cd01160308024807b5a94012403b8896009201cc4cb004900de3208024806b0f2c0334033879a019a017c3cf00cd00860258066803f0114012401d807a009200cc40700cd002620680668003019c0048000800700941d8808100065a92000c025006e000200ac067005e194c2ff85ab0132003419d97790f8e5164028816b14d500360128067008a0f0c032400180020f0425940018002045c034400180ce002c0068015005e03b400e80350002193c208801904fa054c0a4801f08be0232000c015003a00d420c8027001a002c109803908f202e400080e10d7e052404284dc803b00940338015004e012c005800d005e03b41099787007200cc3058419016a02e407080d50d7e108c00e4015804a00840228015001a002c01d833b242e049c024808f00ce0cec015840d0fba624c04b4049804a03ac99d80808043005420886ec802b003400582130092106405180fd01da046c23c80b9002a008406386bf003b16ac0a3801c8093009401bc067008a012495e4033808a4af2006c255015e0094005821300ba00940338037001600bc019901b2f0e049c19d800d006a09ac04c806f000a5ed40fe8094806b009c06b8034801b1064053800d029a028c05284dc8067002c109824b0066106405c4033804a0114109824b006e002c0198035004e027c03b90ea806b00940338045009600c495a40338426092c00586c10066053404f845f01e100ce01280450426092c0058033009a009c06b80c3098a00d2026c067005e09ac0824037804a019c08f800b04261984026802f00be00dc0228063049607940ef81e721d600cc08881151672164c0b8818f00b209bc03b82c71aaa036c09987ff03de0464029407780ce087c217811280b30264013894b0886030c018805880c7019c01b805f005e002cbc38127067600ac031819b04d6009c05880c304524a8a031c02500ce5e1c19d802b008a018c16592b5085e4b82031c04d129602b4a2a9760806f017c0058213021e1414201814d006e028c36084dd09ce021202fc0250016084c02ec165242e011401b84110cfd014e01292f125f213b48a04049885e4b9a01ac14d02a2387c07d92a0805302d4b414023817e0092010c47906ee0fe4020844e80372104062879e802f03bc90b401588f20352009d3ef0675004641180a0801f0e6407c400d8832070400a400b80ce0026082800903fa00bc00b826b001616ac0049553001a014c007896b05ae0b3436b801b003e0c1c06d400f8016005c1bb8021005e09ac0048605001e1eb417a838103ca47b409082dc801f002caa9833b0b5600940318080801b005c0058009020a0044009800f001a18144ae8195037e09c200fc1c10191006e04e805d01be02248b44017802e00a401340178012009c005802f2aa65e1c04c8041077e554c0a3864f0c0a005c00d808321bd) (q (ReplayFast.packedGroup 3 0x1bb2001c0030002002c1394005800610440004003801a000c0028007001e00ac3ee80491316248c03f836f00125eca007c0fd001a00140018001000e0cecbc380412ef2003c4c6836f00aa061403180993006095a007c0fd001a0014000800306765e1c0209779000e2104004800f0136019401d809925ea600c213400f800a001c055840a800f001c047400d8016010c000400783fa0002001c00103fa023c001800b0002001411d8013005e0b5420580190021000e3278001800a0ec400e840b0016000419d802f05360264001802700ae039a001d20b25ce055c007400181fa0034002800b0762005400080070082) (ReplayFast.packedGroup 0 0x18001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36117 : (runProg 6 (evenMask 217) (s36117,get4 s36117 0) p36117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h87 h88 h92 h93 h118 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36117 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3067,(R (R Z6028 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u45 Z628 45),(R Z4138 u78 78),(R (R Z7355 u16 16) u92 92),(R u45 Z628 45)⟩,⟨Z1572,(R (R Z4967 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u107 Z2273 107),Z5376,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z159,Z3385,Z6680,Z159⟩,⟨Z934,(R (R (R Z4379 u23 23) u87 87) u93 93),(R (R (R Z7563 u64 64) u118 118) u128 128),Z934⟩,⟨(R u107 Z1828 107),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2490 49),Z5498,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z302,Z3619,(R (R Z6900 u64 64) u128 128),Z302⟩,⟨(R u30 Z1109 30),Z4626,(R (R Z7822 u64 64) u128 128),(R u30 Z1109 30)⟩,⟨Z1984,(R Z5159 u78 78),Z1984,Z1984⟩,⟨Z2663,(R (R Z5581 u23 23) u87 87),Z2663,Z2663⟩⟩,⟨⟨Z471,Z3831,(R Z7177 u16 16),Z471⟩,⟨(R (R Z1354 u92 92) u94 94),Z4833,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2099,Z5242,Z2099,Z2099⟩,⟨Z2853,(R Z5724 u93 93),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z3119 45),(R (R Z6256 u16 16) u92 92),(R u65 Z29 65)⟩,⟨Z752,(R Z4188 u78 78),(R (R Z7392 u16 16) u118 118),Z752⟩,⟨(R (R Z1620 u87 87) u93 93),Z4990,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 Z2312 45),Z5403,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z185,Z3452,(R Z6738 u92 92),Z185⟩,⟨Z993,(R (R Z4418 u23 23) u87 87),(R (R Z7646 u88 88) u92 92),Z993⟩,⟨Z1861,(R Z5096 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2516 113),(R (R Z5518 u23 23) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3671,Z6940,(R Z349 u87 87)⟩,⟨Z1215,Z4741,Z1215,Z1215⟩,⟨Z2044,(R Z5182 u78 78),Z2044,Z2044⟩,⟨Z2679,(R Z5607 u93 93),Z2679,Z2679⟩⟩,⟨⟨(R Z508 u78 78),Z3875,(R Z7211 u118 118),(R Z508 u78 78)⟩,⟨Z1404,Z4868,Z1404,Z1404⟩,⟨Z2195,Z5270,Z2195,Z2195⟩,⟨(R u49 Z2911 49),Z5757,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3211,(R (R Z6348 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z821,Z4242,(R (R Z7424 u88 88) u92 92),Z821⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5013,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2331 45),(R (R Z5428 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,Z6779,(R u65 Z227 65)⟩,⟨Z1009,Z4492,(R Z7679 u88 88),Z1009⟩,⟨Z1886,(R Z5117 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2552 113),(R (R (R Z5537 u23 23) u87 87) u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3724,Z7010,(R Z377 u16 16)⟩,⟨Z1278,Z4779,Z1278,Z1278⟩,⟨Z2061,Z5205,Z2061,Z2061⟩,⟨Z2757,Z5642,Z2757,Z2757⟩⟩,⟨⟨(R u107 Z551 107),Z4010,(R Z7255 u92 92),(R u107 Z551 107)⟩,⟨Z1425,(R Z4914 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2223 43),Z5298,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2979 126),Z5778,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,(R Z6549 u92 92),(R u65 Z115 65)⟩,⟨Z883,Z4336,Z7468,Z883⟩,⟨Z1775,Z5048,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5461 u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z270,Z3574,Z6856,Z270⟩,⟨(R (R Z1090 u87 87) u93 93),Z4570,(R Z7754 u92 92),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1939,(R (R Z5138 u78 78) u93 93),Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R (R Z5560 u23 23) u87 87),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3771,(R Z7085 u92 92),(R Z403 u88 88)⟩,⟨(R u30 Z1313 30),Z4806,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2083,(R (R (R Z5224 u23 23) u87 87) u93 93),Z2083,Z2083⟩,⟨Z2827,Z5669,Z2827,Z2827⟩⟩,⟨⟨Z593,Z4088,(R Z7315 u16 16),Z593⟩,⟨(R u30 Z1470 30),Z4933,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2240 107),(R (R Z5334 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),Z5828,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3076,(R Z6108 u16 16),(R u1 Z13 1)⟩,⟨(R u109 Z657 109),(R Z4150 u78 78),(R (R Z7360 u16 16) u92 92),(R u109 Z657 109)⟩,⟨Z1578,(R (R Z4972 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u107 Z2277 107),Z5382,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z165,Z3399,(R (R Z6708 u64 64) u128 128),Z165⟩,⟨(R Z959 u23 23),(R (R Z4383 u23 23) u87 87),(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z959 u23 23)⟩,⟨Z1838,(R Z5078 u78 78),Z1838,Z1838⟩,⟨(R u49 Z2503 49),Z5503,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z315,Z3635,Z6906,Z315⟩,⟨(R u30 Z1113 30),Z4650,Z7834,(R u30 Z1113 30)⟩,⟨(R Z1993 u118 118),(R Z5165 u78 78),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2667,Z5588,Z2667,Z2667⟩⟩,⟨⟨Z478,Z3854,(R Z7186 u16 16),Z478⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4851 u93 93),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5248,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2864 u64 64),(R Z5738 u93 93),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3127 u62 62),(R Z6276 u16 16),(R u65 Z34 65)⟩,⟨Z772,Z4196,(R (R (R Z7397 u16 16) u64 64) u128 128),Z772⟩,⟨Z1625,Z4997,Z1625,Z1625⟩,⟨(R u109 Z2316 109),Z5411,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z189,Z3462,(R Z6754 u92 92),Z189⟩,⟨Z997,Z4431,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z997⟩,⟨Z1867,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z1867,Z1867⟩,⟨(R u113 Z2521 113),(R (R Z5523 u23 23) u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,Z3682,(R (R Z6958 u64 64) u128 128),Z353⟩,⟨Z1219,(R Z4755 u78 78),Z1219,Z1219⟩,⟨Z2049,(R Z5189 u78 78),Z2049,Z2049⟩,⟨(R u49 Z2687 49),Z5611,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3883,(R (R Z7226 u64 64) u128 128),(R u43 Z516 43)⟩,⟨Z1412,Z4876,Z1412,Z1412⟩,⟨Z2203,Z5279,Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z5762,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3236 u64 64),(R (R Z6400 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z825 u78 78),Z4274,(R (R Z7430 u88 88) u118 118),(R Z825 u78 78)⟩,⟨Z1731,Z5017,Z1731,Z1731⟩,⟨(R u45 Z2338 45),Z5440,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3519,(R Z6794 u88 88),(R u65 Z239 65)⟩,⟨Z1025,(R Z4517 u93 93),(R (R (R (R Z7684 u64 64) u88 88) u118 118) u128 128),Z1025⟩,⟨Z1890,(R Z5123 u78 78),Z1890,Z1890⟩,⟨(R u49 Z2576 49),(R (R Z5542 u23 23) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z381,Z3741,(R (R Z7026 u64 64) u128 128),Z381⟩,⟨Z1290,(R (R Z4785 u23 23) u87 87),Z1290,Z1290⟩,⟨Z2065,Z5210,Z2065,Z2065⟩,⟨Z2787,Z5649,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z558 107),Z4032,(R Z7279 u118 118),(R u107 Z558 107)⟩,⟨Z1429,(R Z4918 u78 78),Z1429,Z1429⟩,⟨(R u107 Z2227 107),Z5303,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2985 126),Z5785,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3327,(R Z6616 u118 118),(R u65 Z125 65)⟩,⟨Z907,Z4348,(R (R Z7488 u64 64) u128 128),Z907⟩,⟨Z1781,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1781,Z1781⟩,⟨(R Z2456 u64 64),Z5476,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z277,Z3582,(R (R Z6868 u64 64) u128 128),Z277⟩,⟨Z1095,Z4575,(R (R (R Z7762 u64 64) u92 92) u128 128),Z1095⟩,⟨Z1959,(R (R Z5144 u78 78) u93 93),Z1959,Z1959⟩,⟨Z2636,(R (R Z5566 u23 23) u87 87),Z2636,Z2636⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R Z7115 u88 88),(R u1 Z414 1)⟩,⟨(R u30 Z1318 30),Z4812,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2087,(R (R Z5228 u23 23) u87 87),Z2087,Z2087⟩,⟨(R Z2836 u87 87),Z5695,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z606,Z4108,(R (R Z7332 u16 16) u88 88),Z606⟩,⟨Z1492,Z4942,Z1492,Z1492⟩,⟨(R u43 Z2245 43),Z5347,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3033 107),Z5851,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3099 u128 128),(R (R Z6168 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R Z4158 u78 78),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z693 u16 16)⟩,⟨Z1585,(R (R Z4976 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u45 Z2300 45),Z5392,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z176,Z3415,Z6717,Z176⟩,⟨(R Z984 u87 87),(R (R Z4396 u23 23) u87 87),(R (R Z7622 u64 64) u128 128),(R Z984 u87 87)⟩,⟨Z1847,(R Z5083 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2508 113),(R (R (R Z5510 u23 23) u87 87) u93 93),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z330,Z3645,(R (R Z6920 u16 16) u88 88),Z330⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z4692,(R Z7838 u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨Z2012,(R Z5169 u78 78),Z2012,Z2012⟩,⟨Z2671,Z5597,Z2671,Z2671⟩⟩,⟨⟨Z489,Z3861,Z7191,Z489⟩,⟨Z1382,(R Z4858 u93 93),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5257,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z5744 u93 93),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3143 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z776,Z4208,Z7406,Z776⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5004 u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R (R (R Z5420 u23 23) u87 87) u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z193,Z3467,(R (R Z6763 u64 64) u128 128),Z193⟩,⟨Z1001,Z4452,(R Z7668 u88 88),Z1001⟩,⟨Z1875,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1875,Z1875⟩,⟨(R u49 Z2527 49),(R (R Z5528 u23 23) u87 87),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z359,Z3707,(R (R Z6972 u88 88) u92 92),Z359⟩,⟨(R Z1223 u23 23),(R Z4761 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2053,Z5196,Z2053,Z2053⟩,⟨(R u113 Z2718 113),Z5619,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3976,(R Z7232 u88 88),(R u43 Z525 43)⟩,⟨Z1417,(R Z4905 u78 78),Z1417,Z1417⟩,⟨(R u43 Z2210 43),Z5287,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2960,Z5767,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3258 u128 128),(R Z6464 u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4316 u23 23) u87 87),(R Z7440 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,Z5031,Z1745,Z1745⟩,⟨(R u109 Z2360 109),Z5446,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3546,(R (R Z6819 u88 88) u92 92),Z256⟩,⟨(R Z1038 u88 88),Z4556,(R (R Z7722 u64 64) u128 128),(R Z1038 u88 88)⟩,⟨(R u45 Z1904 45),(R Z5128 u78 78),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2602 113),(R (R Z5546 u23 23) u87 87),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z388,Z3760,(R Z7043 u92 92),Z388⟩,⟨(R Z1305 u93 93),Z4792,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2069,Z5215,Z2069,Z2069⟩,⟨Z2793,(R Z5660 u93 93),Z2793,Z2793⟩⟩,⟨⟨Z579,Z4056,(R (R Z7295 u16 16) u88 88),Z579⟩,⟨Z1433,(R (R Z4923 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u107 Z2232 107),Z5309,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2989 126),Z5792,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,(R Z6640 u118 118),(R u65 Z130 65)⟩,⟨Z923,Z4365,(R (R (R Z7511 u64 64) u88 88) u128 128),Z923⟩,⟨(R u43 Z1792 43),(R Z5064 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5483,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3599,(R (R (R Z6880 u64 64) u118 118) u128 128),Z289⟩,⟨Z1099,Z4588,Z7797,Z1099⟩,⟨Z1965,(R Z5149 u78 78),Z1965,Z1965⟩,⟨Z2646,(R (R Z5571 u23 23) u87 87),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z440 65),Z3814,(R (R (R Z7136 u64 64) u92 92) u128 128),(R u65 Z440 65)⟩,⟨Z1323,(R (R Z4816 u23 23) u87 87),Z1323,Z1323⟩,⟨Z2091,(R (R Z5232 u23 23) u87 87),Z2091,Z2091⟩,⟨Z2840,Z5706,Z2840,Z2840⟩⟩,⟨⟨(R Z614 u92 92),(R Z4122 u78 78),(R (R Z7338 u16 16) u88 88),(R Z614 u92 92)⟩,⟨(R u30 Z1525 30),Z4953,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2249 43),(R Z5363 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3042 107),Z5867,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3103 u92 92) u128 128),(R (R Z6246 u16 16) u88 88),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R Z4172 u78 78),(R (R Z7388 u16 16) u118 118),(R Z748 u16 16)⟩,⟨Z1605,Z4981,Z1605,Z1605⟩,⟨(R u45 Z2308 45),Z5398,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z181,Z3436,(R (R Z6730 u64 64) u128 128),Z181⟩,⟨Z989,(R (R Z4404 u23 23) u87 87),(R Z7637 u88 88),Z989⟩,⟨Z1856,(R Z5089 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2512 113),(R (R Z5514 u23 23) u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z341,Z3656,(R Z6927 u16 16),Z341⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R Z4733 u78 78),(R (R Z7847 u64 64) u128 128),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨Z2020,(R Z5175 u78 78),Z2020,Z2020⟩,⟨Z2675,(R Z5601 u93 93),Z2675,Z2675⟩⟩,⟨⟨Z501,Z3866,Z7200,Z501⟩,⟨Z1397,Z4863,Z1397,Z1397⟩,⟨Z2175,(R Z5263 u93 93),Z2175,Z2175⟩,⟨(R (R Z2891 u88 88) u128 128),Z5753,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z6304 u88 88),(R u1 Z43 1)⟩,⟨Z811,Z4232,(R Z7413 u92 92),Z811⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5008 u93 93),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u109 Z2327 109),(R (R Z5424 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,(R (R Z6769 u16 16) u92 92),(R u1 Z206 1)⟩,⟨Z1005,Z4473,(R Z7675 u88 88),Z1005⟩,⟨Z1881,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1881,Z1881⟩,⟨(R u49 Z2531 49),(R (R (R Z5533 u23 23) u87 87) u93 93),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z366,Z3715,(R Z6982 u92 92),Z366⟩,⟨Z1254,Z4769,Z1254,Z1254⟩,⟨Z2057,Z5200,Z2057,Z2057⟩,⟨(R u113 Z2726 113),Z5631,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3992,Z7246,(R u107 Z542 107)⟩,⟨Z1421,(R (R Z4910 u78 78) u93 93),Z1421,Z1421⟩,⟨(R u43 Z2216 43),Z5292,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2973 126),Z5773,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3263,(R (R Z6480 u88 88) u118 118),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4324,(R Z7448 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,Z5042,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5451,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z265,Z3555,(R (R (R Z6828 u64 64) u88 88) u128 128),Z265⟩,⟨Z1042,Z4562,(R (R Z7732 u64 64) u128 128),Z1042⟩,⟨(R u109 Z1924 109),(R Z5132 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),(R (R Z5553 u23 23) u87 87),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z397,Z3764,(R Z7063 u16 16),Z397⟩,⟨Z1309,(R (R Z4799 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2079,Z5219,Z2079,Z2079⟩,⟨Z2816,Z5665,Z2816,Z2816⟩⟩,⟨⟨Z589,Z4070,(R Z7305 u16 16),Z589⟩,⟨Z1438,Z4928,Z1438,Z1438⟩,⟨(R u107 Z2236 107),(R (R Z5328 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,Z5806,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z151,Z3357,Z6664,Z151⟩,⟨Z930,(R (R Z4372 u23 23) u87 87),(R (R (R Z7530 u64 64) u92 92) u128 128),Z930⟩,⟨(R u107 Z1815 107),(R Z5068 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2483,Z5489,Z2483,Z2483⟩⟩,⟨⟨(R Z297 u78 78),Z3613,(R Z6889 u88 88),(R Z297 u78 78)⟩,⟨(R u30 Z1104 30),Z4604,(R Z7804 u118 118),(R u30 Z1104 30)⟩,⟨Z1970,(R Z5153 u78 78),Z1970,Z1970⟩,⟨Z2659,(R (R Z5576 u23 23) u87 87),Z2659,Z2659⟩⟩,⟨⟨Z459,Z3823,(R (R Z7157 u64 64) u128 128),Z459⟩,⟨Z1341,(R (R Z4823 u23 23) u87 87),Z1341,Z1341⟩,⟨Z2095,Z5237,Z2095,Z2095⟩,⟨Z2846,(R Z5711 u93 93),Z2846,Z2846⟩⟩,⟨⟨Z618,(R Z4132 u78 78),(R (R Z7343 u16 16) u92 92),Z618⟩,⟨(R u30 Z1536 30),Z4961,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u107 Z2269 107),(R Z5372 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3052,Z6012,Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3073 u64 64),(R Z6037 u16 16),(R u1 Z6 1)⟩,⟨(R u45 Z631 45),(R Z4140 u78 78),(R (R Z7357 u16 16) u92 92),(R u45 Z631 45)⟩,⟨Z1573,(R (R (R Z4968 u23 23) u87 87) u93 93),Z1573,Z1573⟩,⟨(R u107 Z2274 107),Z5377,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z160,Z3392,(R (R Z6688 u64 64) u128 128),Z160⟩,⟨Z936,(R (R (R Z4380 u23 23) u87 87) u93 93),(R Z7567 u88 88),Z936⟩,⟨(R u107 Z1830 107),(R Z5075 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2491 49),Z5499,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z304,Z3620,(R Z6901 u16 16),Z304⟩,⟨(R u30 Z1110 30),Z4628,(R (R Z7826 u64 64) u128 128),(R u30 Z1110 30)⟩,⟨(R Z1990 u118 118),(R Z5160 u78 78),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2664,(R (R Z5583 u23 23) u87 87),Z2664,Z2664⟩⟩,⟨⟨Z472,Z3843,(R (R Z7178 u16 16) u92 92),Z472⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4838 u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2100,Z5244,Z2100,Z2100⟩,⟨Z2856,(R Z5728 u93 93),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3121 45),(R Z6268 u16 16),(R u65 Z30 65)⟩,⟨Z753,Z4192,(R (R Z7393 u16 16) u118 118),Z753⟩,⟨(R Z1621 u93 93),(R Z4991 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2313 109),Z5407,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z186,Z3454,Z6740,Z186⟩,⟨Z994,(R (R Z4420 u23 23) u87 87),(R (R Z7647 u88 88) u92 92),Z994⟩,⟨Z1862,(R Z5099 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2517 113),(R (R Z5520 u23 23) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3672,(R (R Z6945 u64 64) u128 128),(R Z350 u87 87)⟩,⟨Z1216,(R Z4751 u78 78),Z1216,Z1216⟩,⟨Z2046,(R Z5184 u78 78),Z2046,Z2046⟩,⟨Z2680,Z5608,Z2680,Z2680⟩⟩,⟨⟨(R Z510 u78 78),Z3880,Z7212,(R Z510 u78 78)⟩,⟨(R Z1409 u92 92),Z4869,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2197,Z5271,Z2197,Z2197⟩,⟨(R u113 Z2924 113),Z5758,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3232 u64 64),(R Z6356 u88 88),(R u65 Z64 65)⟩,⟨Z822,Z4252,(R Z7426 u88 88),Z822⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5014,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2333 45),(R (R Z5430 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3506,(R Z6781 u88 88),(R u65 Z231 65)⟩,⟨Z1015,Z4496,(R Z7680 u88 88),Z1015⟩,⟨Z1887,(R Z5118 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2556 113),(R (R (R Z5538 u23 23) u87 87) u93 93),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3733,Z7016,(R Z378 u16 16)⟩,⟨Z1279,Z4780,Z1279,Z1279⟩,⟨Z2062,Z5207,Z2062,Z2062⟩,⟨(R Z2758 u62 62),Z5643,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4012,(R (R (R Z7256 u64 64) u92 92) u128 128),(R u107 Z554 107)⟩,⟨Z1426,(R Z4915 u78 78),Z1426,Z1426⟩,⟨(R u43 Z2224 43),Z5299,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2982,Z5779,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3323,(R Z6552 u92 92),(R u65 Z116 65)⟩,⟨Z904,Z4337,(R (R Z7478 u64 64) u128 128),Z904⟩,⟨Z1778,Z5050,Z1778,Z1778⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5463 u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z271,Z3575,Z6857,Z271⟩,⟨(R Z1091 u87 87),Z4572,(R (R Z7755 u92 92) u118 118),(R Z1091 u87 87)⟩,⟨Z1943,(R (R Z5139 u78 78) u93 93),Z1943,Z1943⟩,⟨Z2626,(R (R Z5561 u23 23) u87 87),Z2626,Z2626⟩⟩,⟨⟨(R Z404 u88 88),Z3773,Z7087,(R Z404 u88 88)⟩,⟨(R u30 Z1314 30),Z4808,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2084,(R (R Z5225 u23 23) u87 87),Z2084,Z2084⟩,⟨Z2830,Z5671,Z2830,Z2830⟩⟩,⟨⟨Z596,Z4092,(R (R (R Z7319 u16 16) u64 64) u128 128),Z596⟩,⟨(R u30 Z1471 30),Z4934,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2241 107),(R (R Z5335 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),Z5839,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3077 u64 64),(R Z6124 u88 88),(R u1 Z18 1)⟩,⟨(R u109 Z659 109),(R Z4152 u78 78),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u109 Z659 109)⟩,⟨Z1579,(R (R Z4973 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u107 Z2278 107),Z5383,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z172,Z3401,Z6713,Z172⟩,⟨Z970,(R (R Z4384 u23 23) u87 87),(R Z7584 u118 118),Z970⟩,⟨Z1840,(R Z5079 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2505 49),Z5505,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z318,Z3637,Z6911,Z318⟩,⟨(R u30 Z1115 30),Z4656,Z7835,(R u30 Z1115 30)⟩,⟨(R Z1994 u118 118),(R Z5166 u78 78),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2668,Z5592,Z2668,Z2668⟩⟩,⟨⟨Z483,Z3858,(R (R (R Z7187 u16 16) u64 64) u128 128),Z483⟩,⟨Z1360,(R Z4852 u93 93),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5252,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2865 u64 64),(R Z5740 u93 93),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R u109 Z3134 109) 126),(R (R Z6280 u16 16) u118 118),(R u1 Z36 1)⟩,⟨Z773,(R (R Z4200 u23 23) u87 87),(R Z7399 u88 88),Z773⟩,⟨(R u30 Z1626 30),Z5001,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2317 109),Z5416,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z190,Z3463,Z6757,Z190⟩,⟨Z998,Z4432,(R (R Z7663 u88 88) u118 118),Z998⟩,⟨Z1870,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1870,Z1870⟩,⟨(R u49 Z2523 49),(R (R Z5524 u23 23) u87 87),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3683,(R Z6959 u88 88),Z354⟩,⟨Z1220,(R (R Z4757 u78 78) u93 93),Z1220,Z1220⟩,⟨Z2050,(R Z5191 u78 78),Z2050,Z2050⟩,⟨(R u49 Z2688 49),Z5612,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3884,(R Z7227 u88 88),(R u43 Z519 43)⟩,⟨Z1414,Z4879,Z1414,Z1414⟩,⟨Z2204,Z5280,Z2204,Z2204⟩,⟨Z2942,Z5763,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3237,(R (R Z6448 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R Z826 u78 78),Z4276,(R (R (R Z7433 u64 64) u88 88) u128 128),(R Z826 u78 78)⟩,⟨Z1742,Z5020,Z1742,Z1742⟩,⟨(R u109 Z2356 109),Z5442,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3521,(R Z6796 u92 92),Z244⟩,⟨Z1031,(R Z4532 u93 93),(R (R (R Z7686 u64 64) u88 88) u128 128),Z1031⟩,⟨(R u45 Z1892 45),(R Z5124 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2578 49),(R (R Z5543 u23 23) u87 87),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z383,Z3756,(R (R Z7030 u64 64) u128 128),Z383⟩,⟨(R Z1301 u93 93),(R Z4788 u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2066,(R Z5211 u93 93),Z2066,Z2066⟩,⟨Z2789,Z5651,Z2789,Z2789⟩⟩,⟨⟨Z559,Z4048,(R (R Z7282 u64 64) u128 128),Z559⟩,⟨Z1430,(R Z4920 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2228 107),Z5304,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2986,Z5787,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,(R (R Z6628 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z920,Z4350,(R (R Z7502 u88 88) u92 92),Z920⟩,⟨Z1782,(R Z5060 u78 78),Z1782,Z1782⟩,⟨(R Z2457 u16 16),Z5477,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z283,Z3583,(R (R Z6873 u64 64) u128 128),Z283⟩,⟨Z1096,Z4576,(R (R Z7763 u92 92) u118 118),Z1096⟩,⟨Z1961,(R (R Z5145 u78 78) u93 93),Z1961,Z1961⟩,⟨Z2639,(R (R Z5567 u23 23) u87 87),Z2639,Z2639⟩⟩,⟨⟨Z429,Z3810,(R (R (R Z7117 u64 64) u88 88) u128 128),Z429⟩,⟨(R u30 Z1319 30),(R (R Z4813 u23 23) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2088,(R (R Z5229 u23 23) u87 87),Z2088,Z2088⟩,⟨(R Z2837 u87 87),Z5699,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z609,Z4112,(R (R (R Z7333 u16 16) u88 88) u92 92),Z609⟩,⟨(R u30 Z1520 30),Z4947,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2246 43),Z5353,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3035 107),Z5854,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3100 u92 92) u128 128),(R Z6220 u118 118),(R u65 Z22 65)⟩,⟨Z724,(R Z4160 u78 78),(R Z7383 u16 16),Z724⟩,⟨Z1588,(R (R Z4978 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u45 Z2301 45),Z5393,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z177,Z3432,(R Z6719 u88 88),Z177⟩,⟨(R Z985 u87 87),(R (R Z4400 u23 23) u87 87),(R (R Z7626 u64 64) u128 128),(R Z985 u87 87)⟩,⟨Z1849,(R Z5085 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2509 113),(R (R Z5511 u23 23) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z331,Z3652,(R Z6921 u16 16),Z331⟩,⟨(R (R Z1144 u88 88) u118 118),Z4696,(R (R Z7841 u64 64) u128 128),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2015,(R Z5171 u78 78),Z2015,Z2015⟩,⟨Z2672,(R Z5598 u93 93),Z2672,Z2672⟩⟩,⟨⟨Z495,Z3862,(R Z7192 u92 92),Z495⟩,⟨Z1383,Z4859,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5258 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R Z5746 u93 93),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3145 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z808,Z4216,(R (R Z7410 u64 64) u128 128),Z808⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z5005 u93 93),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z5421 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3488,(R Z6766 u16 16),Z194⟩,⟨Z1002,Z4465,(R (R (R Z7672 u64 64) u88 88) u128 128),Z1002⟩,⟨Z1876,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1876,Z1876⟩,⟨(R u49 Z2528 49),(R (R Z5529 u23 23) u87 87),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,Z3708,(R Z6976 u88 88),Z360⟩,⟨(R Z1224 u23 23),(R Z4763 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2054,(R Z5197 u93 93),Z2054,Z2054⟩,⟨(R u113 Z2719 113),Z5620,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z3980 u78 78),(R (R Z7234 u88 88) u118 118),(R u43 Z530 43)⟩,⟨Z1418,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z5288,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2962,Z5768,Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z88,(R Z3260 u128 128),(R Z6470 u88 88),Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4318,Z7442,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1748,Z5033,Z1748,Z1748⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5447,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z258,Z3547,(R Z6822 u88 88),Z258⟩,⟨(R Z1039 u92 92),Z4558,(R (R Z7726 u64 64) u128 128),(R Z1039 u92 92)⟩,⟨(R u45 Z1905 45),(R Z5129 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2603 113),(R (R Z5547 u23 23) u87 87),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z390,Z3761,(R (R Z7056 u16 16) u88 88),Z390⟩,⟨(R Z1306 u93 93),Z4794,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2076,Z5216,Z2076,Z2076⟩,⟨Z2795,(R Z5662 u93 93),Z2795,Z2795⟩⟩,⟨⟨(R Z586 u16 16),Z4062,(R Z7296 u16 16),(R Z586 u16 16)⟩,⟨Z1434,Z4924,Z1434,Z1434⟩,⟨(R u107 Z2233 107),Z5311,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z2990 126),Z5796,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨Z139,Z3351,(R Z6658 u118 118),Z139⟩,⟨Z924,Z4366,(R Z7512 u92 92),Z924⟩,⟨(R u43 Z1793 43),(R Z5065 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2476,Z5484,Z2476,Z2476⟩⟩,⟨⟨Z292,Z3601,(R (R Z6882 u64 64) u128 128),Z292⟩,⟨(R u30 Z1100 30),Z4592,Z7798,(R u30 Z1100 30)⟩,⟨Z1966,(R Z5150 u78 78),Z1966,Z1966⟩,⟨Z2647,(R (R Z5572 u23 23) u87 87),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z3816,Z7146,(R u65 Z446 65)⟩,⟨(R u30 Z1324 30),(R (R Z4820 u23 23) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2092,(R (R Z5234 u23 23) u87 87),Z2092,Z2092⟩,⟨Z2841,(R Z5708 u93 93),Z2841,Z2841⟩⟩,⟨⟨(R Z615 u92 92),(R Z4124 u78 78),(R (R (R Z7339 u16 16) u88 88) u118 118),(R Z615 u92 92)⟩,⟨(R u30 Z1527 30),Z4954,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2250 43),(R Z5365 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3044 107),Z5972,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3104 u92 92) u128 128),(R (R Z6248 u16 16) u88 88),(R u65 Z26 65)⟩,⟨(R Z749 u16 16),(R Z4176 u78 78),(R Z7389 u16 16),(R Z749 u16 16)⟩,⟨Z1608,Z4985,Z1608,Z1608⟩,⟨(R u45 Z2309 45),Z5399,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z182,Z3437,(R Z6732 u16 16),Z182⟩,⟨Z990,(R (R Z4408 u23 23) u87 87),(R Z7638 u88 88),Z990⟩,⟨Z1858,(R Z5090 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2513 113),(R (R Z5515 u23 23) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z344,Z3660,(R (R (R Z6931 u16 16) u64 64) u128 128),Z344⟩,⟨Z1212,(R (R Z4737 u23 23) u87 87),(R (R (R Z7850 u64 64) u118 118) u128 128),Z1212⟩,⟨Z2021,(R Z5177 u78 78),Z2021,Z2021⟩,⟨Z2676,(R Z5602 u93 93),Z2676,Z2676⟩⟩,⟨⟨Z505,Z3868,(R (R Z7201 u64 64) u128 128),Z505⟩,⟨Z1398,Z4864,Z1398,Z1398⟩,⟨Z2176,(R Z5264 u93 93),Z2176,Z2176⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),Z5754,(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u126 (R (R Z3208 u94 94) u118 118) 126) u128 128),(R Z6312 u92 92),(R u1 Z44 1)⟩,⟨Z812,Z4234,(R Z7419 u118 118),Z812⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R Z5009 u93 93),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2328 109),(R (R Z5425 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R Z6772 u16 16),(R u65 Z221 65)⟩,⟨Z1006,Z4476,(R Z7676 u88 88),Z1006⟩,⟨Z1882,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1882,Z1882⟩,⟨(R u49 Z2532 49),(R (R (R Z5534 u23 23) u87 87) u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,Z3716,(R (R Z6997 u92 92) u118 118),Z369⟩,⟨Z1255,(R (R Z4770 u23 23) u87 87),Z1255,Z1255⟩,⟨Z2058,Z5201,Z2058,Z2058⟩,⟨(R Z2731 u118 118),Z5632,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z3996 u23 23) u87 87),(R (R Z7247 u64 64) u128 128),(R u107 Z545 107)⟩,⟨Z1422,(R Z4911 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2218 43),Z5293,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2975,Z5774,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,(R (R (R Z6490 u64 64) u88 88) u128 128),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4325 u93 93),(R (R Z7449 u92 92) u118 118),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,Z5044,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5453,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z267,Z3559,(R Z6842 u92 92),Z267⟩,⟨(R Z1064 u23 23),Z4563,(R (R Z7744 u92 92) u118 118),(R Z1064 u23 23)⟩,⟨(R u109 Z1925 109),(R Z5133 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),(R (R Z5554 u23 23) u87 87),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3765,(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z400 u88 88)⟩,⟨Z1310,Z4801,Z1310,Z1310⟩,⟨Z2080,Z5221,Z2080,Z2080⟩,⟨Z2818,Z5666,Z2818,Z2818⟩⟩,⟨⟨(R Z590 u16 16),Z4072,(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z590 u16 16)⟩,⟨Z1439,Z4929,Z1439,Z1439⟩,⟨(R u107 Z2237 107),(R (R (R Z5329 u23 23) u87 87) u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3002 43),Z5807,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z152,Z3373,(R (R Z6670 u64 64) u128 128),Z152⟩,⟨Z931,(R (R Z4376 u23 23) u87 87),Z7546,Z931⟩,⟨(R u107 Z1818 107),(R Z5069 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2484 u128 128),Z5491,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R Z298 u78 78),Z3614,(R Z6891 u92 92),(R Z298 u78 78)⟩,⟨Z1105,Z4608,Z7818,Z1105⟩,⟨Z1973,(R Z5154 u78 78),Z1973,Z1973⟩,⟨Z2660,(R (R Z5577 u23 23) u87 87),Z2660,Z2660⟩⟩,⟨⟨Z460,Z3826,(R (R Z7162 u64 64) u128 128),Z460⟩,⟨Z1342,(R (R Z4825 u23 23) u87 87),Z1342,Z1342⟩,⟨Z2096,Z5238,Z2096,Z2096⟩,⟨Z2847,(R Z5712 u93 93),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7351 u16 16),(R u45 Z622 45)⟩,⟨(R (R u30 Z1541 30) u62 62),Z4963,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u107 Z2270 107),Z5373,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3054,(R Z6016 u118 118),Z3054,Z3054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3074 u64 64),(R Z6040 u16 16),(R u1 Z8 1)⟩,⟨(R u45 Z633 45),(R Z4142 u78 78),(R (R (R Z7358 u16 16) u92 92) u118 118),(R u45 Z633 45)⟩,⟨Z1575,(R (R Z4969 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u107 Z2275 107),Z5378,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z161,Z3394,(R Z6692 u118 118),Z161⟩,⟨(R Z957 u23 23),(R (R Z4381 u23 23) u87 87),(R (R Z7568 u88 88) u92 92),(R Z957 u23 23)⟩,⟨Z1833,(R Z5076 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2495 49),Z5500,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z305,Z3632,Z6903,Z305⟩,⟨Z1111,Z4645,(R (R (R Z7829 u64 64) u118 118) u128 128),Z1111⟩,⟨Z1991,(R Z5162 u78 78),Z1991,Z1991⟩,⟨Z2665,(R (R Z5585 u23 23) u87 87),Z2665,Z2665⟩⟩,⟨⟨Z475,Z3847,(R Z7181 u16 16),Z475⟩,⟨(R (R Z1356 u92 92) u94 94),Z4839,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2101,Z5246,Z2101,Z2101⟩,⟨Z2859,(R Z5731 u93 93),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z3124 45),(R Z6273 u16 16),(R u65 Z31 65)⟩,⟨Z756,Z4193,(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),Z756⟩,⟨(R (R Z1622 u87 87) u93 93),Z4992,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2314 109),Z5408,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z187,Z3458,(R (R Z6747 u64 64) u128 128),Z187⟩,⟨Z995,(R Z4426 u93 93),(R (R (R Z7648 u88 88) u92 92) u118 118),Z995⟩,⟨Z1863,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2518 113),(R (R (R Z5521 u23 23) u87 87) u93 93),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3675,(R Z6947 u88 88),(R Z351 u87 87)⟩,⟨Z1217,(R Z4752 u78 78),Z1217,Z1217⟩,⟨Z2047,(R Z5186 u78 78),Z2047,Z2047⟩,⟨Z2681,Z5609,Z2681,Z2681⟩⟩,⟨⟨(R Z511 u78 78),Z3881,(R Z7215 u88 88),(R Z511 u78 78)⟩,⟨(R Z1410 u92 92),Z4871,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,Z5272,Z2201,Z2201⟩,⟨(R u113 Z2928 113),Z5760,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3234 u64 64),(R Z6364 u92 92),(R u65 Z65 65)⟩,⟨Z823,(R (R Z4260 u23 23) u87 87),(R Z7428 u88 88),Z823⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5015,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2334 45),(R Z5432 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3515,Z6788,(R u65 Z232 65)⟩,⟨Z1018,Z4512,(R (R (R Z7681 u64 64) u88 88) u128 128),Z1018⟩,⟨Z1888,(R Z5119 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R (R (R Z5539 u23 23) u87 87) u93 93),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3735,(R (R Z7021 u64 64) u128 128),(R Z379 u16 16)⟩,⟨Z1283,Z4781,Z1283,Z1283⟩,⟨Z2063,(R (R Z5208 u23 23) u87 87),Z2063,Z2063⟩,⟨(R Z2759 u62 62),Z5644,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4016,(R (R Z7277 u64 64) u128 128),(R u107 Z556 107)⟩,⟨Z1427,(R Z4916 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2225 43),Z5300,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2983 126),Z5780,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3324,(R (R (R Z6566 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨Z905,Z4340,(R (R Z7482 u64 64) u128 128),Z905⟩,⟨Z1779,Z5055,Z1779,Z1779⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5473,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z273,Z3578,Z6858,Z273⟩,⟨(R Z1093 u93 93),Z4573,(R Z7756 u92 92),(R Z1093 u93 93)⟩,⟨Z1950,(R (R Z5141 u78 78) u93 93),Z1950,Z1950⟩,⟨Z2628,(R (R Z5563 u23 23) u87 87),Z2628,Z2628⟩⟩,⟨⟨(R Z405 u88 88),Z3774,(R (R Z7108 u88 88) u92 92),(R Z405 u88 88)⟩,⟨Z1315,Z4809,Z1315,Z1315⟩,⟨Z2085,(R (R Z5226 u23 23) u87 87),Z2085,Z2085⟩,⟨Z2834,Z5679,Z2834,Z2834⟩⟩,⟨⟨Z602,Z4100,(R (R Z7320 u16 16) u88 88),Z602⟩,⟨(R u30 Z1472 30),Z4936,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2243 43),(R (R Z5339 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3028 107),Z5840,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3078 u64 64),Z6148,(R u65 Z19 65)⟩,⟨(R (R Z665 u78 78) u93 93),(R Z4153 u78 78),(R Z7377 u16 16),(R (R Z665 u78 78) u93 93)⟩,⟨Z1582,(R (R Z4974 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2298 45),Z5385,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z173,Z3403,Z6714,Z173⟩,⟨Z971,(R (R Z4388 u23 23) u87 87),(R (R Z7593 u92 92) u118 118),Z971⟩,⟨Z1841,(R Z5080 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2506 113),Z5507,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3639,Z6914,(R Z323 u23 23)⟩,⟨Z1127,Z4676,(R (R Z7836 u64 64) u128 128),Z1127⟩,⟨(R Z1995 u118 118),(R Z5167 u78 78),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2669,Z5593,Z2669,Z2669⟩⟩,⟨⟨Z484,Z3859,Z7189,Z484⟩,⟨Z1361,(R Z4854 u93 93),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5253,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),(R Z5742 u93 93),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R u109 Z3137 109) 126),(R Z6284 u16 16),(R u1 Z37 1)⟩,⟨Z774,Z4202,(R Z7401 u92 92),Z774⟩,⟨(R u30 Z1627 30),(R Z5002 u93 93),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2319 109),(R (R Z5418 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z191,Z3464,(R Z6760 u118 118),Z191⟩,⟨Z999,Z4440,(R (R (R Z7666 u64 64) u88 88) u128 128),Z999⟩,⟨Z1873,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1873,Z1873⟩,⟨(R u49 Z2524 49),(R (R Z5526 u23 23) u87 87),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z356,Z3684,(R Z6967 u118 118),Z356⟩,⟨Z1221,(R Z4759 u78 78),Z1221,Z1221⟩,⟨Z2051,(R (R Z5194 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u49 Z2692 49),Z5613,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3885,(R (R Z7228 u88 88) u92 92),(R u43 Z521 43)⟩,⟨Z1415,Z4885,Z1415,Z1415⟩,⟨Z2205,Z5282,Z2205,Z2205⟩,⟨Z2946,Z5764,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3250,(R Z6452 u88 88),(R u65 Z69 65)⟩,⟨(R Z827 u78 78),Z4296,(R Z7434 u92 92),(R Z827 u78 78)⟩,⟨Z1743,Z5023,Z1743,Z1743⟩,⟨(R u109 Z2357 109),(R Z5443 u93 93),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3525,Z6801,Z247⟩,⟨(R (R Z1036 u88 88) u92 92),Z4553,(R Z7691 u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 Z1898 45),(R Z5126 u78 78),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2579 49),(R (R Z5544 u23 23) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z384,Z3758,(R (R (R Z7033 u64 64) u118 118) u128 128),Z384⟩,⟨(R Z1302 u93 93),Z4789,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2067,Z5213,Z2067,Z2067⟩,⟨Z2790,(R Z5653 u93 93),Z2790,Z2790⟩⟩,⟨⟨Z565,(R Z4050 u78 78),(R (R Z7286 u64 64) u128 128),Z565⟩,⟨Z1431,Z4921,Z1431,Z1431⟩,⟨(R u107 Z2229 107),Z5306,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2987,Z5789,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3335,Z6630,(R u65 Z127 65)⟩,⟨Z921,Z4352,(R Z7506 u88 88),Z921⟩,⟨Z1784,(R Z5061 u78 78),Z1784,Z1784⟩,⟨(R (R Z2458 u16 16) u64 64),Z5478,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3585,(R Z6874 u118 118),Z285⟩,⟨(R u30 Z1097 30),Z4585,(R (R (R (R Z7765 u64 64) u92 92) u118 118) u128 128),(R u30 Z1097 30)⟩,⟨Z1962,(R (R Z5147 u78 78) u93 93),Z1962,Z1962⟩,⟨Z2640,(R (R Z5568 u23 23) u87 87),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R Z7129 u92 92),(R u65 Z434 65)⟩,⟨(R u30 Z1320 30),(R (R Z4814 u23 23) u87 87),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2089,(R (R Z5230 u23 23) u87 87),Z2089,Z2089⟩,⟨(R Z2838 u87 87),Z5701,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z612 u92 92),Z4118,(R (R Z7335 u16 16) u88 88),(R Z612 u92 92)⟩,⟨(R u30 Z1521 30),Z4951,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2247 43),Z5358,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),Z5856,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3101 u92 92) u128 128),(R (R Z6232 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R Z4166 u78 78),(R Z7385 u16 16),(R Z746 u16 16)⟩,⟨Z1591,Z4979,Z1591,Z1591⟩,⟨(R u45 Z2306 45),Z5394,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z178,Z3433,(R Z6721 u92 92),Z178⟩,⟨Z986,(R (R Z4401 u23 23) u87 87),(R (R (R Z7629 u64 64) u118 118) u128 128),Z986⟩,⟨Z1850,(R Z5087 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2510 113),(R (R Z5512 u23 23) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z333,Z3653,(R (R Z6922 u16 16) u92 92),Z333⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z4708,(R Z7843 u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨Z2017,(R Z5172 u78 78),Z2017,Z2017⟩,⟨Z2673,(R Z5599 u93 93),Z2673,Z2673⟩⟩,⟨⟨Z499,Z3863,Z7196,Z499⟩,⟨Z1384,Z4860,Z1384,Z1384⟩,⟨Z2155,(R Z5259 u93 93),Z2155,Z2155⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z5749 u93 93),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u126 (R Z3205 u118 118) 126) u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z809,Z4220,(R Z7411 u88 88),Z809⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R Z5006 u93 93),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2325 109),(R (R Z5422 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3489,(R (R Z6767 u16 16) u88 88),(R u1 Z195 1)⟩,⟨Z1003,Z4467,(R Z7673 u88 88),Z1003⟩,⟨Z1879,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2529 49),(R (R Z5531 u23 23) u87 87),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z363,Z3710,(R (R Z6978 u88 88) u118 118),Z363⟩,⟨(R Z1225 u23 23),(R Z4767 u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2055,Z5198,Z2055,Z2055⟩,⟨(R u113 Z2720 113),Z5624,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3984,(R Z7238 u92 92),(R u43 Z531 43)⟩,⟨Z1419,(R Z4908 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2213 43),Z5289,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2968 u62 62),Z5769,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3261 u128 128),(R Z6472 u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4321,(R (R Z7443 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5037,Z1754,Z1754⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5449,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z261,Z3548,(R Z6823 u88 88),Z261⟩,⟨(R (R Z1040 u88 88) u92 92),Z4560,(R (R (R Z7729 u64 64) u118 118) u128 128),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1913,(R Z5130 u78 78),Z1913,Z1913⟩,⟨(R u113 Z2604 113),(R (R Z5548 u23 23) u87 87),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3762,(R (R Z7058 u16 16) u92 92),Z392⟩,⟨Z1307,Z4795,Z1307,Z1307⟩,⟨Z2077,Z5217,Z2077,Z2077⟩,⟨(R Z2813 u23 23),Z5663,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),Z4064,(R (R Z7297 u16 16) u92 92),(R Z587 u16 16)⟩,⟨Z1435,Z4925,Z1435,Z1435⟩,⟨(R u107 Z2234 107),(R (R Z5313 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2991 126),Z5798,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z141,Z3352,(R Z6660 u118 118),Z141⟩,⟨Z926,Z4368,(R Z7525 u92 92),Z926⟩,⟨(R u43 Z1802 43),(R Z5066 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2479,Z5485,Z2479,Z2479⟩⟩,⟨⟨(R Z294 u78 78),Z3602,Z6884,(R Z294 u78 78)⟩,⟨Z1102,Z4596,(R (R Z7802 u64 64) u128 128),Z1102⟩,⟨Z1967,(R Z5151 u78 78),Z1967,Z1967⟩,⟨Z2648,(R (R Z5573 u23 23) u87 87),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z449 65),Z3817,(R (R Z7151 u64 64) u128 128),(R u65 Z449 65)⟩,⟨(R u30 Z1325 30),(R (R Z4821 u23 23) u87 87),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2093,Z5235,Z2093,Z2093⟩,⟨Z2843,(R Z5709 u93 93),Z2843,Z2843⟩⟩,⟨⟨(R Z616 u92 92),(R Z4128 u78 78),(R (R Z7340 u16 16) u88 88),(R Z616 u92 92)⟩,⟨(R u30 Z1531 30),(R Z4955 u93 93),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2251 43),(R Z5366 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3045 107),(R Z5984 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3105,(R Z6252 u16 16),(R u65 Z27 65)⟩,⟨Z750,(R Z4178 u78 78),(R Z7390 u16 16),Z750⟩,⟨Z1617,Z4986,Z1617,Z1617⟩,⟨(R u45 Z2310 45),Z5400,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z183,Z3439,Z6734,Z183⟩,⟨Z991,(R (R Z4412 u23 23) u87 87),(R (R Z7639 u88 88) u118 118),Z991⟩,⟨Z1859,(R Z5093 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2514 113),(R (R Z5516 u23 23) u87 87),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3665,Z6933,(R Z347 u87 87)⟩,⟨Z1213,Z4738,Z1213,Z1213⟩,⟨Z2022,(R Z5178 u78 78),Z2022,Z2022⟩,⟨Z2677,(R Z5603 u93 93),Z2677,Z2677⟩⟩,⟨⟨(R Z506 u78 78),Z3869,(R Z7205 u92 92),(R Z506 u78 78)⟩,⟨Z1399,Z4865,Z1399,Z1399⟩,⟨Z2177,(R Z5265 u93 93),Z2177,Z2177⟩,⟨(R u49 Z2898 49),Z5755,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 (R (R Z3209 u94 94) u118 118) 126),Z6332,(R u1 Z45 1)⟩,⟨Z813,Z4236,(R (R Z7422 u64 64) u128 128),Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5011 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2329,(R (R Z5426 u23 23) u87 87),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z225 65),Z3498,(R Z6774 u16 16),(R u65 Z225 65)⟩,⟨Z1007,Z4480,(R (R (R Z7677 u64 64) u88 88) u128 128),Z1007⟩,⟨Z1884,(R Z5115 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2550 113),(R (R (R Z5535 u23 23) u87 87) u93 93),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z372,Z3719,(R Z6998 u92 92),Z372⟩,⟨Z1275,Z4771,Z1275,Z1275⟩,⟨Z2059,Z5202,Z2059,Z2059⟩,⟨Z2746,Z5638,Z2746,Z2746⟩⟩,⟨⟨(R u107 Z547 107),Z4000,(R Z7251 u92 92),(R u107 Z547 107)⟩,⟨Z1423,(R Z4912 u78 78),Z1423,Z1423⟩,⟨(R u43 Z2221 43),Z5295,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2976,Z5775,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,(R (R (R Z6492 u64 64) u88 88) u128 128),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4333,(R Z7451 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,Z5046,Z1771,Z1771⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5459 u93 93),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z268,Z3560,(R Z6843 u92 92),Z268⟩,⟨(R Z1065 u23 23),Z4566,(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z1065 u23 23)⟩,⟨(R u109 Z1930 109),(R Z5135 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R (R Z5556 u23 23) u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z401,Z3767,(R (R Z7081 u64 64) u128 128),Z401⟩,⟨Z1311,(R Z4802 u93 93),Z1311,Z1311⟩,⟨Z2081,(R (R Z5222 u23 23) u87 87),Z2081,Z2081⟩,⟨Z2819,Z5667,Z2819,Z2819⟩⟩,⟨⟨(R Z591 u16 16),Z4076,(R (R Z7308 u16 16) u88 88),(R Z591 u16 16)⟩,⟨(R u30 Z1467 30),Z4931,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2238 107),(R (R Z5330 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z5819,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z157,Z3375,(R (R Z6672 u64 64) u128 128),Z157⟩,⟨Z932,(R (R (R Z4377 u23 23) u87 87) u93 93),(R (R Z7551 u64 64) u128 128),Z932⟩,⟨(R u107 Z1819 107),(R Z5070 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2485 u128 128),Z5493,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z299 u78 78),Z3616,Z6893,(R Z299 u78 78)⟩,⟨(R u30 Z1106 30),Z4620,(R Z7819 u118 118),(R u30 Z1106 30)⟩,⟨Z1976,(R Z5156 u78 78),Z1976,Z1976⟩,⟨Z2661,(R (R Z5578 u23 23) u87 87),Z2661,Z2661⟩⟩,⟨⟨Z463,Z3829,(R (R Z7166 u64 64) u128 128),Z463⟩,⟨Z1343,Z4826,Z1343,Z1343⟩,⟨Z2097,Z5239,Z2097,Z2097⟩,⟨Z2850,(R Z5713 u93 93),Z2850,Z2850⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z625 45)⟩,⟨(R (R u30 Z1544 30) u62 62),Z4965,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u107 Z2271 107),Z5374,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3056,Z6020,Z3056,Z3056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3075 u64 64),(R (R Z6100 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u45 Z634 45),(R Z4144 u78 78),(R (R Z7359 u16 16) u92 92),(R u45 Z634 45)⟩,⟨Z1576,(R (R Z4970 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u107 Z2276 107),Z5381,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z164,Z3395,(R Z6696 u118 118),Z164⟩,⟨(R Z958 u23 23),(R (R Z4382 u23 23) u87 87),(R (R Z7574 u88 88) u118 118),(R Z958 u23 23)⟩,⟨Z1837,(R (R Z5077 u78 78) u93 93),Z1837,Z1837⟩,⟨(R u49 Z2501 49),Z5502,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z309,Z3633,(R Z6905 u88 88),Z309⟩,⟨(R u30 Z1112 30),Z4648,(R Z7833 u118 118),(R u30 Z1112 30)⟩,⟨(R Z1992 u118 118),(R Z5164 u78 78),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2666,(R Z5587 u93 93),Z2666,Z2666⟩⟩,⟨⟨Z477,Z3849,(R Z7183 u16 16),Z477⟩,⟨(R Z1358 u94 94),(R Z4849 u93 93),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5247 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R Z5735 u93 93),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3125 45),(R Z6274 u16 16),(R u65 Z32 65)⟩,⟨Z758,Z4194,(R (R (R Z7396 u16 16) u64 64) u128 128),Z758⟩,⟨(R (R Z1624 u87 87) u93 93),Z4996,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2315 109),Z5409,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z188,Z3460,Z6750,Z188⟩,⟨Z996,Z4430,(R (R Z7649 u88 88) u92 92),Z996⟩,⟨Z1866,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2519 113),(R (R Z5522 u23 23) u87 87),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3680,(R Z6949 u92 92),(R Z352 u87 87)⟩,⟨Z1218,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1218,Z1218⟩,⟨Z2048,(R Z5187 u78 78),Z2048,Z2048⟩,⟨(R u49 Z2682 49),Z5610,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3882,(R Z7223 u118 118),Z512⟩,⟨(R Z1411 u92 92),Z4872,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2202,Z5276,Z2202,Z2202⟩,⟨(R u113 Z2934 113),Z5761,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3235 u64 64),(R Z6388 u118 118),(R u65 Z66 65)⟩,⟨(R Z824 u78 78),Z4268,(R Z7429 u88 88),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5016,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2336 45),Z5438,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,(R (R Z6792 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1019,(R Z4514 u93 93),(R (R Z7682 u88 88) u118 118),Z1019⟩,⟨Z1889,(R Z5121 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2558 113),(R (R (R Z5541 u23 23) u87 87) u93 93),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z380,Z3739,Z7022,Z380⟩,⟨Z1284,Z4783,Z1284,Z1284⟩,⟨Z2064,Z5209,Z2064,Z2064⟩,⟨(R Z2760 u62 62),Z5646,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4020,Z7278,(R u107 Z557 107)⟩,⟨Z1428,(R Z4917 u78 78),Z1428,Z1428⟩,⟨(R u107 Z2226 107),Z5302,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z2984 126),Z5782,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,(R (R (R Z6568 u64 64) u92 92) u128 128),(R u65 Z118 65)⟩,⟨Z906,Z4341,(R (R (R Z7485 u64 64) u118 118) u128 128),Z906⟩,⟨Z1780,(R Z5057 u78 78),Z1780,Z1780⟩,⟨Z2435,Z5474,Z2435,Z2435⟩⟩,⟨⟨Z276,Z3579,Z6863,Z276⟩,⟨(R (R Z1094 u87 87) u93 93),Z4574,(R (R (R Z7758 u64 64) u92 92) u128 128),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1956,(R (R Z5143 u78 78) u93 93),Z1956,Z1956⟩,⟨Z2633,(R (R Z5565 u23 23) u87 87),Z2633,Z2633⟩⟩,⟨⟨Z406,Z3794,(R Z7112 u88 88),Z406⟩,⟨Z1317,Z4810,Z1317,Z1317⟩,⟨Z2086,(R (R Z5227 u23 23) u87 87),Z2086,Z2086⟩,⟨(R Z2835 u87 87),Z5693,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z604,Z4104,(R (R (R Z7331 u16 16) u64 64) u128 128),Z604⟩,⟨(R u30 Z1473 30),(R (R Z4938 u23 23) u87 87),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2244 43),Z5342,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3031 107),Z5842,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3092,(R Z6156 u118 118),(R u65 Z20 65)⟩,⟨(R u30 Z688 30),(R Z4156 u78 78),(R Z7378 u16 16),(R u30 Z688 30)⟩,⟨Z1584,(R (R Z4975 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2299 45),Z5390,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z175,Z3412,(R Z6715 u16 16),Z175⟩,⟨(R Z983 u87 87),(R (R Z4392 u23 23) u87 87),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z983 u87 87)⟩,⟨Z1843,(R Z5082 u78 78),Z1843,Z1843⟩,⟨(R u113 Z2507 113),(R (R Z5509 u23 23) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z328,Z3641,(R (R Z6916 u64 64) u128 128),Z328⟩,⟨(R (R Z1142 u88 88) u94 94),Z4680,(R Z7837 u118 118),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1996,(R Z5168 u78 78),Z1996,Z1996⟩,⟨Z2670,Z5595,Z2670,Z2670⟩⟩,⟨⟨Z488,Z3860,(R Z7190 u88 88),Z488⟩,⟨Z1381,(R Z4855 u93 93),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5255,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z5743 u93 93),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R u109 Z3139 109) 126),(R Z6288 u16 16),(R u1 Z38 1)⟩,⟨Z775,Z4206,Z7405,Z775⟩,⟨(R u30 Z1636 30),(R Z5003 u93 93),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2320 109),(R (R Z5419 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z192,Z3465,Z6761,Z192⟩,⟨Z1000,Z4448,(R Z7667 u88 88),Z1000⟩,⟨Z1874,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1874,Z1874⟩,⟨(R u49 Z2526 49),(R (R Z5527 u23 23) u87 87),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z3688,(R (R Z6970 u64 64) u128 128),Z357⟩,⟨(R Z1222 u23 23),(R Z4760 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2052,Z5195,Z2052,Z2052⟩,⟨(R u49 Z2694 49),Z5616,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3886,(R Z7231 u88 88),(R u43 Z522 43)⟩,⟨Z1416,(R Z4904 u78 78),Z1416,Z1416⟩,⟨Z2206,Z5284,Z2206,Z2206⟩,⟨Z2949,Z5765,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3255,(R (R Z6456 u88 88) u92 92),(R u65 Z70 65)⟩,⟨(R Z829 u78 78),Z4312,Z7438,(R Z829 u78 78)⟩,⟨Z1744,Z5024,Z1744,Z1744⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5445,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z249,Z3545,(R (R Z6805 u64 64) u128 128),Z249⟩,⟨(R (R Z1037 u88 88) u92 92),Z4554,(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z1899 45),(R (R Z5127 u78 78) u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2588 49),(R (R Z5545 u23 23) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z386,Z3759,(R (R Z7035 u64 64) u128 128),Z386⟩,⟨Z1304,Z4791,Z1304,Z1304⟩,⟨Z2068,Z5214,Z2068,Z2068⟩,⟨Z2792,(R Z5658 u93 93),Z2792,Z2792⟩⟩,⟨⟨Z573,(R Z4052 u78 78),(R (R Z7291 u64 64) u128 128),Z573⟩,⟨Z1432,Z4922,Z1432,Z1432⟩,⟨(R u107 Z2230 107),Z5307,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2988,Z5791,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,(R Z6638 u118 118),(R u65 Z128 65)⟩,⟨Z922,Z4357,(R Z7507 u88 88),Z922⟩,⟨(R u43 Z1789 43),(R (R Z5062 u78 78) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5480,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3591,(R (R Z6877 u64 64) u128 128),Z286⟩,⟨Z1098,Z4587,(R (R (R Z7767 u64 64) u92 92) u128 128),Z1098⟩,⟨Z1964,(R Z5148 u78 78),Z1964,Z1964⟩,⟨Z2645,(R (R Z5569 u23 23) u87 87),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R Z7134 u92 92),(R u65 Z437 65)⟩,⟨Z1321,(R (R (R Z4815 u23 23) u87 87) u93 93),Z1321,Z1321⟩,⟨Z2090,(R (R Z5231 u23 23) u87 87),Z2090,Z2090⟩,⟨(R Z2839 u87 87),Z5704,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z613,Z4120,(R (R Z7337 u16 16) u88 88),Z613⟩,⟨(R u30 Z1522 30),(R (R Z4952 u23 23) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2248 43),Z5362,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3041 107),Z5859,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3102 u92 92),(R Z6244 u16 16),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R Z4168 u78 78),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z747 u16 16)⟩,⟨Z1604,(R Z4980 u93 93),Z1604,Z1604⟩,⟨(R u45 Z2307 45),Z5396,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z179,Z3434,Z6723,Z179⟩,⟨(R Z988 u87 87),(R (R Z4403 u23 23) u87 87),(R (R Z7633 u88 88) u92 92),(R Z988 u87 87)⟩,⟨Z1853,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2511 113),(R (R Z5513 u23 23) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z335,Z3654,(R Z6924 u16 16),Z335⟩,⟨(R (R Z1146 u94 94) u118 118),Z4720,(R (R (R Z7845 u64 64) u118 118) u128 128),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2018,(R Z5173 u78 78),Z2018,Z2018⟩,⟨Z2674,(R Z5600 u93 93),Z2674,Z2674⟩⟩,⟨⟨Z500,Z3864,(R Z7198 u118 118),Z500⟩,⟨Z1385,Z4861,Z1385,Z1385⟩,⟨Z2173,(R Z5262 u93 93),Z2173,Z2173⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R Z5751 u93 93),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u126 (R (R Z3206 u94 94) u118 118) 126) u128 128),Z6296,(R u1 Z42 1)⟩,⟨Z810,Z4224,Z7412,Z810⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5007 u93 93),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2326 109),(R (R Z5423 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3491,(R Z6768 u16 16),(R u1 Z201 1)⟩,⟨Z1004,Z4468,(R (R Z7674 u88 88) u118 118),Z1004⟩,⟨Z1880,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1880,Z1880⟩,⟨(R u49 Z2530 49),(R (R (R Z5532 u23 23) u87 87) u93 93),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z365,Z3712,(R (R (R Z6981 u64 64) u88 88) u128 128),Z365⟩,⟨Z1227,Z4768,Z1227,Z1227⟩,⟨Z2056,Z5199,Z2056,Z2056⟩,⟨(R u113 Z2725 113),Z5627,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3989,Z7242,(R u43 Z532 43)⟩,⟨Z1420,(R Z4909 u78 78),Z1420,Z1420⟩,⟨(R u43 Z2214 43),Z5291,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2971 u62 62),Z5770,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3262 u128 128),(R Z6476 u88 88),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4322,(R Z7447 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z5039,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5450,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z262,Z3553,(R Z6824 u88 88),Z262⟩,⟨(R (R Z1041 u88 88) u92 92),Z4561,(R (R Z7731 u64 64) u128 128),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1918 109),(R Z5131 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R (R Z5550 u23 23) u87 87),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z394,Z3763,(R Z7062 u16 16),Z394⟩,⟨(R u30 Z1308 30),Z4798,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2078,Z5218,Z2078,Z2078⟩,⟨Z2815,Z5664,Z2815,Z2815⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4068 u23 23) u87 87),(R Z7302 u16 16),(R Z588 u16 16)⟩,⟨Z1436,(R Z4926 u93 93),Z1436,Z1436⟩,⟨(R u107 Z2235 107),(R (R Z5327 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2996,Z5802,Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z146,Z3353,Z6662,Z146⟩,⟨Z927,(R (R Z4370 u23 23) u87 87),(R Z7526 u92 92),Z927⟩,⟨Z1807,(R Z5067 u78 78),Z1807,Z1807⟩,⟨(R Z2482 u128 128),Z5487,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3604,(R Z6885 u16 16),(R Z295 u78 78)⟩,⟨(R u30 Z1103 30),Z4600,Z7803,(R u30 Z1103 30)⟩,⟨Z1969,(R Z5152 u78 78),Z1969,Z1969⟩,⟨Z2651,(R (R Z5574 u23 23) u87 87),Z2651,Z2651⟩⟩,⟨⟨Z455,Z3822,Z7152,Z455⟩,⟨(R u30 Z1326 30),(R (R Z4822 u23 23) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2094,(R Z5236 u93 93),Z2094,Z2094⟩,⟨Z2844,(R Z5710 u93 93),Z2844,Z2844⟩⟩,⟨⟨(R Z617 u92 92),(R Z4130 u78 78),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z617 u92 92)⟩,⟨(R u30 Z1533 30),Z4960,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u43 Z2252 43),(R Z5368 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3047,(R Z5992 u92 92),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3117 45),(R (R Z6254 u16 16) u92 92),(R u65 Z28 65)⟩,⟨Z751,(R Z4186 u78 78),(R (R (R Z7391 u16 16) u64 64) u128 128),Z751⟩,⟨(R (R Z1619 u87 87) u93 93),Z4988,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 Z2311 45),Z5402,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z184,Z3451,(R Z6736 u88 88),Z184⟩,⟨Z992,(R (R Z4417 u23 23) u87 87),(R (R (R Z7642 u64 64) u88 88) u128 128),Z992⟩,⟨Z1860,(R Z5094 u78 78),Z1860,Z1860⟩,⟨(R u113 Z2515 113),(R (R Z5517 u23 23) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z348,Z3670,(R Z6934 u88 88),Z348⟩,⟨Z1214,(R Z4740 u93 93),Z1214,Z1214⟩,⟨Z2043,(R Z5180 u78 78),Z2043,Z2043⟩,⟨Z2678,(R Z5605 u93 93),Z2678,Z2678⟩⟩,⟨⟨(R Z507 u78 78),Z3870,Z7208,(R Z507 u78 78)⟩,⟨Z1403,Z4867,Z1403,Z1403⟩,⟨Z2178,(R Z5267 u93 93),Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z5756,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6336 u118 118),(R u65 Z62 65)⟩,⟨Z820,Z4240,(R Z7423 u88 88),Z820⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5012,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2330 45),(R (R Z5427 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R (R (R Z6778 u16 16) u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1008,Z4484,(R (R Z7678 u88 88) u118 118),Z1008⟩,⟨Z1885,(R (R Z5116 u78 78) u93 93),Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R (R (R Z5536 u23 23) u87 87) u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3722,(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z375 u16 16)⟩,⟨Z1276,(R Z4773 u93 93),Z1276,Z1276⟩,⟨Z2060,Z5203,Z2060,Z2060⟩,⟨(R Z2756 u62 62),Z5640,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4004,(R Z7254 u92 92),(R u107 Z548 107)⟩,⟨Z1424,(R Z4913 u78 78),Z1424,Z1424⟩,⟨(R u43 Z2222 43),Z5297,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2978 126),Z5776,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3321,(R Z6540 u92 92),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4334,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z5047,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5460 u93 93),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z269,Z3572,(R (R (R Z6847 u64 64) u92 92) u128 128),Z269⟩,⟨(R (R Z1089 u87 87) u93 93),Z4568,(R Z7748 u92 92),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 Z1931 109),(R Z5137 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R (R Z5558 u23 23) u87 87),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3769,(R Z7083 u88 88),(R Z402 u88 88)⟩,⟨(R u30 Z1312 30),Z4804,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2082,(R (R Z5223 u23 23) u87 87),Z2082,Z2082⟩,⟨Z2821,Z5668,Z2821,Z2821⟩⟩,⟨⟨Z592,Z4084,(R (R Z7310 u16 16) u92 92),Z592⟩,⟨(R u30 Z1468 30),Z4932,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2239 107),(R (R Z5333 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3007 43),Z5825,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z158,Z3378,(R Z6676 u118 118),Z158⟩,⟨Z933,(R (R (R Z4378 u23 23) u87 87) u93 93),(R (R Z7560 u64 64) u128 128),Z933⟩,⟨(R u107 Z1827 107),(R Z5072 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2486 u128 128),Z5494,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z300,Z3618,Z6895,Z300⟩,⟨Z1108,Z4624,Z7820,Z1108⟩,⟨Z1982,(R Z5158 u78 78),Z1982,Z1982⟩,⟨Z2662,(R (R Z5580 u23 23) u87 87),Z2662,Z2662⟩⟩,⟨⟨Z466,Z3830,(R (R (R Z7169 u64 64) u118 118) u128 128),Z466⟩,⟨Z1353,(R Z4827 u93 93),Z1353,Z1353⟩,⟨Z2098,Z5241,Z2098,Z2098⟩,⟨Z2852,(R Z5716 u93 93),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7354 u16 16) u92 92),(R u45 Z627 45)⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z4966 u23 23) u87 87),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u107 Z2272 107),Z5375,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3061,(R (R Z6025 u64 64) u128 128),Z3061,Z3061⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36117 ok36117)
