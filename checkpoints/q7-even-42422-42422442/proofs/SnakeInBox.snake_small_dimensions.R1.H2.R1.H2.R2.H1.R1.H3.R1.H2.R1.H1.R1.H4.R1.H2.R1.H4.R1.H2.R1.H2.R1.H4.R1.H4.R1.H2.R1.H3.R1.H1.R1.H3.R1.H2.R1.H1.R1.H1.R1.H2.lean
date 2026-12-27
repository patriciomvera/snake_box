import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s39096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114833147) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 123156846370912) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 11811668016) (lf 15101305045) (lf 15101305045))) (node (node (lf 11342520455) (lf 3260675) (lf 11342520455) (lf 11342520455)) (node (lf 31339370061833) (lf 1080958478770372632) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455614601) (lf 116562057658446) (lf 114912455614601) (lf 114912455614601)) (lf 15638241445)) (node (node (lf 9597722761) (lf 3309875) (lf 9597722761) (lf 9597722761)) (node (lf 16040419471) (lf 927847081589604380) (lf 16040419471) (lf 16040419471)) (node (lf 131405532684431) (lf 8560036922513145774088) (lf 131405532684431) (lf 131405532684431)) (lf 13429788193594314408036)) (node (node (lf 2080579607) (lf 3309923) (lf 2080579607) (lf 2080579607)) (node (lf 101716973740181) (lf 9297996775047603634216) (lf 101716973740181) (lf 101716973740181)) (node (lf 680007) (lf 11946688562) (lf 680007) (lf 680007)) (lf 141303419363565))) (node (node (node (lf 1597579) (lf 14020088513050675347548) (lf 1597579) (lf 1597579)) (node (lf 10773132748219717271556) (lf 1144016568389681187) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1597507) (lf 7600959383852160712768) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 107764488110136) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033271307) (lf 3326221) (lf 5033271307) (lf 5033271307)) (node (lf 128104447385737) (lf 112160387203096) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996939) (lf 138554572243056) (lf 5167996939) (lf 5167996939)) (lf 15638257831)) (node (node (lf 14027071625) (lf 3440961) (lf 14027071625) (lf 14027071625)) (node (lf 11879686313) (lf 13690830876) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192777) (lf 101164465455116) (lf 62128917192777) (lf 62128917192777)) (lf 139104127590573)) (node (node (lf 10330573011789929414664) (lf 3408241) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416606359) (lf 123156577386536) (lf 12416606359) (lf 12416606359)) (node (lf 2023623) (lf 936856485370658884) (lf 2023623) (lf 2023623)) (lf 141303419117745))) (node (node (node (lf 11074084997) (lf 14093884496544365527102) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 14227767363) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 123158187999296) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 127556503011396) (lf 876647) (lf 876647))) (node (node (lf 1206980094170578948) (lf 3440925) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12550774955) (lf 918821190502694940) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 936845485086998576) (lf 44535388872717) (lf 44535388872717)) (lf 128108608430249)) (node (node (lf 12013723795) (lf 3391821) (lf 12013723795) (lf 12013723795)) (node (lf 12953460905) (lf 810742501530304542) (lf 12953460905) (lf 12953460905)) (node (lf 15101206733) (lf 93468420816916) (lf 15101206733) (lf 15101206733)) (lf 13503584177088541573198)) (node (node (lf 1946378251) (lf 3383707) (lf 1946378251) (lf 1946378251)) (node (lf 35737953443865) (lf 1080976072298594380) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 96768029491236) (lf 14564270233) (lf 14564270233)) (lf 68727329415221))) (node (node (node (lf 11208417415) (lf 141304358904001) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 711652306021744664) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 9298113886230101524552) (lf 13893165191) (lf 13893165191)) (node (lf 1597603) (lf 17181818990) (lf 1597603) (lf 1597603))) (node (node (lf 43432789794823) (lf 3211559) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304007577741) (lf 113261241024540) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 2097375) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7181262891)) (node (node (lf 83418980840616371454885892) (lf 3359063) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 133603213598867) (lf 8265096195010743402526) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632900) (lf 936838893184614436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372026984762366017742)) (node (node (lf 10478164980977407000588) (lf 286748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957909018) (lf 112162266251316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728667) (lf 8560118003799113007142) (lf 1728667) (lf 1728667)) (lf 1103514964915290292)))) (node (node (node (node (lf 155655) (lf 17114816755) (lf 155655) (lf 155655)) (node (lf 15100813465) (lf 1409091) (lf 15100813465) (lf 15100813465)) (node (lf 175926223028272) (lf 9298086856935755857978) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353237) (lf 134152230699056) (lf 16980353237) (lf 16980353237))) (node (node (lf 10268778629) (lf 3350935) (lf 10268778629) (lf 10268778629)) (node (lf 97318121824421) (lf 9371756720948718764056) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 138552290541646) (lf 128106595131529) (lf 128106595131529)) (lf 16443547845)) (node (node (lf 10805698697) (lf 3211577) (lf 10805698697) (lf 10805698697)) (node (lf 1071953479747289230) (lf 12885426204) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125265038) (lf 1153018270757289992) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057873101)) (node (node (lf 10268893331) (lf 3228009) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573461) (lf 8855301938875533361192) (lf 134702322573461) (lf 134702322573461)) (node (lf 778263) (lf 1310782) (lf 778263) (lf 778263)) (lf 132507192074449))) (node (node (node (lf 872488965) (lf 139105067245805) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 13087801408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 8855355995265201438784) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 17181376568) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3293455) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160329) (lf 116558433779736) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 1004393985495842824) (lf 13758980235) (lf 13758980235)) (lf 15503777959)) (node (node (lf 936836692953890952) (lf 3547567) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 12953460905) (lf 1008922871206674460) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573325) (lf 81373390077966) (lf 123709085573325) (lf 123709085573325)) (lf 9298240007368016167084)) (node (node (lf 101715631349909) (lf 3178869) (lf 101715631349909) (lf 101715631349909)) (node (lf 12013854871) (lf 837768498280611892) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 1062963872007028816) (lf 1777753) (lf 1777753)) (lf 9445818464107209818288))) (node (node (node (lf 13221601413) (lf 141304358985967) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368224616482) (lf 15033172035) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8412670172896167502018) (lf 138551351017536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 127557308317776) (lf 1925349) (lf 1925349))) (node (node (lf 9887797112474035109892) (lf 3359007) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 129205167038635) (lf 10603446300) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344237589254090412032012) (lf 13154017348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132506789159081)) (node (node (lf 15944596496403) (lf 3408207) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 11544018974) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 101165002326036) (lf 16174948553) (lf 16174948553)) (lf 140203907735783)) (node (node (lf 3959676955) (lf 3506559) (lf 3959676955) (lf 3959676955)) (node (lf 12953526453) (lf 1080980470345105492) (lf 12953526453) (lf 12953526453)) (node (lf 1007691) (lf 101166076067876) (lf 1007691) (lf 1007691)) (lf 13724936101522781798452))) (node (node (node (lf 22541666164743) (lf 141304224555201) (lf 22541666164743) (lf 22541666164743)) (node (lf 31339370061863) (lf 927825091356753944) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874309) (lf 138551887888456) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 140751447654462) (lf 7852597349) (lf 7852597349))) (node (node (lf 1216014782356905990) (lf 3326247) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8707655931444491223180) (lf 1409052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 738678308946083848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726059)) (node (node (lf 99516071190661) (lf 3539291) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 123155906297886) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771141) (lf 11141382182) (lf 134704738771141) (lf 134704738771141)) (lf 62129856946225)) (node (node (lf 10551960982613777399830) (lf 954849988058570782) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816283967642) (lf 9298113875234985246772) (lf 102816283967642) (lf 102816283967642)) (node (lf 9224371956932425629850) (lf 17181229094) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523800679)))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 12080144436) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 123157785346106) (lf 141300197695665) (lf 141300197695665)) (node (lf 1040479) (lf 8781587024572645507120) (lf 1040479) (lf 1040479))) (node (node (lf 110512261111941) (lf 3211529) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289447) (lf 9371783742546483036184) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 131955623329876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449944167)) (node (node (lf 14027071631) (lf 3359035) (lf 14027071631) (lf 14027071631)) (node (lf 1450033) (lf 927851479636181020) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 114358336749576) (lf 53331750412365) (lf 53331750412365)) (lf 130307900154029)) (node (node (lf 10671546515) (lf 3195245) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 9371846801737359360040) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 15839002732) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132507191877809))) (node (node (node (lf 1409392645) (lf 1153060609606975708) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 13422362691) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 8265069192104676802624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 1153049060304551992) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10403045515) (lf 3277077) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 96767761342512) (lf 1679437) (lf 1679437)) (lf 62129453998121)) (node (node (lf 936845490254872712) (lf 3260741) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 16174817457) (lf 15033171996) (lf 16174817457) (lf 16174817457)) (node (lf 14027448521) (lf 10738630676) (lf 14027448521) (lf 14027448521)) (lf 9298240007367613317292)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135252279705750) (lf 1080962878159061044) (lf 135252279705750) (lf 135252279705750)) (node (lf 6510288969) (lf 140753058922600) (lf 6510288969) (lf 6510288969)) (lf 7852679219))) (node (node (node (lf 7231862348606289805445) (lf 1153061709118619870) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766215) (lf 16107724912) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 8855355999663247949896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 17181573200) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3490079) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292645) (lf 918826688060915740) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 15838576723) (lf 130305886871749) (lf 130305886871749)) (lf 1049465172316979368)) (node (node (lf 15944596496389) (lf 3211601) (lf 15944596496389) (lf 15944596496389)) (node (lf 12550840499) (lf 8855274911780210950174) (lf 12550840499) (lf 12550840499)) (node (lf 942163) (lf 134150351650836) (lf 942163) (lf 942163)) (lf 17114734831)) (node (node (lf 12550627475) (lf 10939990040) (lf 12550627475) (lf 12550627475)) (node (lf 12953526425) (lf 1144046258291196016) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 129753378816036) (lf 1827037) (lf 1827037)) (lf 134706483601589))) (node (node (node (lf 40134926082057) (lf 1157564759124213952) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 6641539518842936737816) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877828) (lf 113263388508236) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 1153049061915164752) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892706443) (lf 3309867) (lf 13892706443) (lf 13892706443)) (node (lf 11879669927) (lf 1144013269854748700) (lf 11879669927) (lf 11879669927)) (node (lf 61028197556295) (lf 1071944681372106760) (lf 61028197556295) (lf 61028197556295)) (lf 16846250155)) (node (node (lf 810731505810817156) (lf 3440993) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 138549069316126) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 801737501433020464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 62129722695761)) (node (node (lf 8191075032088930599054) (lf 10603749406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126002723126591642) (lf 131953475846196) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 114360618450986) (lf 8389402717) (lf 8389402717)) (lf 2089207)))) (node (node (node (node (lf 1138823) (lf 14020088513050675347548) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 12482723875) (lf 1351843) (lf 1351843)) (node (lf 140750441873584) (lf 9372026955618059157562) (lf 140750441873584) (lf 140750441873584)) (node (lf 2089183) (lf 129754318340146) (lf 2089183) (lf 2089183))) (node (node (lf 110512261243017) (lf 3178765) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 105563317338136) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 9298240000213807661152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449927719)) (node (node (lf 11879587981) (lf 3244351) (lf 11879587981) (lf 11879587981)) (node (lf 167133284016168) (lf 927853678659469340) (lf 167133284016168) (lf 167133284016168)) (node (lf 62128917192783) (lf 8707908112678497615880) (lf 62128917192783) (lf 62128917192783)) (lf 139104396091597)) (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (node (lf 9002839869819446395028) (lf 113260972589096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777815) (lf 107762877497406) (lf 1777815) (lf 1777815)) (lf 141303419347153))) (node (node (node (lf 4630683653) (lf 2089087) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 13825761358) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 8855392024062220468288) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397715736690848) (lf 15838576702) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 13624500363) (lf 3424537) (lf 13624500363) (lf 13624500363)) (node (lf 1342130966965346338) (lf 756691601501437980) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59928551710789) (lf 140752454991910) (lf 59928551710789) (lf 59928551710789)) (lf 13282160193960348811304)) (node (node (lf 10134659219) (lf 3408201) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 16912449564) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085556937) (lf 1071944682177413140) (lf 123709085556937) (lf 123709085556937)) (lf 69826572574799)) (node (node (lf 7969822190145161560200) (lf 3441021) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 12483657786) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 6789149506826970382372) (lf 14564368585) (lf 14564368585)) (lf 16846315699))) (node (node (node (lf 9597689991) (lf 141304359002353) (lf 9597689991) (lf 9597689991)) (node (lf 1368199) (lf 17046986878) (lf 1368199) (lf 1368199)) (node (lf 13893181639) (lf 8855365006862502707272) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 130857722298476) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3227941) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 98967589650460) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 16375513183) (lf 130306155323533) (lf 130306155323533)) (lf 7449976939)) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213615283) (lf 105563719991326) (lf 133603213615283) (lf 133603213615283)) (node (lf 1990867) (lf 747687708834709540) (lf 1990867) (lf 1990867)) (lf 140203773452495)) (node (node (lf 1279038238836817932) (lf 107212987154460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288604825) (lf 9297996781644673400884) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056415) (lf 6789194543922755797030) (lf 2056415) (lf 2056415)) (lf 134705544077493))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 92369177608216) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 131955086458956) (lf 114912455614661) (lf 114912455614661)) (lf 6778560549)) (node (node (lf 1302671) (lf 3244337) (lf 1302671) (lf 1302671)) (node (lf 16040468647) (lf 12482723868) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929432590) (lf 8560027915313891016712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727060930667)) (node (node (lf 954862087049461892) (lf 3539297) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987297813) (lf 98967321215016) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 936845490254381104) (lf 729171) (lf 729171)) (lf 13577312605488510992464)) (node (node (lf 999886538786652302) (lf 11274838056) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956063) (lf 7822284280641524072506) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 101166881374256) (lf 6241820701) (lf 6241820701)) (lf 8389615731))))) (node (node (node (node (node (lf 90117) (lf 16980599027) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 123158389948512) (lf 15100813471) (lf 15100813471)) (node (lf 35738356228145) (lf 109963645616186) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 114361021104176) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490004103) (lf 3293443) (lf 13490004103) (lf 13490004103)) (node (lf 57728186064937) (lf 11543969816) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035269) (lf 8855446074954330406990) (lf 128107132035269) (lf 128107132035269)) (lf 16443613413)) (node (node (lf 10805698701) (lf 3424565) (lf 10805698701) (lf 10805698701)) (node (lf 16040386703) (lf 954868679756480540) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297862) (lf 6789194527430081380360) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13429734148749317144652)) (node (node (lf 1677910023) (lf 3342691) (lf 1677910023) (lf 1677910023)) (node (lf 134702591025331) (lf 9371783751342576058408) (lf 134702591025331) (lf 134702591025331)) (node (lf 974931) (lf 12349341752) (lf 974931) (lf 974931)) (lf 132507192107217))) (node (node (node (lf 1335443) (lf 1711436585663037532) (lf 1335443) (lf 1335443)) (node (lf 10773348927599102173218) (lf 954868685058244672) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 565315) (lf 8855337980866691924032) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 127555697705016) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885804043) (lf 3162383) (lf 2885804043) (lf 2885804043)) (node (lf 101716705222793) (lf 113259898847256) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302214667) (lf 139654083887216) (lf 5302214667) (lf 5302214667)) (lf 16040911047)) (node (node (lf 14027202697) (lf 3473729) (lf 14027202697) (lf 14027202697)) (node (lf 12953460909) (lf 1008919572671741980) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078771784) (lf 1153022669072302092) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 130307497500845)) (node (node (lf 10330573028832560988180) (lf 3457393) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16577405107) (lf 131952670539816) (lf 16577405107) (lf 16577405107)) (node (lf 1630359) (lf 1062957274937262148) (lf 1630359) (lf 1630359)) (lf 9445818464107210014928))) (node (node (node (lf 13221568645) (lf 14093884494345342271550) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 14228676692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 131954281152576) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 129755526299716) (lf 843843) (lf 843843))) (node (node (lf 9887797112474035109892) (lf 3473693) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11611234443) (lf 954849988058529820) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 12348710968) (lf 59928820162573) (lf 59928820162573)) (lf 132506789388489)) (node (node (lf 12013756563) (lf 3457357) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607913) (lf 954857689606422558) (lf 132504104607913) (lf 132504104607913)) (node (lf 16174948557) (lf 96766955749396) (lf 16174948557) (lf 16174948557)) (lf 13503584177088541540430)) (node (node (lf 3959660571) (lf 3408255) (lf 3959660571) (lf 3959660571)) (node (lf 11511056563710483300376) (lf 13691617356) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761931) (lf 8560081973902582349860) (lf 761931) (lf 761931)) (lf 68727329300565))) (node (node (node (lf 13356032135) (lf 141304358772929) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 756688302966538264) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 8855446071655795523656) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 17181868148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1215988393071165446) (lf 3227943) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 130303739076749) (lf 116559775957020) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 140752455336016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040960235)) (node (node (lf 99516071190675) (lf 3359067) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061900174174208146) (lf 116558836432926) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762089264516544363790356) (lf 1044925284241702948) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1974385)) (node (node (lf 1279072873654419468) (lf 1335324) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11585104751532957843482) (lf 113261777895476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056395) (lf 1153022670817132582) (lf 2056395) (lf 2056395)) (lf 1135041811574325428)))) (node (node (node (node (lf 155659) (lf 17114816747) (lf 155659) (lf 155659)) (node (lf 123708011454617) (lf 1597612) (lf 123708011454617) (lf 123708011454617)) (node (lf 1441187619047669808) (lf 8265096210403906191418) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 17181311024) (lf 16980353229) (lf 16980353229))) (node (node (lf 11342520453) (lf 3514795) (lf 11342520453) (lf 11342520453)) (node (lf 101716168335525) (lf 7084387477402337886232) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668971721) (lf 139651802185806) (lf 128107668971721) (lf 128107668971721)) (lf 16443547813)) (node (node (lf 11879440521) (lf 3227961) (lf 11879440521) (lf 11879440521)) (node (lf 130853696258190) (lf 1135012667535654940) (lf 130853696258190) (lf 130853696258190)) (node (lf 8781650092016033906830) (lf 101164197019656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057873069)) (node (node (lf 10671562903) (lf 3309929) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 105564391079976) (lf 101716973625493) (lf 101716973625493)) (node (lf 974919) (lf 13154648132) (lf 974919) (lf 974919)) (lf 132507192074417))) (node (node (node (lf 1409359877) (lf 141304224719085) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 918844288233209928) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 1098979471933292600) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10403029131) (lf 3326223) (lf 10403029131) (lf 10403029131)) (node (lf 6789194545579406164104) (lf 9298113859841822457880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772278987) (lf 936823494854443016) (lf 15772278987) (lf 15772278987)) (lf 9076870068535266164902)) (node (node (lf 936845489046913160) (lf 3178821) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1450153) (lf 1080980466318344220) (lf 1450153) (lf 1450153)) (node (lf 14027448525) (lf 792721504877281294) (lf 14027448525) (lf 14027448525)) (lf 8855504637150434525356)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (node (lf 16577355943) (lf 918833291573428276) (lf 16577355943) (lf 16577355943)) (node (lf 6510288981) (lf 1098992669026058320) (lf 6510288981) (lf 6510288981)) (lf 9445818464106941382832))) (node (node (node (lf 11074183301) (lf 141304358953199) (lf 11074183301) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 15033983072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7822338331541218279556) (lf 139650862661696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 129756331606096) (lf 1990885) (lf 1990885))) (node (node (lf 1207006483456303108) (lf 3408159) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12550758539) (lf 1134993975837704220) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 13959323728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1080992019110461640)) (node (node (lf 46730922074131) (lf 3440975) (lf 46730922074131) (lf 46730922074131)) (node (lf 11289668610479358230546) (lf 7822230222052832739358) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 16175079633) (lf 9932619796) (lf 16175079633) (lf 16175079633)) (lf 132507192058063)) (node (node (lf 10671579283) (lf 3539327) (lf 10671579283) (lf 10671579283)) (node (lf 12416622761) (lf 14228488276) (lf 12416622761) (lf 12416622761)) (node (lf 614427) (lf 8560118002699601379364) (lf 614427) (lf 614427)) (lf 13724936101522781667380))) (node (node (node (lf 40133852209159) (lf 141303419248833) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786663433) (lf 1080947480969052184) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 139651399532616) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 140753461166142) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961593097067773902854) (lf 3162411) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1062946280693907596) (lf 139649520484380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 792721504474628104) (lf 1695823) (lf 1695823)) (lf 16846282987)) (node (node (lf 117108257235077) (lf 3318163) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864371) (lf 131951999451166) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771093) (lf 1044926383753330726) (lf 134704738771093) (lf 134704738771093)) (lf 62129856913489)) (node (node (lf 10551960982613777399822) (lf 954849988058832926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 137451504287914) (lf 9371900851529957670964) (lf 137451504287914) (lf 137451504287914)) (node (lf 1810525) (lf 1153035864956862502) (lf 1810525) (lf 1810525)) (lf 17114783987)))) (node (node (node (node (lf 1204357) (lf 9372081034555501134010) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 13087703092) (lf 319523) (lf 319523)) (node (lf 141300197695649) (lf 9371954898024021098554) (lf 141300197695649) (lf 141300197695649)) (node (lf 778271) (lf 8707908134668730171440) (lf 778271) (lf 778271))) (node (node (lf 11342651529) (lf 3227913) (lf 11342651529) (lf 11342651529)) (node (lf 128105521160359) (lf 7527136356769936703512) (lf 128105521160359) (lf 128105521160359)) (node (lf 7969930299079227113608) (lf 138552693194836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986815079)) (node (node (lf 10805682313) (lf 3391803) (lf 10805682313) (lf 10805682313)) (node (lf 62126769446953) (lf 1008916274136809500) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434573) (lf 127552476479496) (lf 62127843434573) (lf 62127843434573)) (lf 139104396091621)) (node (node (lf 1237139) (lf 3244397) (lf 1237139) (lf 1237139)) (node (lf 828761849185206420) (lf 8855355982071061905448) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827033) (lf 15973220462) (lf 1827033) (lf 1827033)) (lf 141303419347177))) (node (node (node (lf 2483134469) (lf 1153060609606910172) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 8855365002464456196160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 8781713129760258621496) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476787339) (lf 3293461) (lf 11476787339) (lf 11476787339)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388921925) (lf 1310803) (lf 44535388921925) (lf 44535388921925)) (lf 13282160193960349040680)) (node (node (lf 1204243) (lf 3293509) (lf 1204243) (lf 1204243)) (node (lf 1974449) (lf 1135030259721961500) (lf 1974449) (lf 1974449)) (node (lf 132506252353743) (lf 87970862841876) (lf 132506252353743) (lf 132506252353743)) (lf 1957999)) (node (node (lf 7969822190145161576596) (lf 3375485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1107986675349635222) (lf 12081004596) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288921) (lf 1071986464424575084) (lf 6510288921) (lf 6510288921)) (lf 7986896947))) (node (node (node (lf 1006706695) (lf 1153061709118554334) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 16912769148) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 129757942218856) (lf 1990887) (lf 1990887))) (node (node (lf 11610988677) (lf 3522847) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292621) (lf 1008898681950502940) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 15839420524) (lf 112713566560397) (lf 112713566560397)) (lf 1080992019110232232)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 102265185058846) (lf 12148170899) (lf 12148170899)) (node (lf 679955) (lf 17181081620) (lf 679955) (lf 679955)) (lf 16175194319)) (node (node (lf 12550627467) (lf 10201096216) (lf 12550627467) (lf 12550627467)) (node (lf 12416524441) (lf 16912842876) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 134151425392676) (lf 1810635) (lf 1810635)) (lf 139104664461525))) (node (node (node (lf 9740061028098481635332) (lf 1157564758318907584) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 7822131139562495524888) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 116561923440716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7315693605)) (node (node (lf 10671480967) (lf 3326251) (lf 10671480967) (lf 10671480967)) (node (lf 11879669903) (lf 864793387331960860) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 6125057697579801018376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15772246187)) (node (node (lf 954846693886673028) (lf 3473761) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638464533) (lf 139648580960286) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 828759099197292592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129722695729)) (node (node (lf 999887088878043286) (lf 13087522846) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1126002723126591642) (lf 138550545711156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321693) (lf 129753781469226) (lf 6510321693) (lf 6510321693)) (lf 2023655)))) (node (node (node (node (lf 1204359) (lf 1711436586065756268) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 12483584058) (lf 1368227) (lf 1368227)) (node (lf 140750441873568) (lf 138550948364346) (lf 140750441873568) (lf 140750441873568)) (node (lf 1826975) (lf 134152364916786) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793297612932) (lf 3195149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 9371810764144247308312) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 9372026976508780085344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040927463)) (node (node (lf 14027071629) (lf 3350935) (lf 14027071629) (lf 14027071629)) (node (lf 167133284139057) (lf 954875276826345500) (lf 167133284139057) (lf 167133284139057)) (node (lf 53331750395977) (lf 8781695088973470040072) (lf 53331750395977) (lf 53331750395977)) (lf 139104396091565)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 8265096200508301541416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023635) (lf 127554087092286) (lf 2023635) (lf 2023635)) (lf 141303419314385))) (node (node (node (lf 4630814725) (lf 69827243663423) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 13826023502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 116561118134336) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 16375513150) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3522841) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1342130965958639626) (lf 94568603435036) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 42336231399437) (lf 140752455024682) (lf 42336231399437) (lf 42336231399437)) (lf 13282160193960214593576)) (node (node (lf 10403094675) (lf 3424585) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 17046683676) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579145) (lf 1098966279941685268) (lf 132505178579145) (lf 132505178579145)) (lf 69826438291535)) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 12886310976) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368537) (lf 8560036937906308562980) (lf 14564368537) (lf 14564368537)) (lf 9224480056519836713138))) (node (node (node (lf 11208302727) (lf 141304359002337) (lf 11208302727) (lf 11208302727)) (node (lf 1892519) (lf 17046683715) (lf 1892519) (lf 1892519)) (node (lf 15503794375) (lf 113263120072776) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 134156257230956) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3309861) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125901) (lf 102266124582940) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 2097235) (lf 130306960629957) (lf 130306960629957)) (lf 7315742795)) (node (node (lf 46731190509573) (lf 3473749) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824083) (lf 109961766567966) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 792723705108496420) (lf 1728659) (lf 1728659)) (lf 17114718439)) (node (node (lf 10478164980977407000588) (lf 13087637532) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845361676440) (lf 8265006135112823734324) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826971) (lf 96768163708966) (lf 1826971) (lf 1826971)) (lf 1135041812513980628))) (node (node (node (lf 9740205152083657170950) (lf 3195139) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 31338833158153) (lf 837764098891923480) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 138552156323916) (lf 128106595147973) (lf 128106595147973)) (lf 15906709733)) (node (node (lf 13892837519) (lf 3309873) (lf 13892837519) (lf 13892837519)) (node (lf 16040468623) (lf 1144016568389681180) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644899552838074382) (lf 1153011673687425032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727060930661)) (node (node (lf 954862087250813060) (lf 3162467) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11363716797751741530132) (lf 7084387486198430908456) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729159) (lf 1044931881311469616) (lf 729159) (lf 729159)) (lf 13577312605488510795824)) (node (node (lf 10805829785) (lf 13087604776) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705567) (lf 8855301948771138011194) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 8560118009296671146032) (lf 8389369933) (lf 8389369933)) (lf 8389615723))))) (node (node (node (node (node (lf 155653) (lf 16980599019) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 1409059) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047669808) (lf 112162668904506) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 127555160834096) (lf 16980386013) (lf 16980386013))) (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128457) (lf 6862999526919656341528) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 123159127523406) (lf 114912455598217) (lf 114912455598217)) (lf 15906676933)) (node (node (lf 11879440525) (lf 3506485) (lf 11879440525) (lf 11879440525)) (node (lf 96768433111182) (lf 1008911876090232860) (lf 96768433111182) (lf 96768433111182)) (node (lf 8191291231262545068174) (lf 96766150443016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13429788191944845590604)) (node (node (lf 2080563219) (lf 3178857) (lf 2080563219) (lf 2080563219)) (node (lf 99517816152213) (lf 7600923341861002149928) (lf 99517816152213) (lf 99517816152213)) (node (lf 679959) (lf 1044936279357980728) (lf 679959) (lf 679959)) (lf 132507192107185))) (node (node (node (lf 1597587) (lf 141304224768245) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 129754720993336) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885902347) (lf 3211535) (lf 2885902347) (lf 2885902347)) (node (lf 128105521225897) (lf 8265096191712208519192) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893214411) (lf 139654889193596) (lf 13893214411) (lf 13893214411)) (lf 16040911015)) (node (node (lf 14027202721) (lf 3506497) (lf 14027202721) (lf 14027202721)) (node (lf 1450157) (lf 1080977167783411740) (lf 1450157) (lf 1450157)) (node (lf 12396716473473078755400) (lf 129751768203276) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 139104127393965)) (node (node (lf 10330573028832560988168) (lf 3482023) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416508055) (lf 138549740404776) (lf 12416508055) (lf 12416508055)) (node (lf 2023575) (lf 1071964474192019524) (lf 2023575) (lf 2023575)) (lf 9445818464107210014896))) (node (node (node (lf 10000375941) (lf 115457101795695841518534718) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 15033172003) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 9298239982621621616704) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 134153572876356) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1207006482449645572) (lf 3490077) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 15772000427) (lf 1008893184392282140) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 936849883133509688) (lf 59928551661581) (lf 59928551661581)) (lf 132506789388457)) (node (node (lf 7748434236364146507923) (lf 3490125) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686377) (lf 1008900885134966814) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353737) (lf 1153018271562596372) (lf 132506252353737) (lf 132506252353737)) (lf 140203907735787)) (node (node (lf 2080595987) (lf 3441023) (lf 2080595987) (lf 2080595987)) (node (lf 1405158271937314856) (lf 1080977171810222158) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1007709) (lf 1153018272636338212) (lf 1007709) (lf 1007709)) (lf 68727329300533))) (node (node (node (lf 7305658333200028598407) (lf 141304224686305) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 837753097467166744) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1044949469739221054) (lf 1876069) (lf 1876069))) (node (node (lf 1216014781350232070) (lf 3260711) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 792728653582860428) (lf 123156845821980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 140753059438696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846266603)) (node (node (lf 117108257235091) (lf 3391835) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 9298113863140357341214) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 792724804620124198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856946281)) (node (node (lf 1302559) (lf 548892) (lf 1302559) (lf 1302559)) (node (lf 11585104749883086422042) (lf 8855392017465150701620) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1663131) (lf 127554489745446) (lf 1663131) (lf 1663131)) (lf 2023543)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816699) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 12080021539) (lf 15101075617) (lf 15101075617)) (node (lf 175926222979120) (lf 116560715481146) (lf 175926222979120) (lf 175926222979120)) (node (lf 794719) (lf 936845484885524528) (lf 794719) (lf 794719))) (node (node (lf 13490004101) (lf 3547567) (lf 13490004101) (lf 13490004101)) (node (lf 92919941079177) (lf 7822257240352062128152) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 123159530176596) (lf 128107132035209) (lf 128107132035209)) (lf 15369543845)) (node (node (lf 14026924169) (lf 3277113) (lf 14026924169) (lf 14026924169)) (node (lf 130853696225422) (lf 1144019866924613660) (lf 130853696225422) (lf 130853696225422)) (node (lf 1712209) (lf 1153022668803866632) (lf 1712209) (lf 1712209)) (lf 139104127639757)) (node (node (lf 10268893319) (lf 3342697) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 8855337967672552390696) (lf 134702591025317) (lf 134702591025317)) (node (lf 581655) (lf 13959954512) (lf 581655) (lf 581655)) (lf 141303419363537))) (node (node (node (lf 2483101701) (lf 9445872513900345131228) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 927851487487967304) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 9298077853035035983936) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 1153035866164822072) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476770955) (lf 3424531) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 9371900836136794882072) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893197963) (lf 140752454778892) (lf 13893197963) (lf 13893197963)) (lf 1908841)) (node (node (lf 936845490254889100) (lf 3195205) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 16174686377) (lf 14227767324) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573321) (lf 129751902421006) (lf 123709085573321) (lf 123709085573321)) (lf 9298240007368015970476)) (node (node (lf 119309428072601) (lf 3449251) (lf 119309428072601) (lf 119309428072601)) (node (lf 101167016493206) (lf 927840490828185652) (lf 101167016493206) (lf 101167016493206)) (node (lf 5973385289) (lf 1062977066146562152) (lf 5973385289) (lf 5973385289)) (lf 9445818463007429755056))) (node (node (node (lf 13221666949) (lf 140204578889967) (lf 13221666949) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 16107044899) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 7600977402648716738632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 130855843250256) (lf 1876163) (lf 1876163))) (node (node (lf 11610988683) (lf 3440927) (lf 11610988683) (lf 11610988683)) (node (lf 15772115115) (lf 1144001175226662940) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939107644646129676) (lf 14161674320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1080992019110461608)) (node (node (lf 46731190509587) (lf 3457359) (lf 46731190509587) (lf 46731190509587)) (node (lf 11289920815357093109794) (lf 98966650126366) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 8855446076609906966728) (lf 129752305074196) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16175194343)) (node (node (lf 10671579275) (lf 1597475) (lf 10671579275) (lf 10671579275)) (node (lf 12416622745) (lf 15033794656) (lf 12416622745) (lf 12416622745)) (node (lf 1007643) (lf 1153022670682914852) (lf 1007643) (lf 1007643)) (lf 139104664576213))) (node (node (node (lf 22541666164741) (lf 1157564759124345056) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727649128487) (lf 10200776728) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 8265069198701746569292) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1153035866970128452) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 3195179) (lf 10671480971) (lf 10671480971)) (node (lf 1062944631225090188) (lf 864790088797028380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139599) (lf 10738532360) (lf 44535523139599) (lf 44535523139599)) (lf 16040943819)) (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 9298239963929923944478) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 11409817642) (lf 134704470204565) (lf 134704470204565)) (lf 62129856913457)) (node (node (lf 10551960982613777367054) (lf 10603487262) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 137451504287898) (lf 123157382692916) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510321749) (lf 8707908129171172032550) (lf 6510321749) (lf 6510321749)) (lf 2023667)))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 864793393975787578) (lf 352291) (lf 352291)) (node (lf 141300197630113) (lf 131953878499386) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843423) (lf 1153049059767681072) (lf 1843423) (lf 1843423))) (node (node (lf 13490135177) (lf 3293449) (lf 13490135177) (lf 13490135177)) (node (lf 128104447402121) (lf 7600923333064909127704) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 139652204838996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7047274567)) (node (node (lf 11879424137) (lf 3506491) (lf 11879424137) (lf 11879424137)) (node (lf 167130062790696) (lf 1080973869248479260) (lf 167130062790696) (lf 167130062790696)) (node (lf 53331750412361) (lf 129751499767816) (lf 53331750412361) (lf 53331750412361)) (lf 132507057823949)) (node (node (lf 10671546503) (lf 3309933) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319140) (lf 112161460944936) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777863) (lf 16375873652) (lf 1777863) (lf 1777863)) (lf 132507057856721))) (node (node (node (lf 4630618117) (lf 1139548161054703836) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 927853686511222860) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 113262583201856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191840) (lf 1153051259327840312) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13624270987) (lf 3375385) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 1310815) (lf 59928820162635) (lf 59928820162635)) (lf 108807456308923179341512744)) (node (node (lf 3422724115) (lf 3342661) (lf 3422724115) (lf 3422724115)) (node (lf 106114751766697) (lf 1144037459110920220) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101206735) (lf 936836693356052500) (lf 15101206735) (lf 15101206735)) (lf 62129856929871)) (node (node (lf 7969822186296669536392) (lf 3391869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135252279607446) (lf 1135006073687605300) (lf 135252279607446) (lf 135252279607446)) (node (lf 5973286937) (lf 140753327358060) (lf 5973286937) (lf 5973286937)) (lf 16846332147))) (node (node (node (lf 2617319431) (lf 1153061708850118878) (lf 2617319431) (lf 2617319431)) (node (lf 11342766215) (lf 16913031292) (lf 11342766215) (lf 11342766215)) (node (lf 5302198343) (lf 7822347338732888768584) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 134155988795496) (lf 1892547) (lf 1892547))) (node (node (lf 13758472325) (lf 3178789) (lf 13758472325) (lf 13758472325)) (node (lf 130304007577771) (lf 1080956277062172700) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 15839518828) (lf 130306155323589) (lf 130306155323589)) (lf 1080992018976014504)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 9297996769550045495326) (lf 16308936883) (lf 16308936883)) (node (lf 1745107) (lf 7674728321559367811092) (lf 1745107) (lf 1745107)) (lf 140203773485263)) (node (node (lf 837756402512576650) (lf 13087473688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288703129) (lf 17047060606) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 17181212708) (lf 2056413) (lf 2056413)) (lf 139104664461493))) (node (node (node (lf 9740205143286557491204) (lf 1157563658807279808) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339370061861) (lf 86871619387416) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877768) (lf 8855446073854818779212) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7852564549)) (node (node (lf 1171591) (lf 3178801) (lf 1171591) (lf 1171591)) (node (lf 16040468651) (lf 954865381221548060) (lf 16040468651) (lf 16040468651)) (node (lf 100948774286038799349235726) (lf 6493992579054663139336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9224444023324234301610)) (node (node (lf 954862087250813074) (lf 3490145) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864357) (lf 11544100904) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 11812470832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129722499121)) (node (node (lf 999887088878043278) (lf 1080956277062393896) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 35738356244511) (lf 139650057355316) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 17181261866) (lf 6241820749) (lf 6241820749)) (lf 2056315)))) (node (node (node (node (lf 1204363) (lf 1711436586065756252) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 12482797626) (lf 1400995) (lf 1400995)) (node (lf 140750441808032) (lf 139650460008506) (lf 140750441808032) (lf 140750441808032)) (node (lf 1843297) (lf 17181327410) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3244301) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 8265042148516679974936) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (lf 16577798375)) (node (node (lf 14027202701) (lf 3375425) (lf 14027202701) (lf 14027202701)) (node (lf 1369155863667154984) (lf 1008918473160097820) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843418185) (lf 10738565132) (lf 62127843418185) (lf 62127843418185)) (lf 132507057627309)) (node (node (lf 31337759285257) (lf 3342703) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098979476296204436) (lf 116559507521576) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728663) (lf 130852622024766) (lf 1728663) (lf 1728663)) (lf 141303419314353))) (node (node (node (lf 9463472261) (lf 14093884496544902529118) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 14227767331) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377215173) (lf 9371900858127027437632) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 2097214) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3375389) (lf 1155085) (lf 1155085)) (node (lf 10994736881380117200906) (lf 837756396002066460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710733) (lf 11811840048) (lf 59928551710733) (lf 59928551710733)) (lf 132506789404873)) (node (node (lf 12013707411) (lf 3539273) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 6862945487022662680606) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027432137) (lf 140748226986004) (lf 14027432137) (lf 14027432137)) (lf 13503584177088541573222)) (node (node (lf 2080612379) (lf 3539325) (lf 2080612379) (lf 2080612379)) (node (lf 35737953542169) (lf 13423181896) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272265) (lf 6789167521225479897124) (lf 15101272265) (lf 15101272265)) (lf 2007157))) (node (node (node (lf 13355786375) (lf 141304359002305) (lf 13355786375) (lf 13355786375)) (node (lf 15503515783) (lf 17047249022) (lf 15503515783) (lf 15503515783)) (node (lf 13490512007) (lf 8855392028460266979400) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 17181802604) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3326245) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 109962706092060) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 2097363) (lf 130305886822541) (lf 130305886822541)) (lf 7315742763)) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308986035) (lf 112160789856286) (lf 16308986035) (lf 16308986035)) (node (lf 1744981) (lf 828752502127525924) (lf 1744981) (lf 1744981)) (lf 16040911055)) (node (node (lf 1279072873654468628) (lf 123156241842204) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1531963) (lf 105565196386356) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 8560081975002093977638) (lf 1728715) (lf 1728715)) (lf 1135041812513980596))) (node (node (node (lf 9740205152083657170948) (lf 3227907) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 57728185999397) (lf 918828892184739864) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 139651667968076) (lf 110514274869385) (lf 110514274869385)) (lf 16443580645)) (node (node (lf 1695887) (lf 3162419) (lf 1695887) (lf 1695887)) (node (lf 11476983951) (lf 900825483422728220) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 6494001586253917896712) (lf 131405666967695) (lf 131405666967695)) (lf 68727060930637)) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741415444) (lf 8855274917277769089064) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 974937) (lf 1062946279820984368) (lf 974937) (lf 974937)) (lf 13577312605488242360368)) (node (node (lf 106113677910169) (lf 98967590559796) (lf 106113677910169) (lf 106113677910169)) (node (lf 1432213955031851066) (lf 105565599039546) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 6241755165) (lf 8707691961886615994416) (lf 6241755165) (lf 6241755165)) (lf 8389615675))))) (node (node (node (node (node (lf 90119) (lf 16980598971) (lf 90119) (lf 90119)) (node (lf 12953329817) (lf 1409187) (lf 12953329817) (lf 12953329817)) (node (lf 175926223028280) (lf 113262180548666) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 129754184122416) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261111943) (lf 3326211) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999369) (lf 98966247473176) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 131955220676686) (lf 128107668906181) (lf 128107668906181)) (lf 15906676901)) (node (node (lf 14026924173) (lf 3178809) (lf 14026924173) (lf 14026924173)) (node (lf 130853696258214) (lf 1080969471201902620) (lf 130853696258214) (lf 130853696258214)) (node (lf 8781650092566125297806) (lf 8560081958509419560968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104396091627)) (node (node (lf 2080563207) (lf 3211625) (lf 2080563207) (lf 2080563207)) (node (lf 134702322573477) (lf 8265006128515753967656) (lf 134702322573477) (lf 134702322573477)) (node (lf 778311) (lf 140749837697080) (lf 778311) (lf 778311)) (lf 141303419363561))) (node (node (node (lf 7158066364012550996100) (lf 141304224768237) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 12886237248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 7600977398250670227520) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 134152767569976) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5033517067) (lf 3244303) (lf 5033517067) (lf 5033517067)) (node (lf 128104984289417) (lf 8855392002071987912728) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 1004392885984198664) (lf 15772262603) (lf 15772262603)) (lf 16577781927)) (node (node (lf 792721504878035080) (lf 3522881) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 16174686381) (lf 13825064988) (lf 16174686381) (lf 16174686381)) (node (lf 114912858317001) (lf 17181016076) (lf 114912858317001) (lf 114912858317001)) (lf 9298240007368016167116)) (node (node (lf 10330573028832560971784) (lf 3506545) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16577405095) (lf 139649252048936) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002143725928598) (lf 1044949473497514064) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8892402629997261095088))) (node (node (node (lf 11074117765) (lf 141304358985975) (lf 11074117765) (lf 11074117765)) (node (lf 1324080283297005574) (lf 15033720928) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 125908377182341) (lf 9372026958916594040896) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 17181474884) (lf 1892581) (lf 1892581))) (node (node (lf 1207006483456303114) (lf 3522845) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 102815948431499) (lf 1080950779503951900) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947140) (lf 140752455139384) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 128108474212521)) (node (node (lf 1220629) (lf 3359055) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 1080958479173025822) (lf 16174817457) (lf 16174817457)) (node (lf 15101206729) (lf 97866467393556) (lf 15101206729) (lf 15101206729)) (lf 16175194347)) (node (node (lf 2080595979) (lf 3473791) (lf 2080595979) (lf 2080595979)) (node (lf 1405154423310975000) (lf 13825835086) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 761883) (lf 97867541135396) (lf 761883) (lf 761883)) (lf 68727329169461))) (node (node (node (lf 1122313) (lf 141304224686273) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 918817891967795224) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1071971067906097214) (lf 7315726437) (lf 7315726437))) (node (node (lf 1216014782356905994) (lf 3309863) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 1062946280693907620) (lf 131952938975260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 140753863868499) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726091)) (node (node (lf 117110136283283) (lf 3490139) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 8855446048566051340318) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 828753601639153702) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 62129856946257)) (node (node (lf 10551960965571011592206) (lf 1597468) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 116560312827956) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 129753513033766) (lf 2056347) (lf 2056347)) (lf 8523800691)))) (node (node (node (node (lf 1106053) (lf 16846315707) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 12080930868) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115288670369) (lf 8855446063959214129210) (lf 106115288670369) (lf 106115288670369)) (node (lf 778319) (lf 140749300023344) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3178761) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 102264782405656) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 9371954912317672259668) (lf 128107668906121) (lf 128107668906121)) (lf 1892455)) (node (node (lf 11879587983) (lf 3309881) (lf 11879587983) (lf 11879587983)) (node (lf 130853293572238) (lf 918844280247222300) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523156041) (lf 9127313416) (lf 44535523156041) (lf 44535523156041)) (lf 139104127639725)) (node (node (lf 1253527) (lf 3178861) (lf 1253527) (lf 1253527)) (node (lf 134702591025301) (lf 109962437656616) (lf 134702591025301) (lf 134702591025301)) (node (lf 974871) (lf 15570567272) (lf 974871) (lf 974871)) (lf 141303419363505))) (node (node (node (lf 4630585349) (lf 1153060609606975724) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 13422362659) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 7822347334334842257472) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345375905) (lf 8707908139066776682552) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624254603) (lf 3227925) (lf 13624254603) (lf 13624254603)) (node (lf 8560081976655523119240) (lf 123155503644696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634004080183119200394) (lf 14161182740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129454243913)) (node (node (lf 936845490254889096) (lf 3227973) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1581233) (lf 1080987063388209180) (lf 1581233) (lf 1581233)) (node (lf 132505178595529) (lf 17181032462) (lf 132505178595529) (lf 132505178595529)) (lf 9298226494919463764140)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135252279705766) (lf 1008905284121002036) (lf 135252279705766) (lf 135252279705766)) (node (lf 5973385241) (lf 1071984265401319528) (lf 5973385241) (lf 5973385241)) (lf 1990771))) (node (node (node (lf 13221798021) (lf 9445881521099734106334) (lf 13221798021) (lf 13221798021)) (node (lf 1384615) (lf 16107044931) (lf 1384615) (lf 1384615)) (node (lf 8412670170696942895236) (lf 8265060189303468556360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 134154378182736) (lf 1876131) (lf 1876131))) (node (node (lf 13758472331) (lf 3473695) (lf 13758472331) (lf 13758472331)) (node (lf 8633913990596238000266) (lf 900812289282998300) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 15570108499) (lf 114912724082885) (lf 114912724082885)) (lf 8855486620552901755048)) (node (node (lf 46732801122323) (lf 3490127) (lf 46732801122323) (lf 46732801122323)) (node (lf 11289920812058490978322) (lf 7084387480700872769566) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 696403) (lf 130851816718356) (lf 696403) (lf 696403)) (lf 140203907735759)) (node (node (lf 12550660251) (lf 10200834072) (lf 12550660251) (lf 12550660251)) (node (lf 12953526441) (lf 16107536496) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 127554355527716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664576181))) (node (node (node (lf 40133852209157) (lf 1157564759124345024) (lf 40133852209157) (lf 40133852209157)) (node (lf 31338833174537) (lf 1134990677302804504) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 8855365009061525962828) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 1153049061109858372) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171595) (lf 3244331) (lf 1171595) (lf 1171595)) (node (lf 1062946280693858444) (lf 12080021532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028331806735) (lf 1044923083607834632) (lf 61028331806735) (lf 61028331806735)) (lf 16040943787)) (node (node (lf 117110136283269) (lf 3408225) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 9372026940224896368670) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 140748898172970) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 62129856716849)) (node (node (lf 86441664369572064459407374) (lf 10940039198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 137451504222362) (lf 9371954894725486215220) (lf 137451504222362) (lf 137451504222362)) (node (lf 6510321741) (lf 8560118005998136262698) (lf 6510321741) (lf 6510321741)) (lf 17114783975)))) (node (node (node (node (lf 1597573) (lf 68727732084845) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 878307492936286266) (lf 417827) (lf 417827)) (node (lf 106115221553312) (lf 9298239979323086733370) (lf 106115221553312) (lf 106115221553312)) (node (lf 1827023) (lf 101167015591986) (lf 1827023) (lf 1827023))) (node (node (lf 13490266249) (lf 3326217) (lf 13490266249) (lf 13490266249)) (node (lf 101716705222821) (lf 7822284261949826400280) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262138234951729288) (lf 131956428636256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7047274535)) (node (node (lf 14026907785) (lf 3522875) (lf 14026907785) (lf 14026907785)) (node (lf 1369155863667154984) (lf 13422362652) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434569) (lf 17180983304) (lf 62127843434569) (lf 62127843434569)) (lf 132507057823917)) (node (node (lf 1302679) (lf 3342701) (lf 1302679) (lf 1302679)) (node (lf 1098979476296319124) (lf 8855364989270316662824) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023641) (lf 2097312) (lf 2023641) (lf 2023641)) (lf 132507057856689))) (node (node (node (lf 2483200005) (lf 1153060609204256988) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 13691805772) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 9298086860234290741312) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 13959299134) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11476885643) (lf 3408153) (lf 11476885643) (lf 11476885643)) (node (lf 1342104577679573002) (lf 9372080980121890029592) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 44535388921869) (lf 1004393987374891044) (lf 44535388921869) (lf 44535388921869)) (lf 13282128667113555558440)) (node (node (lf 82814444134824463330082835) (lf 3375433) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686313) (lf 16107044892) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 1044923084413141012) (lf 16174948559) (lf 16174948559)) (lf 62129856897103)) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135251876954262) (lf 1144013272942362676) (lf 135251876954262) (lf 135251876954262)) (node (lf 15101272277) (lf 6494001601647080685604) (lf 15101272277) (lf 15101272277)) (lf 16443662515))) (node (node (node (lf 2617368583) (lf 1148555360443678942) (lf 2617368583) (lf 2617368583)) (node (lf 15503532199) (lf 17046683683) (lf 15503532199) (lf 15503532199)) (node (lf 6912860231) (lf 8265069196502723313736) (lf 6912860231) (lf 6912860231)) (node (lf 1892515) (lf 17181769832) (lf 1892515) (lf 1892515))) (node (node (lf 13758734477) (lf 3195173) (lf 13758734477) (lf 13758734477)) (node (lf 95119232770189) (lf 11274616860) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 16375513171) (lf 114912724033677) (lf 114912724033677)) (lf 1925227)) (node (node (lf 46730922074117) (lf 3391829) (lf 46730922074117) (lf 46730922074117)) (node (lf 102816485367955) (lf 8855301933377975222302) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728707) (lf 9002893894868871446548) (lf 1728707) (lf 1728707)) (lf 17114718443)) (node (node (lf 15944730714125) (lf 89620801110044) (lf 15944730714125) (lf 15944730714125)) (node (lf 101716973658265) (lf 102266661453876) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810587) (lf 8707908128071660404772) (lf 1810587) (lf 1810587)) (lf 139104664330421))) (node (node (node (lf 9740205152082650513412) (lf 3162371) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786647049) (lf 9297870665461944008728) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 123158993305676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7852564517)) (node (node (lf 13892706439) (lf 3211569) (lf 13892706439) (lf 13892706439)) (node (lf 11879637135) (lf 1008908577555300380) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465358) (lf 6789140484234552836104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1941613)) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 8855247895680004816936) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 96767761170480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129454063665)) (node (node (lf 999887088878010510) (lf 11274616867) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 69823350956091) (lf 9372080995515052818484) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 1153019372953288752) (lf 8389369941) (lf 8389369941)) (lf 8523849851)))) (node (node (node (node (lf 1335435) (lf 1711436586065690716) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 13087752250) (lf 1466531) (lf 1466531)) (node (lf 1153027619828400288) (lf 7527172407557188288576) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332555800657) (lf 12348538936) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 2885787659) (lf 3293453) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160357) (lf 109961363914776) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 139653010145376) (lf 5302231115) (lf 5302231115)) (lf 15638257863)) (node (node (lf 11879587977) (lf 3408193) (lf 11879587977) (lf 11879587977)) (node (lf 1369155863667154984) (lf 1080976068271767580) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192781) (lf 1153018271025725452) (lf 62128917192781) (lf 62128917192781)) (lf 139104127590605)) (node (node (lf 10330428896601853558792) (lf 3375473) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416606375) (lf 8855446054063609479208) (lf 12416606375) (lf 12416606375)) (node (lf 1827015) (lf 17181179966) (lf 1827015) (lf 1827015)) (lf 132506789224625))) (node (node (node (lf 10000343173) (lf 14093884496544902398014) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 14228414548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 8855446067257749012544) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 114362363281476) (lf 942181) (lf 942181))) (node (node (lf 42333143932933) (lf 3391773) (lf 42333143932933) (lf 42333143932933)) (node (lf 10994736881380117200906) (lf 864777994168942620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 14966718512) (lf 59928820162629) (lf 59928820162629)) (lf 132506789404841)) (node (node (lf 10403111059) (lf 3375437) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 92369580261406) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 90169885884436) (lf 132506252353741) (lf 132506252353741)) (lf 13503521126143666995278)) (node (node (lf 1946378259) (lf 3359103) (lf 1946378259) (lf 1946378259)) (node (lf 31339638497305) (lf 1008918478260535372) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272217) (lf 6789194542823244169252) (lf 15101272217) (lf 15101272217)) (lf 68727329415253))) (node (node (node (lf 13355835527) (lf 141304358904033) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 116561655005256) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 134156391448686) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794827) (lf 3162407) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304007577765) (lf 112161729380380) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 2097247) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449960491)) (node (node (lf 83418980840614172431630340) (lf 3539285) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308920467) (lf 113260301500446) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 11007164452) (lf 64327135043605) (lf 64327135043605)) (lf 17114718415)) (node (node (lf 1279072873654468620) (lf 123158389325852) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 34638576115755) (lf 109963242962996) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 101166210285606) (lf 2056403) (lf 2056403)) (lf 1135041812513849524))) (node (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 57727112224777) (lf 1008900884732313624) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 8855392031758801862734) (lf 128107132035271) (lf 128107132035271)) (lf 15638241477)) (node (node (lf 13892837519) (lf 3227955) (lf 13892837519) (lf 13892837519)) (node (lf 16040419495) (lf 918839882200645660) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717199) (lf 6789149491433807593480) (lf 131405532717199) (lf 131405532717199)) (lf 68726792429645)) (node (node (lf 1677910035) (lf 3228003) (lf 1677910035) (lf 1677910035)) (node (lf 101716973740197) (lf 102265856147496) (lf 101716973740197) (lf 101716973740197)) (node (lf 729111) (lf 1071953479075741744) (lf 729111) (lf 729111)) (lf 132507192107241)) (node (node (lf 123705863954585) (lf 112163273670732) (lf 123705863954585) (lf 123705863954585)) (node (lf 1432213954964701214) (lf 9298023806540972556346) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 8389369885) (lf 1153022671488221232) (lf 8389369885) (lf 8389369885)) (lf 8523833403))))))
set_option maxRecDepth 524288 in
private def p39096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5a73cc61b1cf13f5e30885f31fad3fce30c81f30bce21427d6cfad11913fc640588090cc53fbe02281711fdb007406d4feb8ab220243dd4fe98c32203442b4fe78aaa181c2b94fe58aaa15ca7f1c4370add3f8633d87289fbf02f40ef4fdd8aaa15ba7edc97712e93f66371877f1e813f5e2d98fa10c493f560e181dc9fa707747e8cf61116d3f3e0de81811eae07a2743ce8703453f360c08f849f9718644284fc98c0a20c27e3c8c91f8b27047e1c91d08113c6e34d867b1e353f062bf86249f7f24a44bc4fbd8eae1d6c3314fbb85fe0fa27dcc751109d3ede0aa8f6f8a9e3dba7dac35107d13ece06e8e8909f206ec2c681e69f631ff440e4faf86a20fb23a4c7450e92198a7d3c6111f4d3eb64e0896c9ee318447b84fab8c363ea60cb81f29f4f18944b689c11ee323244df8f709ee717fc7b94fa592ee23140ee4f778b5e153c7bb4fa39cea3e86203897512ee24927cfc96d1f3b27044df4f9b86a20ec27ccc60b0e3220ca7bec15d1ef93e4630d8f909f2f25b473a4f9584b63e4e16686629f23065c73c4f7387f23dca7c7c25b076d3e362e3881c9f1716cc3124f89907e26fc4e0891d080d3e1e4db89b49f0b184c1fa81c903d13e0e4dc89590ac93e064ae8977137620724abc4771273255c4db89389eff20744a78e7492b326b44ac4f7d8bf23dee2a785ab0aca3a8473a4f798c221fdc7ac883f136a26dc4e14f778aca068c7bac957136e22da7b9c6110fee3d644da89b71196270c7b8c1e90b1e20fa7b7c5651edb25644d688c103b93dae34d884e9ed32074312894f929e26d27b3c18f03653d963de881c91a325dc4684f639d3607727b0c9b7117d3d7e2038f5d9192270448e4f5b831e1fc41d84f598fee20727abc1dd1eab23247a9c9c111793d460c58e788e6318543984f4f839a07ca112c03b04493d3630384370ae1237e2568e908d5301dc46f89af111d1a9e35486a70b4d3d2e4068f498fe221427a3c2c50cc522ee45d88d48adb1a242b687e29e8b1a8478e4f438cfa1b327a0c67b0e550016108834b000a08a277bc21107be3bda79fc6e9015a0b6c1674f3d862a3b2e76588d69e7702dc2f44f398f2e19ec35082910d993cce10f8f329e6f1a243ee4f358dbe3cc2799c13d07123b52798c0a305753cbe30085729e5b17a405584d301b53cae76f88d4926725ac4994f299dfe2352382c6dd0e093c9e34e86629e4b11740134f23813e0322790c09d01813c7e2dc85a69e3b19ec3664f1b8efe1b3a376c04d0dd926264d589889e33074c0e88026913726c444d4f178c1620c278ac8ef11c6092a43bc87700193c4e12782b09e23237c4d78f0f91ea0c5243dc87b00193c36343872888a3109c26e84509e17108c33a855f086923f645789ab1139136e2dc857289a3136c26885e8917726bc47e488d834a223445d4f098bc6139241bc8ff135623ba417c82f0baa20da783c42708a13c1634d86ce8e031c0418b8f039d96264243fc09f057623bc43f88ff069d21e636e821510f123ae47589af12553c0644d8ecb936223da43cc09f098a21e24cbc2191d9521e6381898f10f223ac15d48899112265a77fc9af11bd0af604f84c51d920af277ec219009e1a341204efb8d361b3277cc98f0e05238e43f88e293073bdc36e88f30c8a22244c145018852017c28086a308c93bde36e82b89deb0c5c779c8df135e23d212ec663004e097433180270fe63bc60cc83b49ddf23d418c4eed8f6e1f72775c09f056d3ba647088ed936223b2773c8fd135e26a2772c13506953b8e76f88989dc3109c027868d089922ce213804f0d1a113a124c213049122160af888511653b7e4d788ea8013085c004834e89d316641da44e389d2174c2714edd8952139276dc0c91db3265444fc96b113d3b5e44e892f935624ba76ac7b706c53b4e10c804f0d1a08fa768c99311b326ac46c4ecf8ce600dc1144ecd8de602e41674ecb8d161edc1b18013048525fe43f897f0c893b2638188eb135e263a398c6010b6e18ca396c72d0c921cc2125c21500ae092a763c9c111913b1634d86ca9d8719fc365482d8d0a20b2760c7b7070e1f8224dc05509353afe5ba86b117793af615882ab0d021b2a75dc0b90bd13ade75b8b5a9d7318542de85470c653ade59f86b116d51b563cd86d38daa191c3694eb58c2a15542db85a699f309b41308cf89d67185429484a50a093ac630b8e929d5f121c23d85a69d5b1bac3b04eab87e22046408880f0cc53aa673d81f91d4f0734013449b8d2e093224ac49b0b2a1252376c4270ada1a2422846eb8dda1bac2f44ea58b8206d2751c5c1036d3a864b786bb936e255a35cc6bb0c761ae274fc5f90ac6076c74ec959135a230274dc8bf129f26dc4b7488b9116253a2c4c58f0b1220fa74cc61708b2129429385049d2f201c74ac2c107dd3a4e22c85089d23116430a852d0a093a3e40688529d1b185429c86030c613a2e40388349d1318643f8880d10ae0c041f747b9901a1ee41b14e879192270445a4e858c2607243ff81eb1d0720fc740c8d112ee272273fc7f30cc50fae0e183e083731bcc2f441af837216640d743e987d6179c1f44e7d8d221b7c39f4e7b8322072c0fc471f8cfa1b2a386c70d0e3e198a387c70f0e42198a73cc1cf03e539de5098a0f0cc539d630685ab0bda1892055c0ab015e17a2739c2110449) (ReplayFast.packedGroup 6 0x3f52860c5a90b7e21fe43f8bcca117181484550738c36175c839503596ea2eec81a840b207e3f5c86c8fd72181434630290249faf42f45dc8a831fae2f5281acbbb0816434481f9034a1c31c1c33150df831607ec04a81b0a06b2dd481a886521b93a4e3a98e92a06b43743029034a1bb2f345dc8bd50ffe0fdc3d9857d0b563e245e583bb203e2eca86dc8591002434a868cb7508162eec86890c121b321945e650c1979a185430290c0a1af185430288650c6943564e08611137e20fa868d03f21a1420630c9080a1a718647dc50d1977a16c443fcbb917aa1ece0e185f30c1a1ffc1fb862512da25bc4ba89c1136e25dc48889bf117e24941f083e3107e21047ea81df214a085c09a87b30dbe21fa47fc9ab11fd433e2f987ff219b070c1fd8fa79f4e432e2bf8e838afa3a0a864c18b0c36175c07c81f0a04b18541019024a18f200442c9044a18b20047a4c6191e9142e60c581fb10a3186c42841f38c3607ca85bc801208941ee2dd901ea08b186c7a44e938c363a4a7a5c0d5004d3a4e07f8e92940b153c2b1485181f207da205d0b920f62eec50281bd16ea4114428885b08162f525e8c153210a1032428d045177642e483d8a050c0a18540de8807218a2f447a5859710a22f527a5c615216e2dd25e8cb750c2a0c4c7a58bd0a18b2dd4205d0bd07f22f3c189840b03022a0a85bc6350c6204942a390b6a08b281430290b910ca430c5ba8bbb217a4112861c6152183152c31850bd87822a0a822ca050b6e219430290b920f6201c41887bd150641145e550b9940a42e442d90bd17a9102e309840aa17f3d8448f50bd940a42e4432907b177618141fc85bf0c2a082485886330daa366a85dc99f0ef9366e5e78ebf1b3542e650285bf0c0a18541048634a16f1b4c5de8bcf0d62385285ac5f920d542ce22a8474a163082475c4f6f8bf23dba857c219072942ae1898408a137012c0b94d7182ba0772695c39521360e5a504c15d1edd28165e6907b1776184c0f2880707ba2dd45028a0921622f3c18990af176642ac30c87f106a241f442b83e9041e2a0c3af830105ea35c41e081811ffa2f1c6958ee50292054406f80e11202220e006896b110542ae5e790af17662f541fc90aaa15f0c4c2f98613100e0eec857840d17aa249430c89770fe225d442b86270ebe14645e350b1a1622f54841c807210542c62f9907b177606f43098b7507f23f048528bb3215742b48558a82a15f0fe48568a830c2617cc0de8fc1214a42ac5d950ad8be606f4801c613200542ae5038a0b21530d440d381d103a64122853c6251cea16a45e5901f8fae407a852c3bb080d428e0c081a2a06f15543049036a1430fe4203509f8c323d2a84ec96f136e22fc0ef509b809608fa84cc18f0b4d425e04a85c1212b063c0d85093828e02f40ed50918b820254098812f0152036c02480450926423e2d181b09d2303f4748495d92ee25724a3c9c1128d42361018f909f5f1a6c3b041a7900e3eba0cfc1a70afe067a845c86520693d4630a81ff1ea1420e30c9082a11317342e281dca10f0dc40ee508583463fe44904fe38aaa3f8a7a6c5551e9910e621c84e2a1072164840c75110a541fe3be89a3934a268a83ec35120d115be21e856e89b7155430487d709b541ee83b8b48a0f306ec0ee507781f2416a83ac61b20e703e40fc50718b5e409a80fc5550c12407a837c2fd076941b64ba8977124a1032835c15503b93d7e3098f5ea0d30f347ad50678aaa407a7aec3f50302101c7ae8f84a0cb3e1c48f50638bfe054c8078fd103453a260e78e8920b541861fd8e838c223a0a7c4c6111f11417e82e83970fa21f64331505d82de059c013505b8c36065c0e781f8a0b3070c80750578b4616841d850558c1220d2829c86706621062828c7f10c323d2c406904b10ad413e0b28026a09b0e741cf839aa0971d4443a5049831e0f341d683b10b2e022412c81b502d2009a1d7c61510c63d2a1d6c3ad0b4a0eba823c8c512ee26ea822c5f902aa06047bb4e839d0607a2816c7f12059410e0c785bb036540b630c885d20593dc63ff8f70a08317542eb83ec8ae715543eb8572881707a47ae840aa07f1d4430c87f11002215a7d4c14703b917462eb85d11f513a8e04a8ea2a07b185443590248113022403f8026922726dc489503b8a9e10bc2b049618eae40e22c8c9c112c2164281cc7eb0fde198a81bc5bb0ae540d630a85450b7a18c2819c929124d40c64e3894d934a2532817c7190a861392816c80110a140ae3eb8609106140a60a387bd072d409e0aa81a2a04b152c31b502190d24082811c85b2043181431a501f82da15ca80cc811203140761bb81a09ee30fec0e48f708c4316c42908620a03715642f4501987da0fbc1ae8f92a02f1a8436750158a6e1422809c58b08e94046301853f0c61403e0a981dc9b4310bc6d0500d8d0208f2805c1bd0fee0fec7a9c1dd1ea63dc2804c1dd1ea626fa7a7c61b1e9e01640fb4f4f8c363eac7a781cb004d401e07e8e989f1717cc7c550058e660c2a7e0c91d124a27044bb88c912ea3f040f44f2f8aaa3cba801cf8b030225e40f488d39252234a800c6030a8218ca7ffc5e710613ff62f985b31f16068c7fdc9711ff326b445c49b5936e26d440f4ff7900e20c27fac91d124a27044bb88c912ea07a42e386249ebf3d7c0f44fd787ee)) (q (ReplayFast.packedGroup 6 0x3cc637b881e9dd7064c0134ee58a261bf4767c4c709e6251c49f4ea98c1e437a74fc5bb2019260e10a8982857b19c415e4a098bf22822742c1971e9d33e62f88f7e938317fc80549b78c1a3ff24d8c60d1fe926be3098fce935b17e47db49ab8c1a3f024d2c61b1d5126762a78e9e933717b47bd49998bfe403a4c8c3fb1d09263630b9014844b19e4112498184263cc24bec26b19f1085e10b8ee4893709cc24d4977842a3baa494c2111d9d07ae30981ea848f084c12346298c1a18a21a7c217069d0d3610b834c8697085c1a542bb842a0aea15bc215056d0ae610a82b8857f085415f4431884610c2219c423086510d62118434844708441114229842208a227ac60f09e915962a785648ac3153c2b045678a9e159a313c60d0c4d20fe308883e83df184c0f741e78c26079a0f6c61303d921063088840907b184441e48458c22211227dc60f09f513e630784f889e7183c27944f78c1e13da113c211044d08861088220922f24a448b496392ee258a462c977118921f64d5887c915f26ac45748939356224a485c9ab121525964d8896490f726c443d492d936224b246bc9b111ad25ee4d88990928726944a14137935a04da481c9ad1205221e4db8886928326dc4a048ad938222b2488c9c11221246e48d899c92d7246c4c649539236254a49ac91b126922a64b588a8912b25ac44a490d93362432458c99b116119164d7864490ef26bc43b4969935e2662451c9af114519164bd864492cf2604322496592fa19122e7c9690b9d258e4b385ce915b258c2e7488792ca173a09bc8ad026d0036443800c91032204006487d90fa0032830c7ff03924182874c697049b084c12646218c1a18820f4c61303d143462d986238c1a188a7f1c5b90c0e3f8a81ec18b03e5210e30888428adf18242b74f6b8c323daa800c61520013a4e43290d08a5f14bc7495023841a40f2810c61920453cd630a90209e1700e47854ed5842a3cd2760c68b1d813a3e10f8ed4932f0e1c4cb47bb8c323a3a3dcc21f0f71090e10c8242848308641204449884e1122227c427089d15662ac87ba828b156c0a2423d843208f211fc219047d08ee10c823a8c6f185431b46358c2a18d2319c6150c6518c630a86308aef15542bb45718aaa15c22bac5550ae912be21584ae8897109c225444d884e1132282c6170a0918e630a863888cb10a423242cf843a0b3a283c6170a0d140e30b85028a13185c284450b8c2e142a42bc61910ad213e30c884e90a718644294363843e0d8a0fbc61b03ed07c630d81f083eb186c0fa48558c3221527ebc5bd1fad3fae3f58fea9e7f087479f4ecd843a3b32746c5bd1d1939ee30d8e7a9d6703f475950e7832e07e630d81f8a1cb116c2d350df83ce172c27a50dd911a25e286cc25b0d5542f641584e2a14f194c366456f8aaa1f4c2b74f6b8fde3daa813c7072071407e1bb83791b91404648988caa01b06cc0db8165011126fe3e389be9faf185430185390c653f160c78ea49f7f17fc7ea46258f8e18924a2c977128926fe2a785ff137d3e2e4ae89ba9f0718548084f71837a07727b4c6810d9d366e3fb85ff10392f463068f68937f20740ae8f82927324e423840f38c1a3e2a076c0ed01e6009a4bac495092619f434f86cc9193217c84f46258bfe28222c9c60d0c4914b67e9819e88170f340b69042880b10142c9840b10b62f32205cbbb16ea14b485e840b1772070c541897511922d224bac18107ea3d7a493c613030207a2464d0b7080922e62fc81551fa9164e296859317762dd445c8bce917f145485948b9a17a1834189840d1506249c7df8f8a8a5b10142c98bbb0a5a165c2d485bf0b822f34400861916ea18342f98bcf062618944ba8977134e215c5de8ebf0e6614843be47b384324032296cbbb0816164c202852d10022f3442d8f488a5b200430c8b750c1a17cc29683b90776282c5038bcf17722ecc189818f0fe2429c4b78975136e25dc45f8925134e3f54204814707ea06d442b83b516921ccc3af830304b22f1c7548519011e3afc3be452d8be618345dc852d179e103448e891f124a27044db8977119222fc4ba8fd50c4218940a38bbd0afe437c7c28b488a5b0c4c5e744058b262eec2058b750a5a10147eb8bb9179a16f486c44059fae2ee45e6840517a915ce0a38fe4880b181485e87ff07ee2f3c5418313080a3e24490858f0afa26b45e888b91766409c0d18bcb028e15ca296c7b30a5a16fc5e6452d8b262eec2058b751f8a14b41dc83bb21ba2f545e78bb307ee0c4c0c7901f179617e4204891d123e27044db8f71117e2d247ea81ff028e06ca296cbbb1f8a070c3d9859316ea366c5ea86110ffe0fdc5e68bcf0c2a1814189840d1f1224742c789c11ebe26fc5a4884103fe1ce4319852d178d366e5e68bd50da61ffc1fb8f890b1e3d7c5a481ff1b353f162058bb88f67164c5dd840b16ea43942dd8bb917aa18343ff83f70f6615f42d5883f179226fc1898fc4900b20144018662a1cb2eec30e840b21ba2dd2870c5d70bce20d249dc9ad1275158e2a781551faa3a742b150359ff6067a7dcc71321c121fe39983068b272eec2058b75206a164c2cb887f100221647dc50c1a17e101243fc5a9218216f443f50e392f23f54463c929118d43068608fd717722f3486cc5b7217a2a0c5de8bcb00e217e40aa819f1fa2) (q (ReplayFast.packedGroup 6 0x2152941c0ef01ea009a040c08b0102009a916c04724594a067f889619f962584429527f8b66164a93ec6b512d62372428c20110a103de23080f70a09490604b9240a4f73604698836d1abd49e64338f98a02340441f05277839606440f952758f8e266a897c5ed225d49ce3ac8430a223072c888527183024872937c2c105d549b635a807724d722544c5526992de03ca933c51124cb127c27b52638e3620ca7bbc1591eed498616083e8a4bf178c429525d8e72210a92dc1531a6144260aa8d30a01b147424f84552019256e28e849f2212256a928c60324a1355e2178d56a4b314d431b4d3b82ba34ea7f9c86322d218d42cb85991fe545a62eb85d522d23f2a92bc7510f4949562de85470c71494e0de8926a4a3150431b524f8dfa1ff440f524d8b7a151431c524b8cb21caa924c4af0bd145868b081eea48f258c4dd4f778bee3dda7c0cf810ac949164058856a487236444e52418d92152424a523f8e360bba91ec04b24771a2c1214e8783023a1c49352398b8a164a23fc48b08fe169a34fc69f0d3a169a4abc51d12ad48de91a8a9d8b5616bc2d68a9ca46b2aa42d98c8ca467250426551ff8cfa47fa918c215044948be7318e1d06de3752912d2251b2948b634382e3048548ae2178a04a4533e2c7ac522781460ada912cd8106de357a911c2c105c936662178d98a44323b447b521f838617fc0ef4f718be63dc21c2c3ad070a0aaa90ec153136d486e4448702a433070c0ef5159a116181429f871922b23e6290bc351208148567fc9070a427231448a52119f5a47620bdc60b0e32137a0bac17b002605d2907c155136d47be2fc91ef1ce9441606e9104a41b150c09551bf879e46fa905cf87119548264dd88c51331480e5dd820d2405481e45688bca40b218c5ea5203a4062f2a7cac7d51f29480e9018a829e270ca47895203977608045748bcd02aa17e473a896f1ec23dc45a452018cea259a8ffc67b105d47f607f850aa3f70f2482d8351075a0bf41f451f98fee26fa8fbc64512553c363748f0c9ec705542fc8f62a3eb3efc8f9ce9b01e547c60aa85f901e647be4b791ed9ec23dc27b1cf6301e547ae3a987aaa3d31fc48ee5161a2c213e28f3c3c920a547963db87e0a3c73fe40d051e1885617a28efc68b0fb547763a88854a3b71d443dd51d98bda188a8ebc74f0a0547563e38fb0a3a710bc71f51d18ebe21528e7c5a503f109561278255075a0d6c01351cd84b2009a8e5c5990b2e3e6a0d3c1cf034d426e1a881a7072e0e5409d909aa39307241fd87ff1f4d471e1948091849e0ab2043c2b1010e024401346c78d821b1c33151c585e210628e1c351101a0fb28e0ced7086146fe1948418a2e307248b851bd8dfa2b7a8ddc2771bfd1d6649a88dc8eab1d643aa8662a3731a1422651b7837a07a28dac4650b4d46ce0ae8d52a3631ff445651af8fbe46b63e3815d1aa111de2af8476a357079c2c7883ca35319f438f91a78ca61f7248bc3e1122e26f28d2ce9b0b25468e7ed8592a3431ed43ee519f8e321c4c226519d8b4212628cdc18f036d3f1622c8502813302641e98fc4a33325bc891cf611f0e448a8cbc9bb232b3f6c31350278e26409a8c9c49f11594646024844aa31f16940d9518d8bca13928c5c45521e5462607b8026a25f44bc2b24ef98c8a3be28c3c6db115946163a9898ca307024c0d75181812606da8bfc35d0ab145f63468f06a2f725344b951798a2243ca8bbc6e30e5545d642d90b6a2e716842854957885e17d44ab8a04a2e30fec493516f809211328b6c7530a0545ae7e082b2a2d316940f94473927611ca8b3c5f702b21f1c2b25165817a139a8b1c7f110ad45864a688cea2bf05647bb515d8fee20f28adc3cb1de145662f184e509be01242274f759eea067a8abc70d094e137a8aac7ed06aa15628a9c5c9107945462e6883ea29f0b2c1f7514d90b643127bdc5b71ef5452e0e781f8a23b00740b84ea9832644724a5c8cd12963aa2445c88b137515ce3de857289ff1bac27f84aea29311642825147900221ca8a2c4a909c1450e22a84f492cb25944c351418086112a89fc6830e5144f605480da9dd7066477548df81e2237a89dc0fd0a0d42f67f18437217944e607e812ea26f06040de81e6a26b1d4c2834ea19d421582899c5f30b2606f4898c96d1d8e079a897c6bb12de164a4adc42f140a131c4a1895aa25b037427b512b92de188a49cc5f5085e24e4502512989e61de4893c88b134d44963fb883ea247422440e51218b6618a26d1c42f1b4526e64dc881ca23f1f5c2bb511d86a6051288dc689089935562178d54a233129428151178e6603743f1c45509f11f7e3f1864b0fbd3b2e7398ecb063d445624f84f4a22719b4739511183220512887c5771dc20e724b3c88312cd443642d909ea21719fc22651098eca13ca883c5ff1f6144163999103849e0c32778c24f0769095612a8ef0a203415c24950ff90ea427a87ec8fb062943ee027868d048543e64008fcaa1ef3b1c4b68628a1eb200442750f3893e13ca878cf61133143462f990d0a1df0d441d650ed898e172440f50eb809a11327fecffd0189437e12783aca02b13cc2e581dca01b1ce4279500b8cfe11227fec87d11393fd646d889f01953f3e0a38fe69f8300fc02185709f6f066402e85a69eff051c2ba4f7b8c0218c27a7c04b0ae9) (ReplayFast.packedGroup 6 0x3142627c519189d4f2e13b93129a370ddc68d41378aa604da7b9c1bd1ee54b1e34d92c68a53180c29452bd83164af2969c0ad25a5472e1e491caa2cf16bc8b34225842208929e3c18b278d26b62db89aca57716fc95d4ff3840a3fca91ec391247915be2dc856e86b30d647f553a186920f9415a82eaa5e70f440c792f2a3df05748f74fa78fee0fe47d3529187c2245448988d113864e82230c5090a0e118494853c990c210629e3c1fd1cf11d263f787eb1fe21d244294f1f8aaa3c7a9e2c5152787115427953c19d8e184c3fe8f850392161445644ff8bd202d427f4f9b8fe23e6a23ec05d08fa1192767c49f1d9d3b9624f85fb1dc91f6e1ce83930f6e1f6a9dfc6250b9a26fa9dec49f25e934867128d21098a38829ddc86903c54ee61978416a76f389472d83751ba14ed632a864d0da233cc3664f818f8e3e029d9c5b70c023f729d8c42b085214d407e8504a75f109c21586030a82137a9d6c4270852195432685bd0a8e124424980970d994eae29e9396a753109c32e864d0b7615c47ee816d0fb94e9e2d68a429a0f0a6411f4d018bce20ca679c549272d25f66798d0712fa36ec13b8d00a74b109c21485c1092d4e8e1918418a74307249cfc3fb273b20fc9cdc58f03d14e662a1817aa133201c4194a358c32155c2148a2d8fe24262515ca2b0a22146c5164a2b946a1454515417b884e10ac0bd5397884e10a404a85c109254e5629b91d6a3a7143c8e951d7885610a48eb4d0799e6341c6e182651bb942762f6909d23b14e4e14d937ca723434474d9058a42348440f4538f832e0ed29c6c2d50e554e2e115839492b703c42568504927311542fe85b5085e0554502893912aa251c4ad49ad8c0215c2411c5af1359206e40d85c510454e262df9020a70f0f2420b4fad8c4e3eb40f5445180921a1422853858e9a1d1c3315383849e0eca9c0c21f043a0fc29bfc0572601126e109849aa583011c960537d8d024d16023823e997f4d144774ca7997e329c5ba537b84f22dd29bcc89311dd4dde45788eea6eb072449353738d020a84020823ea6e301dc9b7c89511b54db6367936b8ca21caa9b4c8a301c94d9e2028ae8a6cb176c2ec8e94a6c71a843c98f1ca6c33b8c76a51cd85864732994c831265220d29afc8d51dbe3b5243cc67110f13aa641b834e996f1b7415d48bb85b220d21a5c34b117608a2654c1631d51329e654826104d6329a654cca904ee32da9aec6d90e054d6e2778e7ca6b304840da5357a4420c6a9aac05300e54d4e12782aaa6a3490c060534f867e21ca9a6c89f01814d2e16180baa69317b48e45347862e23e49a2c8e304914d0e3d888ff069d4d0604481b4a19b17fc3fe90cca67f0154997533d91ae23dc18c533b81460aea99cc05504994cde30c861510e54cd636f82ba97071db434886b496f7015c9974b3d96f62cf41fc8b82a667015c1265331879a06da997c69904994cb636f931aa6571c4433153298e3621ca048c3cb012143a602b90e8a64f06f42f981daa64b189c31485c30af613d28ecc5ab23b14c8e03b9321912623e298fc24d0d6a4c764b588e8a637028c983d30706294c6601982209e573cac15d53178b7e18d268dc3731ba534666838d1b0ed2346298ac03508623b5c0615313805a39ca988c673261a3b44381527d8d2249f2987c09f261149f6336927d261b00cc739530b890a3b82984c6df06324c1e91082baa607015c981530586323c0406253038d2e4c0618c8ef304994bfe31d86410e054bf603b8935112d4bee04f82baa5f3054c1df89b6a5ef16fc1049000a5eb115428a84f4a5e716fc10581b2a5e308047d552ef81fe416a637c32f040e105a62cc6530e3d314662c8c510a2a31ba626c51f1899313e2898517189d313628c852118993166288851b18b14bb63718726a5d7110426f52e9891219fc021844ea5cf16c428a8622a5cb04ec0588026a53f16c494f52e38b6218a2970c197040207da96fc5190e724b7441e857d0b16188c8bd84f2a5bb271c4e4894d1fb613cc2bd8622a5b717cc96ccfa10b254b5e021867f0912113296ac6e90d0e0b643954db39b6635fc3b98daea5a70b5c02380daa5a30b6495952b5934625ca67ac5a10b2e33d267ec6850d1220ba67ac49702421242679ccf504f209b41428cf299eb33d413f826719f933d695a8cf4a59f1a2c1c687e0a59b119c21852cb99de35ac1328d629d7f3afc5e752c9807e026a963c77f1e394b16010801701b54b0e0ea85e8a5831a1c11f52bf87be37d295ec1fd03e548462d592108a5314a431852bb84163cd211ec68b04794ae68ff86cc905b18243e9882d1fb94ade45b8f6103b128260e18a08a56b09cc6db4fa5a3e64162482c7bd06f70dec7d28904a5671a1c11e52b1808a05e2957d2431ce5078e30085b70c6907660ec85c703c54ab62f78622a55717bc28f8622a553086c10c82aea54f012c2bb52a58096013c2b852a38c9e005432f81710fba3f92950c43724812ed65da86fd175548ce919896ea53f17c4311529d8d061f7294bcfdd252e3f9294dcd8f0eda364a94ccfe51fba04f494bc04d02e14a562ea85d707dd4a4e16082e6a52312b4013528f8a12141c2d185e503f13d362dc8f4ca51b16e424c528b808a01242b85289a4ee3a9a943c67b055d094612883049d4f03b493b81f703ea06547535285a072)))) (q (q (ReplayFast.packedGroup 6 0x315662e851918a9555604983450261554e9418126a97317dca5c55518a7a10dc270554f8fa24552801c5f12005506e2f8941aaa9b0f2ca91554b805a089a9f5c1d127d5552635086d0aa8f217c92655458a821cc24d4c6451351550e1a483e0aa830fd496d553f8bce412aa9ec07f27e604b2a9dc1c9252154e62a184e2842f085c442c135110954de3268026a0971fc4825553590e254ce406950aaa63129429584e4aa5f180c29f86329ecf0f347b34885910a2402a96c73329d154ae26394bd103154a621f8fc125164a940285527858252b27e3cfc703d1462e287918aaa4b3ef48b15523849e54863f883b4aa3f035c271551d886e16e479280830925546e471932eaa3321d46cf55178a8e1cc2a8ac5bf0c65544e77e82e8a547008c951551188824eca239c47312e1543e3318709094e0b3437a550d8be2164aa85c75122c551c63f89470aa131d7c8b1550792da25bc7b08f8703be17ec4569505897a207a79bc5711e6e3f92a81c18103cd43fe20090fea1db17ec8765501a08e077aa7fc5490f5953f612783daa9f70b0417454f98a02169aa7bd0bf081953d61fc8d9ea9e70c4c20654f18a96217c31c54ef8dfa2cbaa76c2c12529445628891149b5712fc6d5547b831a51ea872c7f321c953ae7e081b4a9d31fc47f454e78d0a1122a72c18f07a606d2a71c7d50f9e198aa70c8e31139535e77094d70899537e3f894ca9d77203475d83ef0de71bcc257524f87ea493aa6ec42d08e11336a5e84cc9e5f16dc7974f2588523c92a6dc86524c553661e590dea9af1a1417354d58dee206aa69c3cb049e43baa68c1471359533e21e8242a9532014a5454cd91362242a65c85f23b953261908bba81230c8404854c786424ff2a62c09125ae4ff2a61c49f0a26131aa60c887119552fe29a80f6a97b10b43de93b2a97714d439854b982b23e02600c7f70ffa3002a5bc67b0d9552d624d80550d5152ce41a91550e1d4ff612793fca04f200442c902721b552c63ea87cf1f79412e7e5904b10ad52be3e98fe488ff11fc36854ad849e0cac18254ab8a623ac2a54c83310621f343874499812e1262a53c49f128e22b42c090f2a8871d3ca2154a58c9e197c3ee44a189424c22a51c047288d469e32391a6a943372470b836d1a91245e48b8fb0a93f193432e87dca93b193432a86cca8d3191ca34545f9bae517c717549b8c9a195436554998d3e1b2aa4bc3d1082d525632786570d99524e16b923ca923063c1da52b9849e0ed41d687ed06c545f6027917c9ed73dac95c548f871652360258240a9171234369548984560e72a43c6490c96204aa42c13d06c5520e3f987ed0e1d520677093b2a8ff16dc797911b135951f677585a6a8f7117478f524b8c96492aa3cc6e9059d51de10c821d05c951ce15986c728e5097610f835b04b951d63eb910ea8e70acc15586a10e3d442e241910aa8e309641db546f827a0fb2a36c687048151ae3748726a8d3194439354678b2e16641d854658c9219643ee5451a8a24a72a31c8631e915186171872ca68b1a2c16e9344a8bf09d4709545d8fe2516e1278e33875a0ed40c983629bfb37f4717876d1c6551663f88854a8af093c18254558f6e5092a29c6830d0a15daa28c64b0cb21c9aa27c323082d46c630991b0a89b1444956544b896a22b28c4c0fd1d6103c60789188858f0b1c1f754498dee0baaa23c68b048151161dc8418a88714dc28354418f7a50fe1a48396a87b2004419543b85820c2a43fc83d0582093c43f54398a6e1d4c89d54378c2e116478f543585820c1aa19c0b3061950c64a78fb08e931d248ee542f84660bbaa16c70b0cc513a62cb84e8a39b0c348e6830a812308ac04851e990c247a2813d027106525963fd8964a8571444619542983ce03742854ea18a3610bc7508622a84f4b1c4be54258d161f72a11c3e9073e0c1a922c68325da491439346eb8bd21baca114ebb8c32203475d83eea8471d7c2574385849e0e12a10c25b0cc5443e7f285b9221d3c4e1e78f12a83f0b34165825c810f0874194824f059a0b2c3638086a83b17bc93f541ba14650667fd927e9de30f3c77854178b2e166477854159f8206c2a09c9a3124550460c09060a49f17ec9279065081138de6c4862f1c6d503e1898b74a81b50146c8540b86c60edaa04c6fd1035501e6ba8e0b0c5e380aa02ce5d0c5e392aa01c85b21f150063a8830ca7ff0c841278eeb05860c129fec3cb04560aaa9fdce391be60f7c70c53f98852155c2d353f7a7e2144458852a98c9e195c36592a8a7eb18642aa8609100202aa9f9c0cd01a6009a9f8c50f0a362c8a9f7c2f910ad4fb607a825927694fae1ab8145831205128c7c597231d4fa60c68064a7cf0ccc29b9138a7cb087c10d83b2a7c70ccc096878d0615423e2ca908ea76b117403253a5812a4ed49d253e18932124c33f8f06a7bf153c893c5f5110d01f6893877c80f701ec000807ca663063c99853dd8e72210c8189264a36307248d853db831e024c1e981b6a7b31fc49ebc18f07a63bc28a4c53122914f564008fcb12c2165c4164b478dfa2d1a0fac1f703ea16642eb8632a7a7065c0fb53d181fa1d7c28453cf8a6a18cc2ca85990a0a17940f8522b8bea48aa981c26d26053dde3e38f76a79b17ec927515990ca45624abc5ad12ad33e63e38cf8a71b1ba49c64c51989a) (q (ReplayFast.packedGroup 6 0x50562dd816b282921460c58850ad0b0354098548d87225232b41c0532d0300a403b567f8cce1a5c23787710d6959f6335849b086224b447056498cf2235c4969649044d59ee2bf858d08e950cea1982cea0cf16ec83356798416480a378c6f1059d59de70d8dd306ce389ab3ac96d12f2244481983e1080e0d24b0350d58fee0fe40de8fc70812163c86a5153928e3e748a9567387f21fdc4208e81124d59c62fb9638acdf0ef47bb566d8bfe3d847c38fbf2b063ec2b35c8bd13663efc8839583828e560ab34c3c90835599e73a894f220d599643181e2acc70e34a23566184f24c32b2fc09d0189372e02d828d013536fe6df8dcb04da36e26aecd5b1aba0a0c6b1565d877e2a0a6b9cd7304f209d46c24d739af609f46b9565b8d4e46d2b2cc8010c0a216c4185657864e4e143d249a782a626ba4cfc99f134e251c7ed86270c52170cb2ac57b09e5594e30785ef2325160609d817089e316042788886a2a713e427b858b22a54b6e0798979206625bc7b0896d1f3a24442f985b30ffe0fdc0e1884107c64b6c20481df07824c3a9e7c0fb279e080c2e985d70a0a168c0f856518ea657d2b27c86b24a158be1e88ea2908b2184b1741ed83da07ac2c6858f0b96173427d9031108959360c581ff03ed592e33e91a70da159260ac8432ac8f11b421856458f8e590e7c08f798afa3de2b20c3f9077a101ab1fc20727b5477e8ef8396ac7b17cc2c9563b90c6106ab1cc155135d58de0e483f503d548e61fc9238a85305f42d19428ac6b3fc4a9250cb83921ffc8658628a4733e747639238ac6717c431350f7a1ee4dd2b18c3bd1eb94f3e10193ceabf30744afc45618b5615828bfc7ed22fd48ae2d6922a9f67183c7d94fa78be23e9a15ec215057924e62898938ac5f42043a8833123ba202c3d48715207145ce8b98854ac5b17c4a18950cac5717c4af6539f83923e7476387ff273d58a63e38c0cac4f0fe439c8842a47307ac0f685cd0b11124622d8490a1ab435448e48439d8e3e7442088430b9a4e6a4d8c3f9123a24944d88f9d1fb648e42c4546d85d651b4172562592da189a7fdcffb0341588e160832505d55886215842709cd09761ae825cac3f1fdc40f501da03a069293cc80724f158763af95f4887314f421c561b9082210c2e6858f1353162c8b047c993521f22b0ac7f71081584e16580ba916b22d47fc8ec712e25852adcc3332c25149e74c82fb0a4d308661095b9184530862908c20ac3317c42f68c92a103218484056179fb62344b0ad27f0b8e249aa0dc5b32835584e941812aac23114c285560f8d12137ab06c18103d9582e2d9950cac131fc4ac99524abcb579480c54b39002458ca58875b296555de2989576ab331b0cacc541f8656093c94182ab075a0ac4182835d0d02507ab03c3b90761566635e86628fab56643e786630faa56628f0c55723c158163f88fe708821664ac98ff0889f3b4c3468099089d477e8ef8392ac0723649865601831e0f4c9c155ff8c9a19743f055fd8be23d62afdc7190a76137aafcc35b028957de12c90eeabeb03f429595f3894a141aaf8c725106957be3fe85f12a1a57b64a7881e926322c449845618bda1582937c33124dd57ae36484908887110c2b855e99e9a3ccc7f155e780960aaaaf2c25b0619578e4968986abc325fc48c4527894a149c7e2501b8cc6204480d55df8bc6142aaeec6c91da5576e08d81190f59576622f898ca30b11648c2502f8c1640ba239c51508e64b9aaebc69b296d56e629095b8aaa70cacaa953efa7de0ed29f4c25927d1308628c8c2092eb10dc4ba55d5864a4a4aae9c45f0b4d57462d193e1009a124aae7c51f2855453e78c914f004d57361bb81dcab97200442c8f98ab9305542b255c782aa3dc2ae2c51709e5556e39280d72ab5008e00a802302e1570e94580daab8302ac06d55bf8c7e0d328abc60b0a7a025c7f184370f9a125436091570d8d56f67f285770b723b82addc32b26a556e628a8c32ab6f1a1478355b59f12563eac78406ab67035c8b755b188c60192ad7c0f50e1e56b69f982eaab57148431455a985620aac3628242ab4f0f4c6c354199d0e428c2e39418ab4b0c043d355a386323bce7798246ab43246c474511b8ae2446c7f2559f88aa4b8c4b6894722f156768d1892495f70fd41fc8afaab37182c06b87252a6156668aa870d10694fae0b193ea816b02d40935597864a0b0418255298b8205aca945223864a488aab4c13b027a55a27d4cfa91fc956561ad8178ab27087c10d83b6ab23049c09880dd0a1a13d2ac7c91f1ec2422295ad2b50ef956364d58406ab171814432854b0c6d56260de8f5eab0f1f5c797558586a24982a01d0210b2e500aac1c7bd1e5d56063e6917eaaff09ac99f4fd38bf241c40aa8fd2aafb21cc6cb557b880635d2a38c19928e155e67638f84aaef11649e853ed810606649f65575843e08741f455738f9a549282ac7d720a951d63049474aae30374a56518581fa4612ab7c147017a4c9aab6c71d067e0bbaab5cf611ee155a63f88fe9076e0bfc1f955678d0a1a0c7ee5565a086558e0a38f70aac301140b953fd866e025c9fe555f864a2eeaaaecfbf1fa2428aaadc22b066e0bbaa62c337298a4ecaaacd047103d022e192952327fa022c9ff55578baa412a63fd1f3243d3176328872898ab3154290851518fd) (ReplayFast.packedGroup 6 0x3ab62f488011d595e2633f916eaef75decb3f4079833a00ac03c5787874e169abbdd77b13094c7634b82730d6a4c7412548ab8ece1a6427780e50e7e246c455578592d21cfabc1c5bb1fb94c7e133869700ae4c7a359c69700ae1aca80bc291202d4ce677f93389e831e5c7a057818d2e1aca151c2a303560f6a683c0411a0d5dfe02191b8852f0e3414b92b2aefb223cbbdceff0935596e12c965aaef3080cbb3577781da2692bbac3bd24395dce44f80c4aee3019c296576fadc206d2b9ac3f503925cd2bb6c3f9108516264e188cb0ffe16247c25675838659d23acc67908661d64112576b9aca356c1328ceaae9f5d3c91552a7809e4a9a931c86724c55da67d585e722c55d9e07c93d2aecb17e40aa83f5135d5d8e1e895209f870fe49cf8fc2aec307247e3575f8ffe21028a8d15123b15d760de8fc70812163c48e891f1f3a3d84844883eaeb7200c8aa57598582588c081830aaeaf182c3929098940b0554502575587f242b2ba9c2011f215d46029818303415d3e4aa894723155d362ff81c3115a59aaba5c0f925124a2c7e08126899b230c4638943137a207c40d85c909995d2619d95c98402105a95bc5f92b9126e64ac85cd1371497e0a992b7033d45ce92f9172ae8f051c0ec57458bf205540ed5743840a3cd2903c6110bf2153c0e188b90ffe481aba0c6090bd13e9e0de8fa6ae7f22f47b08f9d12de5cf641f857d0b255cee0de83f903be22f47638f9d236e163c89256df841616fc1ea816d2dbe06ba823d04703c15ce611a8662ae6f024c0da5735877a5cce0ac8e869f0317dc2d68f80ae630cbc20e551d8392400a09dc0d50bca175c29e8f4d2aa25a9409d8581019e547482e40d58bca175c29e843b01aa1382a22d44521455cbe2528e9908b2138408084929ddb1a2c1f483871dd95b9e0c596e6a91b1a2ca46572d843e086c1d656478cd6591ab95c1cf101a0fba735c6990dbe39aab94ceff1dbe092c32089808d67093498e86b2ae4f03fc42b85e30bce142c2d181f8adff0b945dd5035a06a164a79dd0ef2dfe0fa2766cecd0dd23cec1674fa19f4203cab92c1471e5d3cae36e9707013e3caab14d62918355c8e01997218dba027c064971f9dc60aeab8ec4c70eca11c2b8dcb4d2e332dc43e38b62945b18645164c5d8c8e3172b8bcc4918761f1c5ee448189020174232554b8cee552ab8ac21b043a0c22b89cca117e21f1c64846eb8c322124375571187f206f43fb8f892e1f163c7af570d8b7e08249ed570b8d3a3abc369501f9c5237541318de89ed720047b54e17a03e35221b7c36f06d60dd46e3436f9b920dbc70b501fa03e389ab84c29b0f650b1e0138f19058d55e60c781b5076a01fc04a965a9ae306f4312800b069715fcabc88bc801717e46b84005800a23bc15f800300160d2a002c8d911fe0012b83c67326195c164a38f9d21e65c0e2c5883cae03104c6ba56ff85e2105ab7ec51f0c4d5bee435924ca55b0f2420c494f929e4ab2b7cc19703fa4af420b81f72d1a0bdc2cb83b4a5231ffc0e483fb25215bde0a991f4adeb17fc4d356f38ffa0faab78c1cf1d2d5676ace8408a34715f48d156ef9226270c41f56ed92da3b1c0e483f51f0a05f4b3a56eb8802412ab74c58b09f55b9e0ff85bf2c9a5a340f956e5856a0ba2b07c3bb29e5245e3fe8916a2a3454c4b649b1923a26c44d58f9d0afa4542865d0cb273e25b28e7d1cf10ad456629f871910ca1814419882f22b2178cb0756e387f2210c7e147158e2a198a239c5b108aa11cab70cfc122355b7e3008fc128fd5b7611a872305d2034606880d9004d56b61a995acadb7065c83a56d98a224ab4b29896caaf73624abd8d82adaf0c5c47c88e316f53c5678a8980adab514c2bb8fe509ba16e48b756d39a6236541bb8d82a6771b7499d56d1897e11ac21856cf8b7e18e2b66c6d30cfa0e841c187b70d9a1a7c2dc87e0ad9713749c643df9b120f7c6b656c98dba0afa494c71d09c50de61bc89289da33b4411456c789125abab62c69904c24dfa70dc2d926e5374e6af8d7504c235a21b6c36d1a7e374c1b88dc686db0db46a3836f1aa10db61bc836d1c355b0e3b4935c926300e449856c18ece4d72b5fc13502bd122e24586d2ad7b1ec41a756bb8cee0de401b8226a6df00bc9b78076ad73028c76a80e5115223c2b5bc011058608fab5ac8e911e639ae12680070575399e7338d9d0c5e39aab59c19722c6179c0fc56b187f226bab57c67f0da15ab62a385bd0c615aae1049316a8870374a2156a9828e4bca0f8c1cb03e126d637e85ff0fee40344da8948ad4f082c98b4f759eea48aa9e7c535279d5a9604a85c10c0e10dc7a6853d2a52124c0b28f25019e45129eec51327b95a8e3cb86d29263057c4988434ad4337546a9836d1c395a7e68b846d1c8d5a76344916e81670044059569b82760752b4cd4691e395a5e39c9152ac5f063cb174b1b8bda17bc2f98b1aac5f081cb1740b3816651b2b4ac7c714114dbe9b78224a64f17cc99396939ec225bc31352338bf648ca24bcefd04821a0424b4fad837a3eb2919c49f0a221bf491986269ecb080c75c4d739eca3cba6aecd731ab932fe65f82b6ad233a6c7df568f93763f6c8ec568d836e06cc02c803f25c954de10c953704815a2e02096898d0209028c7c65d002e0d8c0bc918f07615a1e0c581fd03ed))) (q (ReplayFast.packedGroup 6 0x16c422a849f085e5c74acf4421946628ec213860b0a9a474c51b422393b6158ca4d8a3b084221d47338a5114962734519961914aa290c28c929f0ffa5a3c4b78a131ec23e1c7d8881f0f861efc37c8a0b1cde1ac4357877313f6191411588d504460c846e24e6f884e39bc2af8fbf13cd399e5288a3b149628cc52a8519253e1ff42f8896f1f0e4f3440f8a370dee282c30380d72c41276e51489db2fb2399a9dec427002e00949de4e678c2a0f7473386051002216cbf453bd935a4ecc902c7d702e1399e4f389d514aa1fc47338a432eca5de44f94e678b6e59b430d88cb1f9a27ca52fc7fd0c1e127c90249db8ac6294432d85630caa1d845148a3b1466297428b83f70e72399a2b1ca291476276c51989e72ffa4ef42b1865d07ba196c43288130a9618542138a370c064ebc8f087930406362c6c784691b19158ebfe93bd10ca297c2a5860f093e143cbff819b14aa158c665974cafff4ef4432854b084e2754b4591d314855ff642f93bcaff720048f053bd8a963decbcd93bd13aa290cbb28a3713e65fe61019250a77b3decbcd85638bfa4e9c4ea8a43085e158a6f8c8151779276e5198a291476292c2d889db093e17bca26896d128e4ef48c580dd0e66279c0e197f914ba37c4b5989f2aff351344b68f9d0ffe0fdc41f85832db137c68e493c114ba40fc52a49db9476292c28a85b107ba109c32d8021146e4e642a18929059e276c6f8862912de3d847c397e317a524a62a180d712515fde30393a8afeb155c21485bb14595fce863953eafe316ec3048570afdf155c21485c114595fb61019544afd7152c1018730a47b26b491e93b2afd341148f055eb884e10a42de85452bd55f9e7238d8b082a4e82750c5ab1d4159de4b6944c86df0dbcb3b57e591963d844898f8707c65f8e3fe85ff243e3efc40f8031013e0314bf0cee3196d297e3ff87fd14bd5f7e1fb97dd8ffe1ce442047c9877a1f22a79c3c129e55f6e2d794b8afb316fc51a568b8c024ea29fcc2a12d154e5e10097668c37186c0cb93f8945714349cb8a2aafaf177c2ec85a6917f16c445f4d018bae3402be8c8072fa11d0e43e89188e831d043208742afab01c429657d38be64e4260cc3f518315f468208832af9f4a94b4457cd8c123f72be5c6030c6150b638b942caf93181431857c78fe221ca455c6d91155552e1ba954a9dcb11542178ee4a33303cc0a991989cff1edc7478e33004a39fabe2c2d11a0d5f0e14e9662af831b7497d568f8be25a3c8ea57bf9fb658cabdec15903455eeea86857d22495ee677e92249a5742bc69557b18e3a1ea2bcac32f2ddf087410d80f90609504e39c9704a2a3146439c9150a177504c3bd4dfb8e7242ea5decbd3177a45345ea4bbd97a65ec4bca8bbb177a0ee41e08b75049e2ba46fd94d317721ffc0e183f72f722d240cb83ad076a0d243f296ef07c15ee61fb81c30ffe281c505818122e25d947e3858911a62f2c18889131396561c1f1884102de059c15a873325060c22bdbc3f71c792ef6bca8bbb2f622ba4bbc8bbd16915e56bdb820d10d25e546c357b790d20ee4106832f083d570e09582cb2b855ec6bd88a82af6b21947c14dfb877a2eca131c2631bf55d6e3e7975aaf671ffca9d57b1a5765c349b347c9a56e281433a87c8aba3054c7b8553f832e54fc83a55658a961cc29f7c7ed06ba0ec28b2c6f722c9466e1e8919a9f2f5db47cb50919ec255927f6c7f127dd3eeea74835107923eec8774e79831607ec73c4db58b2615fc7c24da99b6a4cfa5dec18107f25622259c4b3177a3fb45de84b31b5220e47eb854721220ccc858860510de49526d4cbbd1b5212ca926c6fd281936a67eb8bc32162174c302924d179e151c7eb872d1b522f4a926d24d10be2f52923c5130dfa1fdcb0f87392e0a26ca7f6d5171fd9481692393cc9fdb3f5c2df854724aa424404a8411036e57440d744b389662ef2794c75f2ed112ce2598eb89b6b3ca498944b3896618146da8bd29e6b01147f681729b6b1d8c7eb86050e5a3cd46da86fd17853cd67eb8bc30c561d8c7eb86050e5a174c6d4c6fd1b52144c7488bc689672ba479a8fd717762f3c926854510be2f0c5418bd50e6217f45e585af02aa5ac45a48f911772481c2b184b31b193cd65de8f352f623d9279acae915063cd490292549e6b16f479a8b4917a606f475c9517179616bc0aa862513822ecc90b8bb89e770d441e48f3aaf63175c97857af877a056485157adaf4a45040d7524b8a6a5e6a91dd2a524753d560de88229a0706f47b88f5503d106e60dc83f299ff3f440d04cf79a0633fc1308cf69f273e4c1854f1790063c5c92557ab868e080420f57a987f6269abd3c91107d5591e45c91819fa241c26f0c02f2c8d1d1610391808deb1d1437a4dd99bc209e46ec5443893a510a0bbc03f02ed5e96026844aaf470cc420e51e1804200940ea91e0a5674acc11e882eaf4308145a4579f874a0e9cb2d579587a20f243029795178e49661069258af2b18145418bb3205a2f5481197950e722f3abcac20d2d5a078c9288bbd17965e545e1579d840a3e42bcdc2092d9d58e62fc9638ae6b16bcb9a5799837a06048314e87837a3a1abcbc54b1ef54f0e28b93c2af2b0564ba757938cf61dfc39457918dc61e14395578f89ae442abc6d4590fe20be47194f2d80923cb2bc5c9890d71) (q (ReplayFast.packedGroup 6 0x29745198a3b084e196c32a8a5129361d8439c8da51b5e11b4678422382f6287c51d8a370926158c5258a2b0bde39e44f98727146633cc2e08a510842155c21482070c4e28a44b6962704451c9e2b18a3b146e05ec50f87272a6605ec50f8a3b146e158c3938a4b0b622944a9686ae8e4f292c2d88a5d0e4e294439c86ae8e4f16c424f8333289a25b44a392f52316037439989be8ac7124c51b817b143e28ec21386550c9a08242b18a330a1e1c9cb8689fb0da234e42a587311b42290a69cca5d1476196c32a8a510ec21ce43588dae8e4f08242b18a330b7e28dc213865b0c9a23248108a5114aa5a2c39386fd1b46290a249ca3b02f6287c4ea8493149634e451b851113ce43444b78f611f2227cc6aa81bd0bde403a69cc9d5146e28ec0bd8a1f0926292c28889e721a225c47fc896f1ec225b476385b30cb6197432a864d1a7208044f98181037a079c06e832f1d5a29548168d4f1cee054ca2288672257282c3b0943a9d5b26646aaca131a9f56145054d39947605ec50f849320ee083a664c55f1a99124e4f389d5146e124c514820d199229449d68a331272290c9de966514aa26d452e4cc9841a21ac2a596fb03c628cc2878d38892728dc2fe89d5084e10a46648a510a96353c52185af02aa35542878a330b7a57ac24989fb00ce0f040cf88b71ec21aec0ec84c1140935564ea8d4f1486055400b802502e6152c2fe8427085234e469a8a33040616f4af5849313e627ec03381bd078214b26a7c54b084e4ecc3988f7b0f7a080c42f89f314ba4ef47b98a549a7327542138017004a290c0b981551aa933264ea8a370cb619343b18513275a28cc49c8a43277a2954393924c937f50ec5054223945a29720bdca3b02f6294469c8a4b0a32088c4df8cc913e640b452e87391a9e27542d9862912da454c06e92e09a9f088c664885113e534e651d817b14a2088c4df8cc913e640b452e87390cb619543b088692e8608142de8a3303c6290c2138da5085e494451b4cc993ce26fc1118cc91496433c8168a5c9993008401281e507ba07544df822302f6294451d80170856155c32a861525764ef4302920513aa290c0b98ead14ba055439c820d1a7105ee4df8223147633246a789d513ce47a452e91711d8e25b40bd8a4b0c0a408a0bdc5b321a25134286817b146d353e95d8a4b205a29744f383fb0ffe4e9c0e48d4f1486153c8ec896d2ca64e6451b4d4f8be6109c30485bb0ae2051c7b88d031ec215fc8954cc993e6088c4df82010ba23eac2f39263141526fe52a82231476279c4df8a511992292c9d2902313aa21ac4f386011a9e290a9d2c22323bf21ac105854b2d9d332652a85ff03861ff421393a513aa4e9c8ef97f7146e189c4b6896f2ca615e466451df94aa4e944ea93a714865a3c50983d514aa1ff42ff8a4323b225bc7c3881f0dee441c7b0896d12225a3c50991df14154e960e193a501e6290c4b78f6120d5567e10681e2a74f14546798a329a9f153c2ff81c30ffa183c0aa8fbf117a22b424f8a37041a49424dfca5513ce17fc0e18a3b137e353cb4597f7149628dc9e68a5f137615e47ed92aa9a9f26fc4f38a55147627549d28d4f14954e960e187fd084e16cc079896f199228dc30391649a9f109c9d249bf93ce088c51d8017004a290cacf8a4b137e27540b981550ec6088c51d865b0caa354c4318a5d0ec21ce46a749bf947629544f381c30bfe290c2a78a5f146e088cacf8a4b0ffa082c7eb8a33274e26fc50983d5289e282aacfca55038617fc52187fd0b5614644df8623142625b44b789111ec23e1c8359107103e275450586f707aa477e0e187fd084e19747df921f028e157c05e97e723bd41ae2f9906aa8635da418181f6a2cb03cc8b2896ea74b26b49d99391828e1ef473352058c0a18547f997faa3a7035c39451658bfe109c2158f611f0e077c8b2881e99933e1c7b085f303861ff490f96d9103e1314664511f8da21e9237cc609084e005c01286f90ae13cc61e493c89cdf0f24a274539853e523a210c5c127b64e92111c223145228ec2108a430a72292c2f689e71cde294428c862712da25bc7ce8f612fbe22e452e97ef13a939be2108a4319e6275430dd1f3117114e6111853913aa158e67993ac8a73088c2de8a3b145210845218539211629444f388b92eca22f44f98f9d0c361fc4bef8a5c8a7328a41118a3b0842290c52a89e70bee1ff42a7860f084e10ac0e188b9117a231c45689bd093e28dc30185391e62137a210c4270842292c4d693b3028e1ef42b18a5513ce399e2ff89db9f7e273646389bd1f61158e9de8601216110862dc84210ac62954bfb8a370a2258cc4b78f8719e64f345284563884e279c2f986090ae2051c7ea88bd1ec23e744b797f514ba164c3ff83f70afa20fa210c9d50b72109c00b80250842051c2b186090df348147ee45638b6629542f8950d21c6279a210c5b9084e15c42ba89e70bd618243de80f328622952111ca3b084e158c4ed8223084218245288a4b146614642d889cd13aa56ac4b78f6113ce17cc9c88fd50df2284a4e6c5b1084e16ec4f385710be6051c87195aa8df3051c88f46afa55645ec8c544219452158c4ed822307ba28ec5258a51148614648ec896d12de3e747b097df14ba186440089e71172275421090b923c1191628c91d912e224ec4b789410bda) (ReplayFast.packedGroup 6 0x3eac400880d101217541fa8e21290a51343ef97191b2951362dd8f369c430fd42f38fab031e1fc440088090baa0ec471083b6a08f17fc0e19047220d38861e9818f1b020f7c7108d950fbe527c3ee94250cfa16ec79b941502ca357c6c782f1289a0bf417f912f26f538863de9719244a16ec77e8fdc8eb3342c713856d0fba509433e8e211b92388c236827f0eb148260e19209220d529e01196a0a937062c0ff81f2a88b0c0c6f445738bfe1fd42ea8f611f0e07742b9881ca763506440093b1288a2dc2a26cd811aea0bc41ef5445900220341fa8c1aa76320344008c1b27625064a418d89289a202440085d527b2511470f81a9035a352c0ae8c92a90720045b8544dac622aca0d6c1ad03523cda943c687250d4fde0cb81ff27ed51161dd8ba4a833179cb6d53f78fe20ec4a7e83b6a763200459c53af81260cac15953ad8d62363a9d5c3f927374e6c89253a78ed248028d1c7ff07ee101c7c491a312494e960ba91b29da319cc76887029e033c0418c53998ed21b642628702a1d309b4874464380ae084c77f88770c864cca9cac89f1201243613694e121d1239648688e4855b0a0c5d14263855a098c5ba5343a68623ba48dc6df266a1db434888f312361cf29c9c933132a262c97f86b4a6ab578c35a50fd912a43f297ac0432b6d4b8633682670d2e1ad296ec123022e0ba2960c76f063105de0d58176a49b11b492652b780aa091a946c7c7179549e60298076a4e71a645bd95a10e7d40ee770948d1fb9385e1e08b789a3716b481d43759c2e346c69f83751aa13ba636f933f1dd20aea455c057013a22aa793c7ed1e4d45fe2348d6693630fe44d84587901a2582278c58709e121168bf8844a49b00bcb3e5215806e5922059c0a90165432e1fa90ca9acf00ec6b3520580524d5251bc5ab146d48062ff961e8deb202c37a475980761d628f9c18f2ec528162d78a04a3c719c4b6847058ce61c12750c5ef1d4110d633c84349e1b0b6478651d984f6552a8ebc6e32f2547562d792b69b9701046e54ead901e3ab28e9d3b102f5473e02097c2a39b0b749c946f385c64b0205cc0b90de545fe8eb817aa2e74e540bd408b8796022a8b2c4272c09454eb8a95e48fab182c3ea512fae2a4732043c3cf010d44ae09c95689d77174c75d438587960e12878c60f294d113e027844ea14f16cca0c509d8c3a4fda15ec6dd0579401606b956c9ffb182cafd4fad8bee47527c7c5b12b553ab63f695809bbb1fcc7c74dd98c0e554221ac03b0869370e1fa97609b7f09649f94dbb8e1e520c6dcc25b07692bc615a900495132a240aa8af09b6f203c8bf4db3853e598a6b3c67924e608926acc04b071608ea67bc04908a2137494691b8977f19cc7394a7d94fa2efc8cc8ade84fb5dac67b827d1ab133de135826919ed110e303844284fb09d46b3426384fa098c6df826904e2370a13ecdb31bb209d413e8ddc9b6736e46db82831b75098e130826704c536b633993129afb36cc6be87690eda36b26becd7d0eca35ea752c5c1011e06c26d7ce730c764cca6d3c64b214d36962f98fac9b471d7cb934da1a79a5f8a6c9c75f01fe45ccb938847239d3586400885910a5355606b871d0a8624a43d392e90255353e04e80e11ff934e610485bf29e105e60bc8027031a3a7a69ac8bd00150f5e1eb97368e8b0f440c785bb0e8933ce20b841b068e21b232dc14910f9108632d864d08411cde302880729b51cd639b8735240133c64d6838f27650e467ee83910ae129460b885769477109c00b802502e2527c2ba4a3782aa44ba264c3d90e89075e8c58949128217f424f860f085e5d3c9ef81d7099110869d791d3084128ce0de81ea9457485449049fb812a3a924cec06708e51c9e2d8918b128e59da2abc3272875124e2f7849f25ba5c1441e896d0afa188a111c6b1216505ee11189f302f641dc50f4421884e10ac2a0860309c1088e4f38493084227540c08223084e005c2158025037a155c52585412002180caa28fd70b5213845218173146602f40aa899d2e8a34d4460846b23c5155e21089d50be61c9c0de842113aa088c0bd8a1f0aae29744fd939914aa1fdc83591650c0e290a4fdca5d092628ec32d865514a21d8439c8d928aaf18744ea880d0aae412c50589bf81ae1c94b1145578c3a26fa249c42113aa0794111817b143e279c249880d0aae083c4dfc1bd205a295475691f314951c9e7b0896f24fd155e213842b0cb619342a093af0c06138406b950b229a1ca2249ca5d084227541118427085606f42498a4b0a82180c10684e1145202f41fc8927119658e47b08a4329a20762249c42113aa17cc2498ec712da49fa249c42113aa16cc0de8a5d044605ec50f865b0cba1954326849314aa1fdc2ab950d1cee158e878896e8aaf485c8b244938842079430e820f13aa0cbc0c081bd03ce0374111817b143e196c32a927922551086111817b143e28ec97b93ab149628cc2d885150842081c51489e70be6188c4b6849314ba589c7d38a5127322952210c17b143e088c97b8a4b0842279c249c65b0cba195432697f520fa290c8f78e76884328ec11192f714964eac51985150caa193421089fb0da234e421380170c9a24a42a18333047e35e46d382791ac1108651d822325ee292c9d58a330a2a024c21093990a8655544f397f7017a06f484e8a428843))))) (q (q (q (ReplayFast.packedGroup 6 0x49a47b09059183534de4319458986f200455940fb900203ec559884d1092081c616c3d123e60be420f4c098b56324a426c0991002312207dc801101a306c40080fb193a212404c8801181221347bd959f0a6a30da426c5d5181216dc0cd88011012388471d95670c8e21240f18d37109a1ccc6c180990fea18642758e4f0ada397c7d0820d18593e862db85e30bbe175474684e7251605c400d81392369397e0e185fd21e222f482c4e4f8c8e177c2ea92971fba006c09c843d236938ee2ea8801254628ec42688090fba3fc494b86a302725f5a604cd8302a6066c04c880102ea302442485d51a6e070c6c1873310021fd431b92510a6a324c2fc800b191231ec87888bc9a6f360c07d81530336212404c88010a1a38ec69b8e4e97ff1f7c5ff4e4f9002327271dc50d01f6212440085d50c6e327269bcf7b02ea30263ef820d17ff5c5c6a84b6d8226107207dc0991b0603ec3a88b6c970317cc7d24b6d8ebe16cc0a9884d101220044068b6d17fe302460b851921a225c47fc81a307720efc719824f17012ffe40097d31a6e32825b6c801101a179c0be818103f22db45aa8d372fa503ee06e8733100220342f380fb1c764344be9896d17fe3024763894709f213dc2c685cb03ce4bc45aa4e3b81ba34dc3a885f3100220342f38c17188a41640e188bd1d8e4bc4a818b6c9a6f16cc2f98801101a146469b8c0881f716cc2f98801101a03ec69bd1a520b103ee06e85b301f62d540c0913288ef11dc69b4e278fe24742704c5b91e6d360e4008bf281332004317809917e533e60ff931695870bd46fa40998bce02647d5820310021004a9f8098951b1004a9f40998c5e2bbc5618a8d0c5e2d3404c88cb12de3e147e6857f150e54345f68af58412362204cc5ff101220042ea8f611faa051c04c8a872ce24dd45f38ec71e6e25b42d485b72a1a2fb204cc5ff1ec23f540a387f50386244c1f1921f1f0e184c40488010baa51345f3854f110e0ad405e85e30fea175440f86f7097a2ecc5f082ed09ce3bf404c88b2910b04d401888852d792b0e406862f17ad2a36406862f17ae0fd45a64759841e365a317c62f276220043ac855d0f8e33e23acca8d15ea2aa49d887590c5e2b0c203891f08022a34400880d15ea29b4547966d2a7e083a57ac80d276218bc3ac8ac3080e247476385e715ea2be49ba96db15912bd6203891f1ec21004404880d0bfe5bd40a98fa120b22d4c6a58c11290a4fda561ca8d101a20241dc83bb077a517453c4a8d8eb218bc9d88801101a20243fa85d5151a387c1dd8ac327b22b5a561ce1f10022b0c57a8cf98fbe38ea57ac809100220342ef85d50b765134a42905714592b0e4048801101a17541bb836b15863034a2687f129a12b0e7df92132de52a361dc81a9080e513448e891f181a2cb44888f611f0e070c1f085ff210e441a3accd890c5f179c3178fab151a33e431793b1101a17543ac83f515ea0ef4bcc85b30b6a304475c8c028eb34ec42ff880d10122b0ca4281470eb2179c3178fab19f21fc420087f50baa29d41de8d8307b6097c5a981c31f7e14b446088c7049e240c4de8d69076e01542cc8193048e4a5c0b888e10f7a011446b837d10425c1c68e4ac38bce18bc7d58cf9101a34c4561815314ea2bd61fa8a8e9587179c3178fab151b2b2440683f515f11d662f3862f1f5633e49d88801101a05d454687df0eb12a36561925b14e60fd454647598f8e35440ae815914ca0fd4530462fa8321d64400880915ea212431787dd284a19f4195824f061a0424157462f880233e41078af50c5a18bc42f88490eb21fc49d88801101a1fd42ea8e091e5e4a6494b8139049e0eda704c175250e35447278e5f065638243b78ab12fb6054c5614af5880233e41078801101a2bd42db87df29b52bd62008cf9041e1754b5694590eb21fc49d88801101a177c30c86312186049408d81210a6a2bd48d386a30b4e064c94b94da95eb05ec9548809100220347f8824f15ea389c34693b329b7398c943d71907ea58a2713d287055e0bbc33f93b3251a398a57ad4250e3e0aba3acccf90fe24ec4400880d10121d642ae87c702ea10041ed87df1c4d1d6667c880d1012179ca6d8759290a5b6c2008809100220342ea8af5041d1d66a6d8cf91002203420088090baa5064107875915eb3884561caf507ea2b0aa6dccf9101a100440494db03ca0fd410794fd1012200440685d529c2054c7108a8ca9c3100440683db151e0ef46a454db90122034a70941929b653f6a428759880233e410787f1100220242ea81750b6e05d420083db0762064c0b89297007e1ef43ac94f187760ef453c54db880233e4a6d83bd07b63522a70ccf90bce051c0a996db29b7100440488010baa083c5398e218b6e3cda67cc7f12762200440688090baa3884a6894db29c251343ef8d5119f207ec5b14cf98fea33e40ae8ac903fe2cc2713cd511c660dd471383bb080638241448b9d02ba2b5aa70c80d10121fc4a6888010baa51340fd9718a9b7203440487f11c42534440085d507ea5134b1483f5101a20243f88e2129a220042ea944d0fbe3544a6d815d15f1536e4068c0ca9a3063ca4281a907613886400880d1012175471093d916fe0eec6c194d11b2a1f7c3ee94250cfa51346af8d8f035609fc67654d18f7a58a42dd944d1fba5214bdc4e218bce) (ReplayFast.packedGroup 6 0x1ca412d83231c660edc18383cf0b32064c968836d252e05d22efc6f7136e03ec58881c30bfe177c0a381dd136e03ec2ff87f52ab11ee6296807121462d6a2efc6f7136e03ec2ff87f50baa177a0a0c6f702f6008c4db80fb0bfe202440687f50baa52140a08fbd0bbf514caac91f4828302643dc81411a6e2034404948510024a7437b87f102f6008c23b81af136e03ec2ff880b0fea177c2ea8619103e26ec46291f52532514c2bb85950cc65c2c86c51f59b0606bc58889b701f6070c0058999155138ee71d8098a3a3178c2ea92ea973747445b08b9b077e5e628e8cc552fa53fce04c88631c4e026443181af1fe6567c0ba4ff39fe602644318d83035e26dc07d8b11038617fc40488010baa38843f888550e662aa4640815303ba22f44a3820d1d72494462f918b18e53fce04c8d83136e03ec58881c310c6175410686350b5218926c1c1af150e03ec4db8b11013206bc6c18ff302aa2f9a8b2c80910163ef49424ff3950e3fcc8fa8bec9fe7202440688631fe62f9c5a685af2aba0ee4bc6820d083d360e04c91651b062fb28b2c1af150e11dc04c89b701f62c445f885b3038617fc3fa8b2b01e6253c4b78f611f0e3efc0ef8fb1103e051c05e87bd0dee2f84245c5d50aee165c2ca8809101a178c8b284e504b61d6c71986ab079e122a011c8091016193c32b8e77035e008c10c821f101220042ea87f12b26166479b87df06d9471ebf183e4a34b070c2ff9501220d30b62db929687bf0f7c6c04c099c7a4afc70e4a9d843608741834847953a1892410c0bd2dc91f0e01d8eca88ef47a404c41af813247a404c81af040e2024400880d0fe2063c1e891d1076216eca4287df2da506be07d89b7162202641038821108e30240d787c30b7647420d7c207101220340c783d123a20ec49ec85a90b8216eca428b790da658f45ef8be7035e25c429086b12cce019c49d8476929f147c4a793cc981302642ea8c0917d9208604c820718591f0e0e18bf122ce324237dc6fb0f8620828b3c5ab0c49447612b83b4965715cc9344a978022447225ad425290106b60c7965b076d02664db80fb162202640d68a9717ba211c404880b100220342ef85d50c3212d442f85bf1452289c621818f1656231c4de8fad220e4f3461d87bd18565134a88948523492cae0e18fbf0016051ca268c3a896b070c2ff87f50baa2734a2685bb028e15cc0ee896f117a231c4de881f220e1ef4620860d2a1a58cc2bc85b1115a309425a8fe318552a5e4db80fb162202648e38b2b238e06b442389b701f62c440e180991012202c40085df0baa186442f8a97153228a45138c43133223044638959137a459c88393cd18761ef46158e2125324a5ca8881392349471e04c8bdca34b198c5ffc6a7076d06b60d6809901f626dc5888bff17ba2cae62096f7153106b64008099136e2c445ff89cd101220342ea944d0b7652140d649cdae2e2f7461d8a090b5631020d6c5d5101a20044048099146a063c3f885df0c322f7451389cd0f7a3f740d687bd1b0248941b595a71df9273607d89b7162220042ff81c30baa2024a268147139a07720d6cb2b035a1a9c1b7868d1fe12ffe2ea96ab17fd2cae0c78b2a97ff02645ee8801136e03ec58881c30132175454b86310a6a1754400809901f626dc58881c3152e18c43fa85411532070c2ff8999117a30ac61a860f0386127c61b4a978b5216dc3128a9702ea054c5ff4c3799b622b2595d44d035a52141d94b11813220345fe8b11101a47a460a4b11813220345fe880d17ae03ec4db880d0baa2c445958c0918212cae588880d151e30444318ff316a606f44cc88c112b2459cacf8c0c962320342f38b11151e054c079896f1ec23dc49788b5296232024400880d0bce175495e8b1116552d565a991ef18192cae2ff87f5103a207c3de96290dfa2d4c2dd8c05037a15cc7f1896f0c42300a588c9bb118a2d4c8f78f71181a051ca2649b7901a2be44db8a6d16aa2bbc8e391a501f6178c61691d1109216542e085bb16562cc4588968f16592c4628685210a32140c5884b2b96aa471c8e885bb0b8216546168861109203ec57791a50bc62cbc5958b152d1e143428a8503186d30b66169458a42757b431151d1901220340c783d11eb652140d951c7a38e081c5aa51c7936e29b28d2cb55136e175443196a714d9397e0ac9274936f2bbc4db8e5f16613e961e791c69f430f3ca2d4e5f81f6397c3fa97db1659397e5aa8d8390c6567a61bd1e916492d5604c8b08936f02645848aef136e0efc56b87f107722024406945a936f26dc61b87bd16aa360a71dc5e725e1360e61b89b70b6603ec2f88809100217545648181283649fc0a389711e6e3fe42cc85b9203a2c5c0388ad71a6f0f3ca914c37901a2be42d9962d01f52d560cd82010bce17540f992770b324a5a4dbcaef0b6603ec3fa94b916592136ab3867d0f4903ee4008b390bce26dc07d92bd109903ee4008b5501f5302643196a696ab2d54a41467d8cfe19f47ee4b55936e360c4048801101a175442687f1031e0f441d89485289a2004604963d12de3d840de800b192526de69b8e3b186e360c4048801101a26dc1dc83bf28ba2e924dbc801101a17cc0a980f3136e25bc0c08f6120b22d5269bc80101f7213464e80fb1a6d38ee04c8801189230dc7f988011b063274400880d0be6)) (q (ReplayFast.packedGroup 6 0x1c6c2b5870707d20e7c182810916ea25f43bf94228e0f4a4c30488670ad63ab42ac9575100e447c38387130e321c6c1e783c907720904106834713fa0bf41cf825b07da3ee42f28ad9885250940bd49fdaaea498c2aa830d23ce042407e817b01723c9c65385e907ce0edc0be8bb315d22f3490e8a828ad7447c38387130e321c6c1e49293068e15ac10e9479004227f43e692632566198a4feca97003a0044304929726d616e48dc456ba23e1c6438d83c92526182412085590402083481688670ad620c44018ad9245e521494c836326d616e400991b88ad7447c38387130e360f242ac929304820804106902d068e219ca1487cd13fa2b64183839f2d4215ac37c9420a8534a4c3e6911f0e261c6c1e4824110ce50c288fc3cf079215649498241068e219c41787d30f9a447c17394292863498c4fec21f294e27f2a14c7a902220c2a88fc21d24c61ea40888549061a096c88f529384821564200929324054ace12d9432a527414c1e4834710ce1c6c91f82e7019a034c41795db0236087416295ff23fe3c9c3d48eeb0fc20bfc3db83b69817323c5528c0b02a60fec74352638ea605ec9c251e78f56044418651818e364a4a8afc1bd03024604ba24241a3ce219c959871b105e1a2c8af80d3237e09028afc867068e1564959871b286220bc34587bd0432083417594291dfa511c4948013002e510408885490a6e5134be894530f4a1ccc17f965720a6200c3f687cd0772498c1db81410bd605f4a2d945d22be29b45048a8ea8bb320462f8c8d0e4e31caa2dcbe317c22fb43938bdea8a71e2436886a10619513674790990c123b02a20c34710ce502aa18c12127f21eb2a14c867237d502e09583010f514ace43391bf25652ebe00e801301b52ea62aa97408ab30d1c433841c86bf197c3f6802706be15625a0c6530fe6502a56ccbaf176e2b645d490cf1681509629b8504a8330d1c1e8841ea7ef2e0455a53b1a19e2d326d3cda706c54eae4349250a477182487d923b2f994dae3048576a6bb48ec7ee50118ffe07241fd901122e14c5e0798a8ea5f3060497c52f1808208ea975d02d16754b2e1fd8ac8a57f1f7c3989465234e5514a8b853528a21c7c6bec7611af904fe00d813f2369492654b858124914a1e3668efb250d4aa634086cca5371d6c943c7ef1fd14a16965826704e633a2940c147288149a63f8819728620ed291bc60b2be148d6403914e9df314f439284e28db70fe489287e70fd2160c3fb86110bfe06f47b992352e76232c7c3888724021b6c33784bd1df148d60de93aaa32f17c49e6851f232d02c62f0969b015602c409340eb81d621ec45251878ff6461c40f5225841a5512910c80d07e547d62f9913ba1c639d2891cc111cea303288cd29b1ae9411e30494ae9fe707241fa958c9f4341747a64e9d8bfe448a727d3b321d63cba71dc15d00163a749154e33870e511a6c1c76526b934de338803508611e3e42b878f1f952e6e336827f1ce52c4602a826500ed29f6323936a93b709cc3ee49b7813e099477448478c1613923eec02929691ee6340829b0d9d1bc6340829b0d99177e30584e089cf09949b7448b82f64a043b0447780aa126c237802b0d510db699d9221063106be2f9969303b104e63ec8fe481f714d489d402380461d7c2f38d931fe6360c04c8477035e26dc07d8b11038617fc40488010bc6175409c91672dee2aa453a8ab10fe2139c0ee921f028e02f41b68f372c5a177c2ca87bd223215dc26a848a89cf22f47b08ec712de50a43109437153d04e62f380231b2606bc7f9875f1b0611dc4db80fb1622070c2ff85e3155e325c5b49059030222f44638ec7137a079c06e93cd0a0e14ac63b40239fe6360c04c81af162226dc07d8809100220342ea87f11f4204e41b684e700460ee42ea8801101206bc7f9880d01321fc47d0813906da38ec6c18477162226dc07d8f370b7218943788aaf2f322da2378d50d2c5a5bdc4b887bd153e29e4551893b0aee148422a86b129b918965b597991561008e406880901321fc47d08139100217540118e090baa200440481af1fe60db46c18b11136e03ec273c1c30c4a3234b7b8aa886db16a479b8141a46a16ac2d78aae8047008c0bd87f1013220244068e3304b63fc47d08139028238ec7f98d8308ee06bc58889b701f620047d085e30baa0db479b85a90de211048e884e7065e046c20b46f1838617fc2ef815320b223047fc86f117420efc3dc46f198a25f4a2efcaa1155e253c558436d8386211c91b8b9b155104e60d78175101a2024a4281470fe226dc07d8b110bfe175409c83b10b32064c94b87bd13b504e60d78175028e3fcc4db80fb1622070c2ff83b9027216a42dc8fbf1ec225bca868aaf17425f546324139835e05d44068809290a1fc40bd8023101620042ea86190272393ca12880d01f62c444db8099035e2024a428a970baa05d4400880b004605ec3f8813906da186472787bd028e177c05e90468bbf178c2ea81411002202c40481af004605ec3f8880d290a04e430c81751c9e1a2427387bd152e177c17782ce8bbf203440494851fe6360c23b81af136e03ec58885ff05d24fec53e83df8dfa2f3a1b6c323081e1bc41ef413982ea198c3ee825b252e04e41db41418fe205ec6c18023013211dc0d788091016200440685d5253a05042ef86631f7a) (q (ReplayFast.packedGroup 6 0x60c4f589e903821d0a264d755099234f2409c81318191c4638882c505d524fe4b7963c9027204c554893f23f63e440cb8b4b192a1fc4a74909f08265cac17f83b496974bbc6498b4b17ce1fdc079896f1ec217cc4cc91990b965c4c96f8c80969703cc4b78f871ec217cc5f387f702a6076440f80bd0dee49bc5e5493f90262aa449f8b4b1f7632525a5cb6307920d44079896f1f0e3d842f98c931ee240a47ac493f9552204c49f465b82a2196a49fc93f17cd271e436897d865e106249fc0f30be624fc4b78f61037a2664649493f96ca5c648cc4813955231cc40997531819204e60688132aea201c1a883c91f6a0eb4166825b05fe1f54afa817a9027204c5b148859d820b9a409c0f312de3d84ae88be68f6b035cb114639819e3d2a312d7011c1513260a98b4a896b1bdc9d08396895f080c812854b0bae18e42cc81f287b3082c1919496871f494c74086da838f07fc2df919b1d0a00fc97941c583865bcc2ff91071f7e487c843888482f306041fc87f72c821f043e283bd123a247c4908f891ebe3b1cbb68f871ff215f43f481c5038e5834b0f901d21461b64029802b12cd02ae10695170b6e1804912893f015602d631292b281570cbc10695170c02408c49f86d30e6214d491293bb0b6e155430a80ab1f824a2c3da80b481630bbc05882e4816b479c5ba82ef0163559ca3540ab841a545c912947f015605e430087310a6a4eec2aa8615016202d4a3284b4816b0834a8b922528fe02ac1c784168163083439885352cca1804811864901561f64341864b2a2e4894a3f817907b2143426440ab8c020834b3291d30e6214d491293bb0b6e545c2aa86151e5e3f74727804d0c92193c4be88131e76521c94480b10bd212bc05580b4902716dc3009225041a545c72795670c9619247ee8f2f009a408c0bc83d90e6214d4286966509934eec2aa86152492204caea84c892fb083439885352cca180491295171c9e19242db864f1fba3cbc026893f02f2474c9dd86150136006400d84af1d0a4a5c2aa8f3b290e4b0a49fc20d06820f3c20b46259dc20e42264cbab17622edc5e9893f175912d68d0924882f3489410695172dbe05e41e8820d2a2e16dc30092252dbe4acc81193bb138a0f6425a8b77065e357225ac20d2a2e48941ec96df17c20834a8b93bb244a5994398853507b25b7c5fa850d17e624fc5f143d9896a0f4463784b482f30cbc1069517277648943009023138a4a4c8e985b709920f640498189275e31c4aa981791dc2033491e44b5841a180481184b52a2e4eec9128365138a16dc558862507720efc5d1834118e251fc0b8813d21bd189625a820d0c02408ca8b8c67156216d491289c727760d9494991d30b6e2cdc3128c5312f931c6952916a98a70d04ba5497d8c02408c10684b5244a545c633873127760d944e29293251a474c0f185b725662e8c038926d1a16388c08b812305de3afa3dac4172f3e25f225ac7b5041a48941b289c72cca31f437e820d2cca1cc429a8c8b244a31f424f951718d611549dd860120462714946850d0b6e155430a84b5174e4acc35891291bae1ccc1978e1304c209d46f6979f1bf912d61069517277648943009023138a1cc429a85b70aaa18549ed84b51f49271630085b7235219f472747b5938e0834a8b93bb244a0d943009023251a1cc429a85b70f6a271462d8c710dfa0f44979919b2c7e40ec091948b17321ac4a2f49c5841a1cc428689c7127e4894a8b85b70c02408c3da832f07a24bcc8cd963f2076522c6ae8b948f6b271c3fb820d0e62143491295170f6a24fc6298aa1257e30144e2939716b9271622a873903020fec0e4941922c2270c4e280dd122624ec1f18223056a52b45ca52bf8f6a489410687310a1a271c49f93bb0c02408cb32979d16ba0cbca8b8c53154216d41b286010b6e2c84bcc83b9077e4afc5ca929921bd1ed64e3820d0e6214d4551976716be1ed460383fb2dea2c9a3dad2250c02408c106951727760d9494687b52baa08343988535178d24fe39c87f70bf61bf424f9705127e26cca9549c786ca4b7410693bb138e4e5c5b849c7841a4eec398951718d218048118ca10a6a3224b328ca5244a31ec806894d138e506460d92e3177950661fd97dc844716d40388222a5bb08349dd860120464894398951706ca4a4c94691d30b6e0f44979818f233658fc81d8e9f17a60b0c96e52e3841a4eec91287b50c02408ca8b928d2ba91ed639885350c0216dca8b85550c2a12d677092a5096a26b49d986590f6a4922959d2a52076511cade417989920f646e2818902d605e2949c64f294a393a946c5b728a2559c727526d88225d2a0d8c5bf03fe062c0d851e785ca2dd23a5c74b2bb146ee0239688a3074a345d9516d8a364b8a88fcd171baa09fc72b5053a9e2219a793c12f007a04b270bcd09068a02040974b1b9636164a433ca871c2e2f72120c8670482081ca0c4dc5840e0f648c1400f801e006406d4d0d80aa1a5c9364ad987e2179456c8f189a1310ac56c40bb8ba6175c05d4cfb88da276a653d263060d27f64fe8dcd1b8a0a0467d49fd93fa343413a8d0893fb09ec8dd4503885210ac281817a90070a7c9be4719885210ac0bd853722d91c4e2ac86628e0f17d468d42418482414a2b5c7a90d361eb22acc60910061f344184241848215641a383cf223e) (ReplayFast.packedGroup 6 0x1646398c95136a320429a8c9118e636d628e8d8c936b32444da8c929b4b0fb469ec20d2e6127a64f4977907d92fa6106850a93d32aa402c8c730bfa27a45f483c907da08349dc4be996c63034bd48be693d30fb41068c95065e142e4318a730792107a1f6cb2d155232345f489e900b231cc1f680f312de3d8440385fd17ce054c5e590791d290fb6aba835107923ed4877905707da426c166825b05fa0bfc285817b29c5323e3cc82ee97d327a4ba98aa9192632345f48b6301e625bc7b081bd18ab26645f343ed8bc617941f64be993d21004556d58524063cea555c5e3106129ce0118f4893d3303464689e9155a2cb4555902d14e52aae5558b8117d12ab65968c8d13d22ab47ef8bcb186f08047374c0ba95a437ca6382c317cb0d4c0404b7790da4e8a556d02d19252a9e2888c8093d32cb45f28c8d0282016463989e9181a2a9c4308a7396ee4e5c7a549e9981a2f94646805918e6302c430834713d22ab4867939714e527a61e485fb102a03cc4b6896f122227a2605c141129e32425f2cb2d191a01646068aa90ffa070c3068c730bf603cc4b6896f1ec23e1c90f881f097a30da553cc0d129e2a9cb7b8be48263596c1da405982624bdc5968c0b00b22aa479d817524b62f9a61ec5e30bca3a5202ccc0d02620164605964f1921302e106813096c31ffc1fd939f108222f44d989c31392244c46891711a792d0e1cb909305d522bebbc8b62838f0f44b9681c680b32f2c02c83d90261016602c84b10fb622bc1e4802328c63232457c0590262218c4574a25856a512202cca251cde0162512c13100b20f245128aa590d24e8a512cc950262081402c83c9144a2a945398b2987f638f2552cb2d16c60fec9298c93119617fc489902e944b081420a8aa907922cb45b183fb24a6324c46585ff122627a2098c4b10fb6323202cc17509621f6c5f38a2500b24944646405989621f6c0ba8be7144a01644348aa480b312c43ed817517ce0cec51280d70ec621b42a08fd7026204b402c8417079e1b4c04d804105ca0c0488c4a2587ba08341008a25165205045b083b9181528961068201191e2d843ff8a24954b2a9492d8b28944b0feca9d8d4b06d2387a511ce8f1cc527362f887fd242522be20093a32406106a3edc15f165910ee43a904482bf30f485c815e830749dc07681f682bf40a461e8183038617cc6398fdf0876057c61d88af1685057e5b18c73030630f4814815f139a10ec7ef81c30be60fd44d5840919220c4c3ed49cd88763f7c3f8818f0c3a288c5128875139a0f3483483b51f9621541a9825904b63fc417f82f92db92f260a389fa82bf057c5e548af87ea26ac2048bc927b2503a0afcc73030630f48148fdf087630ec5b1818f0336070c2f98c731fe60fd46aa83b91faa077c0a380312b3627ec62a86271b4a25b404e8ec7018a3e1444e8185115e057c1dd87dba7b22e7221dcfdf087640fc8cd8c3b16c6150c0e185f31aaa3f540ef8147017a113ca8585d50bc61382227c3cd089e0e7434487da88773f7c843843b2335355645e8f611d8e25bc6da443b9252035c8b985430fe2063c1e693e51aaa02544fd843b02c656e26aac92901ae0cfc1e6871d0fe2063c45982e90ea241bc6aa519b8c3a4666011904aa10f40fc7ef50818126531a814cc3d030640a4b1791e907a23d6c8168349038617cc6488c9318be1ff4310896d12de24447b08f87238d3a160119080987b060c30e8e8515522e0461e87f1210e065cb6d8da32b26175c0bd953f17ce55348cad4b30809421e0c18e85155203cc4b68ec7210d45aeaa694c7011645860c980ef01010e669d08398a10f30ec824cfcd16c530f60c18e85155203cc61e8b63032e30ec81dcc95204b25b47ce87ff07ee20fc3f29674987b03cc4b68ec7219e3f3461e4e85830617cc812902d155203cc4b6896f12223a141e4902fa05e27a2480d77312013a16742818293d3324c5e58f871ec21ff44f4502f86462f2a4f4cfbf103a4a040e189e907c940a60c19025a72e3f7e64a8f4ba19e2d8a742caa917022f9a709d543072d37f64b6896f12223d846f6cf87038934f60e28aaa97d7104c6c449e9856a27a25bbcbeb17022ab20c1cb2d181a060c5bb8d3c9baf56145e54d3d9cf22d8a699c24f282e0cac86f809306b6507caf394e498a74fac1a890488e2b033c25481d301de584a384c7090e29036606c942e96ef2ddc0c18c73031e30ec699907d079a5cb469e8a4318a534ce61d861d1a66414469ecc951f4e324a699cc3b1a6653a481f93d90ebe17cc5f38c81173a3244b078519232a2492699c61d1a6621ccbab8bca9a6726fc199840507a6093ca0b8093055656a402594e498e3035c39182e898a7201c1a88ddd07d20b343ea4bad85821c7406b951312512eae4948efd20092dde0c18b6587a231ba5a5c50b02f527ae025959493d33d847c381df103e204e05e94488e8722cc80246efaf7e26ea0c1cb2d03063032264cfdf205d060e4098aa9030641dc30e90510e85060e83b881315521874639820f030627a4abe94e91f6a1bbcaba880725361d7c0bd87d483071874409820f155205d44f48c3b099220e40c18be6899330ec30e8873099232524f4d0830e8730ec1ffcc952eaa2d8a0c1c0f312e23fe44b78f610b6617cc0a983bd1a6607640d19035214607741ff802902fe)))) (q (q (ReplayFast.packedGroup 6 0xacc1908b4911775d948f88c108d8f1004107855d02822f9445d81550d8e05f41db83811a612f962ae8141076a43bc0be86c711772abc53a9541151d1b1e9078e9a84731004028820f04720f2c3638d74869b3b9c1a646c78d8e2ac41898a788d8f0acc1898b6b23e2325a159cba123e22cfa11cc40100a2083cabd405184723d6c0284239865601420e5d59307960ec45f282b280a3100452181970fe2564c83b80512db654fc6d187570bae179c0e581cd02f608e417f82cf076e3ca4a5983db1d1e020445d82ae84731fc4200953f1b4605ecb6d81cb0376290c0cb959301f252b41828259134a1b1c11c82a51ec2247c4b78e75192e2e841899053081908e6bad82391bd91b1e12c8401080a4fcc17242a58bf2002c0ee819582aa2a1a028c40114861004363809900a2065c15283db1fd901463af817b0eae1a6c20086c70aba05d430c90770fe25b6c0cb95930bc2072c6d383db05260aa41db83630c961b2c757829f2db607340cb80f9060a06544d282cf01a601426d3c7f12a46369c1d846c79e961b1c7adc401064a1014a9f4f4b8d8e0a9615282911e531fc49c74ea79e5249dc0bd8ea69b1734c46c5855f1b293bc62358d8a9cdf39bc7f446c78d8e5254a4e84011de22d84a9f4ef188023bc485b953e9de31b1c200840510e928fe42a8a3f10ad1b1e07c96b30ebe1b1a74dd647182139be2d2914a8d8f5bbc36384010d361d5c24591ff2a7d1b1e0bd869b080221d473794b70dc65d6c3634195832a4ed2737c849080221d40bd94b1106a175cb6d4d659aca35ec1398cea9ad34a146b44e1f85ce46ec175401b803606248da4dfb85ce528c1754ded8ebe05ec7de434b837a17e40ee834b1edd32460e18da10ffa0f92640d61d2cb525961fa89438ffa070c204891d123e24447b08f871b420f8a45fc8bf01c9230e77284550a2e353c27c47bf82ba49d22c8cee5093e144c37e860f0a9e22f446188c7128e250c4d189bd09e6131c3bd87792812207c2bd84570cd60c4c2c887bf12c931861a491c68447145c1114c5f8a825f2a5e5c49d0d6f1d7c07d46959d3622e2349c51f0ef5164635b86930d2a1642554c3c120e124f67c389410dfa50242af90ec915f33e42eb949a87ff1f6c1ff94df127a0ffc3ed8763115e2aa45208a3d16c632540c083f9236e234c4e586db19261814432908b2186317c2cb85990b52318439b8bca98c332545b183f9181a40441a48c6107720f049c18b9c98c32d8c0c091b7119a3fe474381a502a601c45f38b9d07964e0a457d77907fd024612783270796024486f86bf0d8a0d5433182c5194d0ffe49e8141191a17cc2c988af192a0ffc0cb96db204a073c60648af87fe1f6c863800f2a7d0ffe00788af18762aa41ff8c8c915f24f43ed800f155232345b190ad07ea40fc8288c0c8fb7324400788af0fb6318461d8ded192a16fc104970d173a0c4c86a8c930c0a42c43198c5f0a1a14d43588c812c4e37ea6f6cc3b27b22e74189914d19264bdc63986fd249e303483e94e913d22f9c3998c812c1e144c85d47db915e32342f9800f18761f6c28f862712f240cc4b68ded217232540078c3b191a2d8c7ef976d2472303439980dd17960c94a1d4deda7b22e74189960f17ce41f4606840907ea318685c8b6293d7024c19594d327ae0f4c127859721be0aac4f594e49793096417f95ac9487458ca2c8a3f900221d246fc3b9179122be6488aa918c224f446f88af181a37b449e88df18c222bc606910d192a20545b1818107f22ef4ac483bd1c3d0b2617282c928e522be4578fcd119a24ec0c08a43147e181440a8f5d2c620f045f38bbd173a556ca6394b327fa02446398067192a317c35690610b6a14748094ded902a5bc45de4c619552318449e88df1bda323270fd58517cd37b65218a3f20ee2d8cbaa8c9517964a6c74b926105820c942eb835d1b4b1c3c20d4c61955231840cb893d11be28fc5218c8d181a03cc5c08be717962d8481d4c61927a3234079896d1d8e412460640d5832e5b6c07c93ed01aa269262ac3cb18152d860cb907329652c6e289926493d314d43af93d10b423fa246fcc9311be18740a0800f0fb612c458d896f1f0e21d464891970dfa3034900909f1929237e00788df1876324c5548c8d13d230345b0908d16c52d862ff8a3d14823dccb88817907822f9ca698b9c93d3324c64888af0bfe43545b0939f0ed226d64d9961e92b7244c6f648df927a237c64a800f213e21d48468b631926324455481bd1bae2f9c4cc88bd1ec23b1c48f91372c1e03745e59527173924f60078c3a91bf303446f800f1876324c6488aa9191a4f344d98ec71f9a22ba46fcc0d1926237c4578c8c91bf1ff400781c318762aa41fa97e51f9922361118071111a24f2045d4c70212022a442c7ed0761168e1ea8c6e8837221474543ed87a2106a007cb65001d0ebe1e88f5a801f003c59640598e2e1b0c3d6400f801e0fb4435820d2f45003e00789e92f3a0fb2007c00f07da21a469e400f95522d8c1f6805913d226d41d7820d065e32546488c55190214d407e91391e4e04b463080db001e237c4ad809b0b4616847784c61865e0834160944f060a4a541e7805b1d72026a62ac20d18e631546308eb90baa175c74a84b298ab1ce428981bd0fee5c1479d88bd18a90ebe1d783ec936b0fb46d28863041a) (q (ReplayFast.packedGroup 6 0x231c4de8f61123e23044ac815d0aba07ec02884ad04124e243ef92f71a7217e44618e3b12125c4c6508c671036159c2a38daa9213583c5d287c72811230e63c960f17291df62ae81fb00a212b410493890fbe5c6c6ca46b7895a07ec35b89e917c51ade02884ad1a7207ec5f8820927122fcc97b8be10a2653a43998ee517be151c6c644ad895a230c3be86b711bf05742fc855d1cea438c5aa46b78d6e420c3be88c3095a01442ae91ef1cea2dac4bc90332c1e27ac59f477d895a07ec5a688c3004601442fc877d17ae0fd42d5959d27b2542c5bc831317e11df625681fb169a230c35b802300a2420c5f88e7512de25e44b98f612066268c0c793d922c62de4399875f06262f8c28c877d0d622f7c7b888df0819230e25686b703f601445f68b69037a002c7b0891f0f1f1fc49ec90db1742583c64b47098d9253fa35bc1fb00465baa256d0b900a107ee0fd914d03f6537c3c7805120fa0f340fd8709038616fc51a818f0fe24f942fc854f2dce0ec41a984ad07ea2bd2256c5bf16e22d745b5820914be06dc5af8089095a1ada3c7c05125ee07ea384c5bf031e34e497b970d041230546028b7f036606dc751814700ce300c3588956855b52cc5dc41fb8e1240fc384878f03f6230c1fa8051079a063c2fc89090b563554aa0959d1faa051c4fd975b1002063c1e687f127ca4f648b18ded0ebe1b4c3268c510a9a399436a940f055924263848051149610049ec86d50809230e028907d1772014483e8a1f0dab5d6c400818f079a1fc49f291631fda41a41da8dbb179107ee02881fb079a41f40c785f90aba2d745b48b530b56164c4b78f611faa051c5a489fb16b63a8428d842f0f7a52241ce917d1c8e38fc42c86d51d6e39023c7c70900a2200483e86190c1607ec8f0818f079a1fc49f291630eae1d6c3ea47098f1e1c24461805120fa0f340c788bb0c2606f4506890891871e3c38489f9118628361fa8e3c92031ff40de86130bf2153c4898f87110e5bcc7d880a112025af2461c78f0e1227e40de805120fa0f340c785f90aba448c4b6896f128e3d840ef81dd028e05340ad89fb1806306c50e8a190fe24774b0e9459182a301c39988c293f3014483e83cd031e17e45b48b7116a616aca8681c312de3d840ee814713f61fc40c793d923ba0ed4a2c8b3f1d6e1b4c5b582f906263852384c78f00a241f41e6818f080217e42a788750e1222ec30981bd121227e445e8d55193a31dc50691b1093e32124fcc051031e41f41e68613037a24242fc89f903bd283676391b1288658da4fcc3f50c261fc4200854f209641a43fa83492dda0f8473a89151222327463b896313665412484c5f90aba153c6089123183630144b78f6112823e1c0ef81dd028e27ec6018ea10a3610bc87684bd102e221a45dc5f90a9e2da45b88b5316ba18342d585930ffa070ca834709880221d438480508f9f03745194709a2e6150c0c783cd0fe24f948259069076a17542f1880906a6096412d87090c7213923c7c05103f70f340fd92688d2b1c8c9954591a81e2e8a222c7cf06b10d2e4f98da516e108c671e84031c5101461188591150e05742228a8f0386014415288c7137a1a5453a8d7106962acc3de96588d2b45d47d68ab28b2308c42228a8f00a21fc48a694cb15662ac4bbc8a7507ea27444ea894306262a0c8b58a78888b08c4028855d221a2acc2228175235e2a1a222c231064356145414231864208c42ae805102aa05d422289f7118225648ea85af229a2424b8d93bf2eca2f5a222c2031a6108c619087f100a2157446494e9221a1ccc3ef8db71d12111494d875f0eae08c2222c5af17e62dc40de8385af5e3f44005423182f605542d784010bf24efc5078a11141a2fc45a68be31cee06f40c082a5118216447fc8be12146068438a83b920a6019c12a824f065608c4155432180a2537c0288321070a11148a68908888b0c84a6995850f1e0f045ba4385864211144fb88c11ff205542d788bb07820e145bf9765167d0e16aa6832b02fa068403383850d2927de0aa85f9117207740de8b52917722ec0be81812a9a2dac5a98b3f11720c4ca7b48bb82aa17e48389647116e47b45a94445a9d21ccc1a8880d0642055402885f929a656143af947102f61e3c1dc83c12e5a43bc7cd8b3f17462e644fc89f705fe05f40c981bd1eaa0fcc0ee87bd0bae179478c859106b22e54a9285410c721114270478f82aa16bc2fc878f21462d223c7c8b71ff23d8449081dd081a06f4a078b6a86435de4028409981ba1ccc73740518802014419080992a151a566a584031a850c86028855d028217e445d831106421a545578a750f1e2a3c1fa959c8f1f1fc4406878e92132dc4bb28c1a91770d941908695139e274c53a8aaf0802083c028855d028217e42c9896d12de25c44bc8ec71ec224ec81988bb151e0fd4aa08f852c6e3f5490c8409030a061c06e809d02b602f443d8127025a2424033850d0a6e15241e38aa3153e0a0c85948bbaa66014234ac32100a215740a0953305650c86028823988025fca028c55d00a208e40ba83210d291b1e5b48b4d0b260ef48364695955e29d48f78a86864310041079108856722ec2fc8b6916a61a542c942398fe201442008a3f0ebe08e417a82f91f6a1b1c1dc83b502fa0acc5578ab114ea2a8c54781bd0a320fd490842b38782) (ReplayFast.packedGroup 6 0x56e0a680c504124bdc2df838521722d4c5ae8b6b16e21ffc30290b10c662d6c286853503ae2d7a0a6c0c5041216fc1c280510bf205342a586330ba6175c81e89f313de2d249988ca91ece01fc01f808927e64a0c9a5414d902a0824200886f029a4324b55414d902a4bdc5ae840116d621bc923924b16bd02862e6838507f258e44e989cf037a0d9430885f90a9e22ec54787ff273e1624a9d88bd1226221c0ee81df07c602840ad814d0dc20aec47788ff10fa0d3c0c387e720c122ee1c283f92c720c82453d585177921de1f0883f080e183e1a487e52c0d17362e680c5089e183cbbc8a748c1f1d8c1c28399121e2d4c48089f70ffe481c45e8f6112223e7448f83e31082102420380a707824c222e6c385089e137c40a8399121e29d44f689f116a624044fb87ff0b99137e1c2839914ea2d4c5b5894316e1113e062908d11490e16028839916e606f42278bf500163d8448f88bd1d8e0e1455a80c525ee0824b868c7d174e38ecb0783bb18d6328c2068547012a422c188812f194a03749df857f03cd113e062805107322dcc1c28ab50b7e06f42fc92f7041231f49988f67012a051c35b8c6a870b06f402885f902aa5d940c0838503ba30745fa88c129a63fe45548ba6880b183c8c943c7893a137a1ccd779018b0f1c22780c511be10141cc844e818b113c20280c5078e295c5eb444f880a0f1c60880c517da0dae3ff83f702ba17e47ea88bd12220fac7b0891f1f3a20fc203857d06d62822202c0c5078e01442fc8c9f17ea2f9460e43c7878e03142278e7512de3d8483b84050f7e47bc0058b7103763a5c5a444059cea25b42d585f908022d341fc8fa71f2e48e4ace8bf30e660374188910328761012227c3c720ee2da41fc80c517da06f400588bd1d8e46dc2c781eb01ba05745aa95b52eda0c441dd873322062e821e3c0c500a2327c5fa83c723de2dca1e3c051193e03145fa87bf194a5bc45ea42b38bae179c99441a796925d5454140c5889e0d940d380c514ae39d44b8893b12de3d844b68ec70b5617e445d82b31202243c5a98a1d14322a3c0ee81df2b3a3e8c7cb9239236e063c1e6814702b6053404e818713f621f443b8c03114e241c07283c709de0a04141967a917722ec20094d32b0a101252bce7512de3d844b68f9d122217e40e187ff07ee48641f183e11faa20fc420809f0dbe0aec0a687e71d5122feac28d9f07f22d2245dc44f018a069c73a896f1f0e3d844b689110bf222fc480890f12aa1ffc8e483e316e222ec25897e292ab2d4c7d38c1a921f0fdc1fc8b52920306f40e18b52917f561445288b99f4e2f4a452d5851691113e06281a70733065c73a896f1ec241dc85c96db204a06ec8358a8e818b069c30883650bf2153c1cc8b69037a0fe4b1c8aaf031e0f342278c110ffe4e7c2c4953b110e22f44aa891303ba48641f1814702b6053405086e113f6319415d88ef11e223fc44f96bd1a360312227d58517990e660d3907718220fdc3ff81c3217203e455788b9117a3d844888f9d123e2bc20d3c051034e307464f81c30b56014452d8a5706ca17e473a896d12de25c47638f61127641ac0ef81dd156a051c0ad814d031e0f344fd8c6b21722dccb1b8f851fe60fd404e81872b3a220c43d890f114a0f1c14088be834f0e640288c9f00a2069c5b98a5914ba47c48548ab4873324040288c9f0c1a17e42ae854f194a39d44b6896f12223d847c38e15183a070c45c87fd1faa48647d88ab5115a207c0a380bd0f7a1bdc25e8c7d079a063c4fd9539089e22cc19f83989c2b014449ed58517a924060288c9f1c2a2dcc8f88ab5194616ac2fc8901194a24f460e83f52b3a0c4c5ea9081174d24f652c8a5d2151240602891f1156a39d40c783cd12de3d847b8814713f631ac290814d02b606f42fc81df14b229741b2893d18fa38fc60e83f5120138fe38a8c529c2b42e40288c9f1cea25bc7c386bb1ec2328c2fc8ab502aa22e45028c1d085a069c82d8f91194a422440f811102061bdc37e84e318f9384e0b48233072536ae07a928327e608cc91148bf850622fa6d3c71b2c45369604994e48f6b1c743da4d71a4c610ac8fe817a9a971ef4a6a4d438d7249ac03d4cb5a1823f52515c3bd02aa56d4203858f14552f960ae913a8f93070c3ff83f717ca3f522e6c7c9240d03ae2e585cd038206fc96f80ea97cb051c70944b7896e3f525e4c18b07620ed41a982592eed075e39c81d695e3102442083e306222bc23e4c823117a23047b089111f3a256448f83e30f920f824abc7f7117a231c4ab4b5587f20574bae49b98bf226e257acf9d22b926e641189b923a92a261798df4941f057454449018b5639d44a7890112dd1f2637087b10b5e17e441f84070fd21f224fcc5412a3d268e0cb902492e719fc36749438fee22e41fb88bd118e250c4abcf9d137a4e9c420490984360864155477d8bf21f1c7bc91f8870b06f42d783848d6f3db49154565a452159225bd0bf2c1d12b671281fb880638e2028c05103f6008ca854051896e07ec35b84ad00a2157497b820927121f7c6ca87c72c525c4c63d81c31c7631a42a38d8d0a2655dc64444b783f61adc5eb81c3095a01442fc854f1a724bdc1048bf117c24e245f987fd279a297c65a89b313762f8c45688c50a6a486425b8d8c8d6f1adc02884ad1ea21df40de970d0016))) (q (ReplayFast.packedGroup 6 0x3d844b68f9d0b6617cc05086c7169a2dcc6c383112eea054c1ed81a70b1e422443f49a3864203cc4bc903329a6252cbaa8ca329e62e9a4a5cb6b29e62cfa2e1c401088a21cc032820f16d253d464f4445a13e01942228401041e01443ed84010b8621d2386c4010772414c86f94172531170e756860929d21d7c0bd87f1253655d449f87d30ade3a2c3868c510a9a3632222c065155e2da40c08c97148e292c94d880d00a21f6cb75844517da0ef40a994e91d5a54943af856f190a31942da84550a2e22348518ba11ff2093c4a58bcd01ba565a222ca471496203422290550e1e2f3221dcfe318c9019603285c3087617cc20080f920ee1b8455a8a8f2346065c1dc90531cf64ae2370c5f301e625bc7b086e11702268c5fa443ba0ee170c032843b15622fc45c08c14887701942e1840100a21f6c83b80f91cf610ec30485f3151a2a3c54381970fe2290c0e18da30e662a8c28c862712da25e448889472066583c53c824f295a0edc15a83491d1e0f9494b85c90b724f1454f4a8d80ca170c20080510fb641dc07c8e7b087618242f980f312da25bc4bc8911128e3d8481994f30dc2070c5c08b79032e1fc4521824f295a368c39983b7056a2f8c1a48e8f07ca4a5c2e485b9278a2f7a370c6e117ad10ee2e18023080210ea2e1c5c308022a3402887db10e65b6c2f3902a951b170c032805120ee2a3455a8ab311762a3a546c0650b8641dc079896d12de25e44888f611f0e40cc5468197204a32946518c9129e60d24a6c8ba6951b03cc4bc903312de3e1c7b085f300a21f6c60a8c1b183a53cc0cb95fd16fe1ef41e5824f0b4a0ed2491c70f20a9170e20080510fb62a3430481970fe25534ac98da302f646522d2c5970b4a1df483a4065a0ee3044557892317da0ef40a98065193e0fdc3a14065955e248c5f68153077a5b6c2f390771822325c5238a4b00a21f6c3f891631b461ccc6428065081a247448f89471ec23f542e185fd18ee03549e18c6480cb5b6c2f391630eb61fc40e685d701f239ec0cb8c97148e292c188831317422f341278081076e3a3c1b192970c9616542dc86cb00ca0abc11689a4924741dc6088c9700a21f6c200892310e65edc64f492388025b6c2f385d7032e2abc5238a4b2a7e1fc48b1954d29665d6c6d187331bda2e84a078c850ade53cc63289230d62145c83f483f8b0620fa749c6fd12823e1c26394bd281139de30085550c2a42c46cc965a9cdf4a2c7e092a5059139966db8e419bba06e23e5c7b10f9506e640881b90cc538ee2ff81bd1ee65c444ab95cc9c2b247448f89471ec240526ccc209297535f619b822b0161255e1fc895721a919269d985350a8e150472791b92216191c3248d7c9a930b046fd4d1b87f22bc2681c1bd2e1e56d24d3c5f31aaa3f52349c3f9134e0ef40a985c50d2532be3de8fce97ef05ec29b850297cb498c7c94b5582124a0c0b581b495e306041de8f5e956f096ca164aa98a1e450a2c8c5f30b21296e0b5844294af458cb968dec94571bdcaea493f9bda3fa22bfcf711a063d842bf893e93ef17fc0de97111ee61b6c1bb900893a70604bba49cf87ea42b24b2c31312c9259e2c19124922f0da448b495b956e2e045fb494382ca05ac07645cd8a22173493349078f82259a46fc3f70be61ffcb9f8fd491771fdc2f983f71bfa5cfcbdd895b13851df62eb81bb1f511ade3ff83f70d6d1d0eac786928dc35b6c0a990788d6f054c1de86939f12101c2c7857d210917368bd86268b23147c313896f0a0b3d844a08f870731137e24f85132ca90e66a0487bd0dfa0e6440f444f8a0a05ea1e3d0fb1e9d0e668769089085a3dfa1c2c43d0ae90dae37e869286973d349c88fe283d701c423941e98436087418241b78bf21ada0d9c42d078d05362a5979a818b24a47eb874281432d341de8a7480ff0fe471e40518142053402881bd018a082497b85bf070a17e403f834b0c0a435c85886330a1a14d41cc836b001630546039627117901fe1c2805107f206f4062820925ee16fc2fc834b0c0a435c858863323a6143429a839916aa002c18888bd1ec23b1cbb6891f03d207ac399840702fa03741dc83bb036606dc03f8093007e1644b8a8f191d2d0e665f08bf117be2f8c2d6842f2c4e1ce422a8ecf126e5b8c3b9847086970e1402883f9037a0d2c1c280c50efa002c7b0970d123e42945d2434b870a01441fc80c504124bdc2ae8be117e65c441dc818f1d465eb46cc8bde80a3031410492f70b7e0e14028860521ae42c4319853521720d2a028c0c5041216fc028855d08021f7c6cb8d9510de5c6c2a590c90c650d2e5a68b5d16d62d6c5af815d03af1ce4ba7414d81420e14200814d037a0fe41529639117a3d845438ec72eda247c5aa81eb0e66101c18880dd2206414a0a6c0a1029a0e6420083db20a615740ba8b4d02ba35220a6c0a10aba05d406281d7029a3a4c43291b3169905361c283990299075e05080c503ae0d2cbbc8385121e2d345158a74869703143028815065615740ba8615211a2d344f78a7502ba0ef41278b4905824984a1a8d311aa632bc6a4835d07420e8c1a586a30c5a169a0ebc0a1070a031426f908d029b2d345b88a750fee5f6a050c0a1029a03141048385030f0fe46c4414d8142113c0a6415b879a5b9a0a6c0c50b7e08240a6815b0a96562c31990c916e1) (q (ReplayFast.packedGroup 6 0x1004048820f00ca072c0e682ad0be616ccbaa80f30d8e02845a6896d12de0c440a99775128e3d8481a858d03b2077403380bd0b9656449f38b5e855b07340e5809117da1a4c5b441cd87ba0d9404883510802083c02883ff039a20543eb8d951b021ec41a687ca839b072c0488401041e069c43888be839702440d38c9f16e621fc0d3893c8123069c0488aaf156a17cc83b8a8f23460fdc3ff88df03962a1c1b483eb122a244c7ed89c32e79072e2f98a8f07ee1ffcb9f88df028e468c1dc805107fe072c30487d71fca16a42c9896d12221f220e5ca8f00a222ec5594091834e41dc1eb809101e625bc7b082ad20ee065c02883ff00ca5b6c2f281cb204a50e4b6d81bb0be61f5c0cb81dd0b4a1df40a3915b0b724dac216894283975b6c0e685e5012203cc4b8893b12de3d842f9805107fe0ab43eb860920ee069c0328c1d24323f542d280bd028e072a048c1a7193e41dc60887ff07ee291c52582ad032e0194b6d81cd08e20f045d08091066603e488194ad0e8e0b3a238c1a7193e01441ff84070e863e2449081470fca163c2be8ff909b6456c0d28c6500e22e82156d077034e0ab41ebc6e1034e327c60886b717d90ab615680f312de3e1c7b085f320ee065c0d3805107fe0194b6d85d7037617940ee814707ae409460d8d9b0f7a3f942d285770b7210b48ad943912850f5e2f980f312de3d84b6d81bb03be02f40ee8147039a17942eb897112763e1c60e8ca5220e1ef42d281cb9fca16e46358577085a29742d98197066603e4a1c8c8b0a2a1154239847100ce01c4356920d174e56f40e542ada0ee30440d38c9f07ee100410bc8711c7907ae326865d1ae1069e032903f00ca01441ff869d034e2404200820f042e17cc0f58a8f14ea2acc3a889d3134e0ab46aa83f506ca077cb7983d71b3a00c4b5f809f26ee4cd20f5c0f312da3b1c4b2950b0bc650e40f5496598363f345b841eb8fea17542f9890101e625bc7b081dd028e3e1c4b68ec713462cac40e85990b721ef4aa68577085a250c7e68b5f16b607ac59f4943980e300c0f58b7e8d3b54cc03243d783861ff41f182ad8ffa17cc02883ff122a24447ed88c5136603cc2c9862724323efc7d8881f0b52130c0a387bd1fce2a8211ccb5f08aa2d6a10bc1a716d2100410780652a6626ac60841a78472019615680510fb601942dd81a7192e328c2f9894316d63e9c4d883f9194241ec5f8857f080e051c1dc83bb031e06d40498ba2834f01443ed8065055a10044398943042e069c0c785bb07ae17cc4b2890f0d3a26c48e4857f080e2f5c4b0c14707720eec0da809316fd1a7648785f316a62d3451a88df23461ffc4b683692f4d0f5e02887db00ca0ab420088731286085c0d385bb1496291c64f8bed18222da44b0890f1c764e7cbd983d3049e0cac0498c9d117a0d2415894e50c12580433e81470d3a3f5436585fd22ae31da0d3c0510fb60194156840110e6250c10b83d70b76259403f85f30b7627cc4f78b4d034e28d44bc90332c1e2cfc1e9824f0656024c86f82ab06b648ec11688b8946b189c7c785190a3e2d6c5af900716b922e61e98093283d069e4f789f3031e16ec5b881a70c0e5a945ad8f8f12de25e47c390331172366cb0782c10f7a2cfca568fe507a64f6c0b28b5492cb17cc5b98bf512ca189c7c785190a3e31ac645900718f925964b789791ec240cc7b8960f028e36945d343d7993e01fc5b44217831e16ec0cd805120f605b420583cd036a0f5c08f8113042e25842f9896512aa472445d8b7092cb2dcc60e8ca512ca2e9a4b0cc9f18222da45d083131f85085e1b283dd2b0a0d44a078d451bee347c0188216917322e45a4478f885210ac5a542ad855a186402887db00ca16ec2aa84010f1e325c60a85f30fe228fc3af894316d6269c7f98147077255e24a1d0b900c91e3e15680510fb601942dd89611002063c3f88a3522c6564c3af8a8d028e250c480878f0be607747b0896f0c4e14645af89a7180d1e3e2dd8a35031e1fc4ac98a8d1286051c40091630ebe4f6483d86190aaa30445f68b6917420fd43c783130776247465a89110b8a17f41f58c7706925a940d64a8d9002182482395731fc9250e0c787f12b2616ec51a816b12862694753825903523ca24b0c4012332100443a80510fb601942dd816d031e1fc451a904b2b26175409c8591a2ca2582156c0510fb643fc03286090b76063c3f88ead2b2624fc3e995671d15069e5b8859116b9019620081a700ca083cabe41a7834e0194156844513a7100410789a314ea2a3c4d5c3f51b11268e2f9890101e625b44b78ec71ec207740a98b4d1f9a2f5a222caaf16d23044b188bec855b11142f98065034e2404200820f00a21f6c1568a7515622a3c1fa8d551fe63f544d584090772051c541831314f254642e1c7d729110ab62228065034e100410780510fb603cc4b68ec70b863f3415688751b2d0ab650f8a1b0c120ab22e1c44501e625e4819896f1ec217cc0d3806500a21f6c20089f313de2d4c7ea894b028e093caa683cb0fe20eb42cc8a3f06aa3ef48239557027111160d38065192e2abc5b48c111f9a3b1c48e8a4714963d74a7983b9179a2e84aa694c722c2302a0d3c401088a21cc032820f034e29d4a7a8ab4834f0194222840110e6170c4d181a72eaa21fe4e98bf4834f100410780f312de) (ReplayFast.packedGroup 6 0x51cb58832080d31fdc3b180650a961cc41048f7b10be11cc2ff83330c0216dc2aa861516ba27cc4f78a7509422d7c24f806d0d2606ec0348f8707ae366cb0f8b49017a1ef437b9585276630b494c94fb0d1a064c732406980ca152c398820900da247c034840c80db29d42d280a080d301942a587310412247c3448a7509422d7c24f87f7066618042db840108061a4c0df81c1169222dc53a89f113da0f741609585169a054c0cf869d167e0f6c034828504ee01b443e88ef056e36f4be78dee8d3b0b044e18949049e52b4a1a80dd0e665ba441e46938fee18442ff8b492b0a2d344cc88bd115a16142bc90628d1329d42ff8471080e1696a6983c1167d1286199875301fa50ec5a4447380ca10245b98ab50afe3072204c90100ca243c3fb838f2cda59ac2d2891f138616244888409080e21045ae8a7508e60f04250438f921e2d4c5478a19143a0e3a2e6ce8124a516963fb86110bfe59b4b3589c312ce22b22bfd66d11963f32282c6fd0bfe1dec28289a089b753a45b586fd0bfe29d426d857f03ba42240dd881f137a470c81980a1081915fe53a8b6b0dfa17fc03286010b6e3d84266891f017a10344a58b491afa028226dc6fd13de27cc2ff8065028e054c4d68f2f169a10b434487bd0fa250243aa89bb16be2514a6144c99ec23e1c0ee9583281111ce48083e316a511c63fb8065088a3e1c6b981472d6202843a144459196247c92980a1080d0fae3ff83e3261e21021ebc5ff1ec23e1cba38d72875701941a68c7916d62ac42fe96b1028e561c10b434d90ca5e5a10bcab102a62fc20e6caa302a62f8a0e2c5b721620824b709094834f437c5d040bb87ee085a032c0650389024609c866280cb17cc0488065069a0eac05d90b9031e07342dd907b07ae47245fa85f323923fcc4d383b90776051c0d343d78be62d345b988df2346051c1dc83bb036a024c59f40bb81760d3404883ab20f601940e685bb2172063c2f98b5317ae307448789b1080e25842bf43ab80ca02441a681cd2172063c2f980bb033601441d583d723920fd47f989a7194a37f4a8683b9028e16c44fd8c6a87af01445b888bb16e50eae4aa8c1c869b024485c85f30176066c032805102be30345b191c907ea325481f950b1926178c6fe9439154e58ca167c5431db90ab676384050b0a3e120e2c0bb182201940488051191a42e45b483f50666070c0cd81cd193e5ecc9cf85890692247445e89b31226101c0e28c9d20f62fb41dd8369174207740ec9601012617f405e87e518ee483406e8990839b16ec2aa86190fe2542c2f18023287205b41e69578834f5cdc5d341878c2e1fccae940bb830e02440c781a70b76019415685f3059e02ec0e683ab0c123ab41eb89b107f216ec1a643d78c120ccc4f989ef16be03f429b91350ea612ac3a586631f7219f43d343ab80ca54cc0c38091034e16ec200887107562d7c7d38c8887570ccc07e8537226a1d4c25585d32876213439787a8839b0ab416780bb0be6061c048818f034e16ec03296510e2a05ec5af8a39088902ee1eb82cf055a17cc0c38091031e069c2dd8065017618240e689b107f20d362bf8407028e0ee44fd976e839b182419984eb02f617cc4f78b5d16920b041a68e970e3609640e68f1881770f5c16782ad0be60194a9981870122063c0d385bb0176100443883ab07d63e9c4d883f918f615fc2038d9f0a22051c1dc93591cd10fae19985f307ba27c45b88b5d0fee144424986270e661cec4b78f8724023d645a486f70dfe1f04160943b0f52260c0888d6e87af019416782ad030e02440d383d7137e281c0328091034e061c15682cf07ae1c54275817b0be6063c2dd83eb088b26c41fc857f080e051c1dc95f926810faeb5284eb02f617cc5ad823925ce14544b6896f128e3d841f580dd09ea172c24e84c887d73ab438a83330b760facafc8443208e02240138be508c64fa21f5c14702ca06bc04480bd24190f5e2a19533080221c47288e3d2aea14541fc96a516b50eae5a68fa717e50b3e15680652a660ccc1678c8b01fa1d4c174d43b17a90b3e03295330122069c0c38b7301762fd41678c7d066606f42f9840109d61444313896f1ec23dc40ef814717aa02f4160834d049e09645d383bb1b4e296452e818f0b7615544388ca50ae60ba41f985d70bb63c6479b95290fda596a174c39f198e0ba21a6d4352b2e1ccc06e85cc85d30eac1cf9578859f06f4a998a5914ba17cc2dd85432ca21c54b528c8b18d64b9c4b78f611ee2077c0a380bd2bf2110c04495b8855b0194a9981870122069c2dd80bb0ec629245228a4b148e327c5f68b69066627dc64e8609179a0b0474b871b039a0744b1195d51d1622e4a5141cda5164a9417441cb893e2aa20d3c05101762f9c64685f30122019473c8b632a6632544d883f9080e0eec4f58b9c817702440d3816d0b7601940c7840b079a5cb40da80bb021234220d3c0511bad02ee0b685bb27d6063c20583cd1c7e314c0da8b5513f65b8416581130175061e73c80918802069c048820f039629d40c38ab4839702440e581cd134602440e58445039b072c04880650ec60734156975525b62d4a156c05107fe01943b181cd01222da45248a45039630447e688d313961b6c64e87d720220d247ae83b907822e849c58bcc839b072c04881a7193e2dcc4e78c1c8397)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8603480650b6e100429483212c3a21ba190d65100d10ba63f88da2838b07140bd81970c0216dc0ff964d0e6249dc205941521ae151494980ec80d301a4bbc8064855b0fdc3ff81c32cda59ac48f89c3122221da0e6c83f0809071607f87530a664a3a0e0c5ff037a0fe47b987f70f7a3cbc0a38f5280fb1ce403e900c80d301a403286010b6e07040e2818f04123664b8690b12d561cc42059415223614340a381cd055a01942db86012236051c398850d0da60ba4190840118f62fcc6448ba518d221bc2fe960f08aa53a43998e1485d301946508bf1174645341dd8ca307f2340a156c06516ba2dc45b58b4d16be2cfc11c85fd229a583c5b987391c2907360e2818f00ca180410494150b6e42c488d81472e1a01a4369840b2d5607040e682ad05d20c868a68321064a2ef2190c7310a1a1924415940d1b1e1dcc6ba42e9974a4eb463442ad80ca328460a8bf1174645341fa83bb1a06328a0e6cb5d16a62dac5a68b3f0bfa12da0e2c1c5038201a403282ad05d20c8455989d113aa45340e68ab507f22a0c30085b7064a49847008e3d253220ac71b87751c710c860de806506420d8c8a683990bfa0df45de439998fa346c5f0437d9d2e074c930835b2aea01942db86f9229a18041be8bf5037e054c157437d830206f420096b107f23d7c829819d0102343a1b1c1bd00ca31ec5f985fd077a054cb5881dd194a22f446094e913d2251c7fc87331912137c8514321914e0192174c1c1038a019430085b716ba2dc44f989ef14ea01b42fe81cd169a054c5de82afa4c23a5c1a49299037624120e6c6010fae561c0b3816f246a4ecc74593ed237107160e0806900ca24040e281cd15422acc5588a8f0bfa45341fa8ab5273e3f0cbd9891d117a0c4c20381dd177a29e41dc814706d2170c54341cd838a070403281cd0b8a17f463d8c05229a0fd47ae963118fa54ec1dc83c117c20d245ca87d727162ef20e6c06903820ab40e280650c0216dc0e6914d18360fd47ae9631135e0f045f98147174a0ba45e941cd80ca07346528c1d07ea58c44d78bf5028e561a0e6c1810c262404032890f2d62494c57881471196234c4e582af2b0e2f5c83087ff2fbe160c42081cd110e1ccc24e80fa855f18042db8401183621bcbef86310a6a3222156c065194245341d58ca2838b24040e0806516ba2dc453a8b530bfa45345b9890f055a3d840e28bbc855b077482c81472b0e2d320e2ca7503822dc40348065123e11144a587d72989070603480650c0216dc2aa8615080220540e281c1031e08246cc970d21625aac398840b282a271494680b510de14343f8880d29d228b494d8e77035a119428084810032565c37595c107ce357ca068d1d1ad23cac6b641c1838a17fc03480650b6e070415682af15422a0c1609585150e38ec55a94e913d21ccc5518513093e14147498313129229e4ab884f6855f01a40e281c1055e2f0c0de82c12b0a2f844cc88bd1ec23b1c48f91372ae2230a157c06503820abc0c08069038a0ab440a86fd064253a44f4873306c61cb45e3851328190d8e0de85ff00ca16dc160958506c63d844a08f8713320e642898be286c71004465891f129244dca7980dd295a2de48298b9909be5e62190c81500ca18042db840110de06fc31881e32d5a143429a811118d62f5464585b5111a0b04a568ba6855f17fcb5895831ee50ab60de8ab1055a3d844cc8bcf2b0a2fc2156cc7900ca29345278ab1055a328c4f48c87093e53a439981bd0c2617fc30085b71196247c45b8949226e462c06e8c670a8e0abc5d183c1081a2f3c1889585042e2fc40ee90a30a5a2304463857900ce09dc48185cf02560df405e881709990abe195824f295a025cacb95c2855b1b6c1fc85cc838307142ff881500d201945ae8b6b16920b040e08b7329d227a426d873316be0c4c289849f167e3a4ca568949225907065b588150c0216dc2008839038221bc29a8630838b205403480650c0216dc2aa861508020ab41048d9921625aac205886f038a1fc40b281ad06c63a3c3258e4e855b24042ff806900ca0abc19083d707d62a8455a8a8f0ffa59ac15693c117962a8a1f5c5ff00ca16dc2bf8c05183a1bf426480651196247c4a489a1226e53cc06e8b7f0656440c399875f180e144c8c590f30ef2300c22986ad0a8e12621ebc065182a15fc5584321920217fc03480650c0216dc5ae8a7516a62dac9e6966d1376247c4628b49129626640ee8b4d028e0ba69fe96e1298d0abe48085ff102a019430085b7080220e4204886f0c6214d40e08f7312ae1ef4b9281dc83832d749238b5e80d301943b1854b0e623dec104886510be01a463d8b71156632942fe81bd07f22ef40e0958515e22fca0e0c3f924a6234c4e588cb12263d840c081bd18363d7c7e381df07820faa034c0650a963dec42f873104121d8c239806916e631f455a81bd03823d845ea89992b0a2fd20e0c0650a963dec42f873104122ad40df8181037a184c2ff83330802232c48f8949226e037417487330f021d4c3c38c8b093e462c635840d03822e9c5ea958517ea0f6c0a9899920c614b445e88c10af20a1413b8903115a38bc40b837c83830ccca69824f2482025cacb82af087e533a0dfc3bd07822fd4a698ba680d31d8c032854b0e6208247bd885f08e617fc30080692e223dcc3de8f2f0e1a) (ReplayFast.packedGroup 6 0x100482944cd90c25eaa264c6671b0512de06b8ef889530d9431744a38ed64d6a250c2732cfd07ae21481ea893300b45cd4481898a34da239c20d27550e1e1c39454852f0b7c14b44718bf22812222c02f23c510fe106964e884319b4b30440d801e2c0a204c5bb14b5101e024978e804b00948c74405921251ca1f5c3252eb10f9eaba914e87af16bcb9943ab87a25be21ccc80d22550e3e2ee8eba86fb16c4357437b8cda4c7a1b1cf17105d0c861fd8588855714c4b97425590224e14a874239a4c20b041ab8dab0615085e407954e83831a9c65341bf864e50d20dcc4ef24e5068e0dc87f317fd067e0e984a9203501ae3008c2d03a2064c035417f9fd65492050c7eb21a501a63ec951080cb0824ab2405180a201a403287db29be32543b183ff148228f497b90b90412152c1998c7316c6562c2fe83f919261b6cb9d89c9017a23443e7812c80df19f4365406d82de110a034c0652ef201a2035c6010b6e155430a951125323992034c06b00ca02840348815137e2ef2035c0a100d201942db86150802317c38a806b084221bc3f8929b13d201b4037835128e255d482e81be80df100403285b700d2317c43794e90eae27a494d87f108421c542a092f70c024a8c0bf87bd00de068c0a3856d0382103448e891f12423b1c7b08e9d1ff2076455980bd226e067c27180dd00ce44fc192812a838310041dc9053065605f20d1c7f10c0216dc30a8e21037e1edca38417d849e09547e092a5055501be0328069080216dc62f886f0c024bdc951817f29d21ccc4f4929b0fe2108438a85410c2a01bc6508ab319122fcc1898181077a054c5de8ba50582035ca5680dd01ea44dc0df88cd119e15b47fc894d09c2068c24e857b09f501be032806902fe1ef44f4929b0fe21c5497b85b70c2a01bc5588a8706262a0c53c82c1049e52b406e80f5037e051c74e817d1196100c51941bf8aaa3d34221846528f905f62ff81bd1d3a0dec465834903ce05f41db406f8bfe0c44032806902fe1ef40de854125ee16dc0df821717e20ef4bcc806f0a5a16d4127806712ea319a0dfc5ff062206f4a7480650a824bdc2008313037e093c181940f20a62de406b81532ee204aa0dfc5ff062253a4399806513d215040378be31766565c06e91371196233c7c3894d103a206c2e4877509ed01be2ff81bd0fe20ef40a9837b1d3a14b41a488cb00ce51c41db91370326037431c812a80db100403285b700d2317c035886f25ee02844f78b7114ea01b4037840d123e05fc3de8e9d02a622945a6417f8fe254446db893e80df01a403292f714ea01ac5b58b7113de028420085b718be21bca74873313d21fc42a0860106220c4c4528b49167e2d3416080d7295a03740378999037648841ae929928aa31c449f406f917a231c4a389bd00de10dc7f18d4b09c501be5af8b5b0472145c27c406b80d201942a092f7014218042db94df00d601bc55a81bf127a32942ff8a59037a59440bd8bf502a65e6429685b500ce31ac21b8fe3027612548d3867d203101be0de806507f20704559818115e23d7c5f983c129a62e92035c333014201a4452806b175a2d22035c06900ca4bdc53a80a1114a2d340a9965116be01b4a6f8b7316e227c44f689ef02f616dc30085550c2a4a845ad806b0376172c0378e9d0f7a54446db8c2d2532064c720406f96e21fdc199869d169101ae2da81530fee18442ff89990a5a418c45e88c700d601bc2c2858f02fe3e744de85cf230e20f46cd84a30e761f1448342ad9d025062050c06500d216dc15697b5229a4bdc2a08c5f014230545a98a8f183a060448791b7119e234c4a689cb17721c94acd80d7180e42f4423873924ba300c24e858b2b890286034806525ee16dc15697b5229a24040508321156a3d74b1883c117ea2e9caad8bd486430fd440a87ff0b123f0c489831107c62ef415a872501ae0baa050d2f7102a2dcc53a890f06c60c844e590331296101c5de955b01410d8e40a959b17790c865b98b6b2fbe2d7a156c2ad064205ec480806900ca18042db86150802400497b854118be21bc1b18c1516a6286c5478c1b0bfe0e64465891f226e53cc06e8b7f06560df40cc8193071e18e45eb812b077a054cbb843998bfe286c30085b71ec215cc4cc81dd17ae051c79781390fa254921b1c401055a01942db806918be21bc2a092f720020c840bd86010c2a0d8c5b88a5315663d74b1883c107722fcc5d2838f2a450d8e20082ad00ca16dc0348c5f10de1fc42a092f720020c840bd89010c021854b36966b0ffa232c48f891106c60fd44f78a7512960df40c9838f185a2d343de9208871f06640c98639049e0cac2aa838f011603bc254830d060a13944248ecc86fb093c3f883b72a9a4a643db8f331e6d0d8e20383e107720d241d890df02fa3e144a58a74855b0194a6f806925ee0ab45b98c1d194a15fc55a42ad80d2019497b8763064205ec487837d055a0d8c5b88ab32c622fca1b1c0650bfe07042388a74855b0e64199806900ca4bdc2db8f830a7e18041b182ad0332064c1c7863900220b3c254812b0f023764881809a855b01941568b7115665ecc7ae860f28210d8e1cc806900ca4bdc2db80dd01de03d41c78362873301944f781c114a50e3e82e84431dd50df61c78c1a86c701941568b7115662644bd98f5d0fca0d241dc90571d69)) (q (ReplayFast.packedGroup 6 0x22b4462895d03c212ec23842afa73e2d62152c611110e25244e1970309e508f608c8d9683fb05c42c0946e83af16d463b87bd087506c611e83c70475069e3f98db8831b014461d41899ba20d9c70c40b5827a4ac2035c0cf1d3e06240c68638804b02d40128bb3179a01445dd81b11779009601280b500d607f40d38bed03ae2fcc43480ab0a89075e0eb82a513822f5a152c155001e1b1c5eb41d7837a1fdc2ff819b07ba075c0ee88bd118e3b1c7ce89bd226e366c40f80dd0cde1bdc19182c106160fa417582e70e66011c41e8a110fce1fa41ad898302e235020ebc815028e055400786011e5e075c71041a7869a009405a806b03fa0abc0a983d918220fec80882a50d120d241df81a687b3054c0de8c9d2aea292c4df820b18ee03742fe83ab9eae44da1a6c025016a01ac0fe82af02a6066c0de85ff0fee0eac4cc89c1001e22f44638ec7137a44dc6cd881f01ba1ef437b8c1106460b041f49295060a0bac173835b049e011c77e8a50855f02ac0cd817502a6083469841fd97ea009405a806b193e02ac0078f550d2621a42a241b1875602ac007406b804a02d40fe806b03610a960c081bd135e3a1c2e28e8280d701440358bdc84170c941609597295a096c2c4406b8302066c0de805100d60ffc15283d9117a23045fe8ec71ff20b0489b907101ba0efca568b8a80d701ac02881a3069a082c6218bfd2f5245c42fe88d31856272cacd94191869082e0cd834d277a16dc300815300a23ab49308e972aea0d6c94c81d3064a26fc61585fd055e0ee41df8b8b1cde0204a0f41a380a23122035c05117ba1fdc2ff8615033606f402883ab13325ea45148a2707fe22f44638bfd0aaa18042db8ec7128e26f489b8d9b103e03743de8c2d00d636dc9d9929903260744615860f0346155c21e87330ea630948c58c34816b02d45e6820b0aca159e1e88207289d159605a8aae87b306f41ec420b836202d6012820b102a2ef405a8869257615942b380ab0c5e2ca45424567a5762ad22b2c8690c0a42647fb872101561f840ebc7b724c102d60fe860500a21adc2df80b517ba159461d815d0412435c3198c4325ee075a2b2c60500a24bdc5fe8c2b0412562c8588d991886309461a900d2062506205ac05117ba20545de87370b7e18140288c43016a1f6c0ae92f7041218cc0ebcc2b216214d461281d7186902d60288737188616fc30292f7041218cc2868c2b2e1a42c46cc80b51716309461a86b108aa1ce424f8a2b225112ce0288c4287b34e7c69a420b804a159c37086ff041602ac00785f907b22f4c25991830b5a5aa42b246ff950e159c055800f0fbe05d48d68ab28dc300942b38ab507b22f522b3c6db00a207f437f86b718921fdc2ff81bd0c2601440a687092e2e1f7c3ed8d9b19ce05748fc89b3137622b42d688c512ba30940f085671d1a1b82384c6012d551bfe02881fd10de1adc62487f70bfe01440de861300ca5c5c6cd89b3137623144ae92f71876153c0ae8567115a0784370c4bb18551b1e9cf966a840b1ce458d4025804a081436386e116d24e5c36346e190d21b842a285b72e862d322a2c19b0a891b86434819b015618ba36dc05117b91b1e0d880510d5f5de45ac469d8406078a344cbeb1c7916a605e8a248a0310442078d96840b00941028501272e2da22a2c00f02ea05546a94501a72e2d349cb8b7102a64e5c2ff80ab001e5c6c2d7856516e512e63fb87fd18390eae2d793be840b009402883ab040a31021d5c05116b10816028819b040a0ffcb8b89b9189108162db86012fd621bc101863483fb014462541c580a22e2a012c025038a08141d58b6903fa0f44a278bcc875700940e281b0840b009455781c5902a2ef402881c5257642e45ac41c58d6e21a41918a75040a10720c1c2c505d900960288183177600945018a7f14020eac5a2402583062a0c5a4805117763d440124183830607140d88b69032e2abc1e892bd2d0e07f4b9685d701fe1a240bd800f2d1a16a464e84b923f22fb225ccc132d2a2fba0e2c18316d2060c0d893c7155d06c60288c4083071a740d886af040a00940c1800f02ea1f7c5598a870f8e34ea0c1c20527a603fc0bd92770ba200940cb83230b6e4a8c0f18c2d030621ac8d38e8f25164a9417280b105de0bf434a87ed076d06c60288b5900a2312402885ff18021adc2df81ff0a02526c2e886350c6606ec43787990a8a07140d897170fbe391440e8cd719b2396c4d988ad097230aa35bc05115311a7634e979d0d5f0f6453a469d80a22d640288f5115311a4e3e38ca48d1316ec9d4968c804b082c1e8818f038e5a2c0124649a7f2345a317d3a5001d183e62186fd185517763f9911c8b9b20048b1875f02f61d6c16092612b2e0d741ad95ae8b9305eca5945c38fa655ca2d2c0231f95162616092611d2e0d743878dfb21c115fe2dd8da48af70f4c699457985663a5a2b6c71b1a9215b22b9c55f0fb515b638d8e8a82c7058c1a991108a6717241f2452da3720bba048c80b0baa5fd42dd816d012114a640095088a0b17e42fe8c7283634504bd281b0836f05540db412faa7a04ba280c1ff0b7e1402129c253194d08e619282388a03180ca97886f19f113ee402892289f3145c22a9143220a13ca249c511092513de34c873e871f17941c744618a061182167c0cf059d137e1a2870889b7) (q (ReplayFast.packedGroup 6 0x4b4c1bf83e880bb151425582d3056e277458e89df01162c4c2928117020200f472893f10e9618bc8dc8e4708d2395c33d877f10222634230805d175e0b6ca16836115b118be7288e5d0f5a12fc31747438d0a45ba292cd1705a60adc58985250c6f11bc2358e570c5f5e2472345458956382c16982b7165e15144078e510eea1ddc3b7862f1cba395c73080970cf63bea317cd170a8a119c15b8b2f0956382c169808b07ba1dd43bb876f1cba395c730867b22ee0b6c1718df51baa09dc01687cb0b7b34bc0818d968a8b0adc59782d3163a2c4c28e8525901e3942255c2b709560cfc57244ab85a604747288115020a0adc58e8cdd19c22cbc28e851316262c8c8a485d30bc61794255852505c23d0479684948a4b0adc72e88330a890b4e15b8b1d0116349c29282d3012e02343cc8ad31cba16f4705862f165e152472884c11c8e4b5c72b82791baa3b4c77e82d91f6918be569831315ca2c14160922328da49841bf84188b7b0b4c2c0c11f1b2d149669382b705a62b9415b8b1d0896394409187cf0115112e26184c11cba5dfc72344498f2e395a169c2b71a4e022c5728d1700521f2215bc08b08925ab494a844924aa0adc0898d1705a6152c7bd814d08963cd46a9802b020634bc08c8e0b08ce02b496980db1baa012413b8e47248249e453192151121112e2249255056e040c1698d090226345c08c8e0b01165ab42ea85d7270216f42a58f7b00b2034c0668f0727c2391c920849508b63c943aa86371d560d5c70f42b78892495423382d30a9639447bd87631a4e0adc08487e11a5e149404e89511136031a15bcd2708920b4c845854b01160f7468b80290896160409582b706021ea43d582cd0cf61cba225c62f1a4d11262248d17103a0b4c2a58d270e862b7c169854b1ef6112468b91411c8e349c01a844a8893160470582d30a9639447bd808b0892349c8c88e4708d62c3c25f8e5d15ba18de2a58e5108d600bc1ee82db05c637d46ea82770f9634bc08192950c6d1126169854b1ca23dec3f38743161e11bc2358e571c8e1b14224458186660b4e1698e0b0b021de43f596ad24aa151c04b8601041a044c7288d270fc22c7c57f831315a11fae2c087eb1a4e20760898d968fd716041698e0b01161f3c72887430fda2c7c72e87770ede395caeb8e608b03022c3f585bd2d5a151cbe494ed0b011fb62618775163d1fae68b87eb1a4e0b4c70587ed101f046c6cb47ed9ef639448c88e4708d62c543bb876f0eea395c73095d71cb91fae3bc862f9a2e00a4225c7c901150b4e169811f024604540f192551ca2349c3178b2085a70b4cb568605064a1602169c7791a2e022c1ee87eb1a4e046408e810501a60b4c17081e31ca234bc2258df51cba391c051844511d65b223f5c3371a2e1f9c3f4c1251b2d1f9ebcd8743161e299c0388ad08fc31e642608e5d25ea391a3e7c2c1017a1f2417280352616391a3e5d27926f2489a3e4c3dd05820ade6fa809f056e3b8c06047c5817a397417784c50e511f065448d2e8f33130c2628e51090b1214723477d9a5e0bdc6f447799be216021d1c3a30b4d1d56160808a8e873dec3178e508e7f398439dc3011a5d0ae677f8edf244e0adc15c8d2f000e190436f824d288a398239bc6a11ed11ca67708e468e1b34bcb948de88e1305e47ac90652c8118be26184c10c5d1bfe77f8eee8dc34c0c6f4408b81162cc41018d968c93313c62b851d18d9022e045864915922cc4bcb8cdb19be537c584868915f22c8459d8b2d164e07243ff8321093e449a344d43901fa1d4c4c685d30b2a430a324cd97041a2cc21a6c26d04c209ac72b86491ba9022e0458689069a1d64584914d15921bfc5368af9166e365c0c081c91f9a370c46588d31676244c4e587ff07c62104bef876f1ca204440908d2f1a2e014cb5c434d9a7a0d32349cb370e722c9a1a6c34d15ee1a4c56246b785f237a2344c6890d6e1b8471e86ff95f62bcc1fd8b0c8dc32afc55e97b715991ade045914d0d122bdc5628a0d16091a26344834d01164aec57b869396522cd2344c08b25762b121a6d02d01172b240458b31166e2ce4b5585eb2496336c5908af9164e072452f408b9592022c1a68cdb0d122ccc58e8af7165e17ec0e48a5f1c4e2c8a344c58127461696a3183c90045160639685808b130f2471445818b123972045cd970d1216041a68ac713ae2b045658a61157a276437e93cd1cba26f4396903329e62ae43f8808b0b491a266cb8581069a083c66d8b210d1229945378a6b03924f342fd8a5f136629a45e591b08d132cdc59c8af90cb34f349058fcc8b032afc5828cdb15fe2c2c5838af30bf607249e68a5f13662c048d88535093a3dec7488658869b16041a6465995fe2c2c583840d15fa1bf4217862f9cba539c723434d869a38f457d8acd07ee2af21a6cabf15fe2c2c5838af3069a2c322e7c5fb2c3d16d61488de88b5b16d42d68c19188d16d65ab8b6f07ee2d422d6c3f907f62fea2c0cd3d0b01162657391bd177916062c086f70b122ccc58e8af7158a0d3459a4589993631d46078b67193217ec9cf89b48b03151472e4565839253022abc2f9203d151659994ef163912ee77193348877199cbc043d98c96196439442a5893e1ce428982a4869b4f349cf89b28367153c23881b30b9d07860aa854f038617fc9e689b31376) (ReplayFast.packedGroup 6 0xdcc10f87b71c525b34360870f28a116f646d88950ef911162338e0b1baa09dc01684451a4e1de472384831cae19b421087e711b6227445b44459c16375413b802d020e34bc93c889111ae111424c8e56888b382c6ea8277080e0d861128e468593345c1648e5106c2349c7058dd504ee01742228b0f1186147c2b4c8fb0631111602e851b16410d861648e511a2e017431b8b0f0a3e427458a91eb0592394468b863700ba2c3c28f8b151c1637541b6877f1cc20db43a18e4704ee2b74112874b26dd0b2668b8e0b1baa00b41b6805d0c3a111469382c91cae16f421042c980ba18741b684451a4e345c7058dd504ee00b466e8ce10cf61e542de930d044a088433b8e471cc6109ca7391b921d615a400983612d420b2453e8ec28593316433d94770da652641d082c8888b345c3a181071a5e111449e8e56888b014c3a18e471c16375413b87951242153416d84eb044a37d446a80a326d10db672e836d1a4e111472884c3164113160878d96888b1fa42224451898a391c2418ee0888b0db46938e5d00ba382c2288e5109861fb43d487ad088a4b5c72386710fd614543a98b18888b0db46938e5d1c16114472884c315be0bbc3f687ad0d021ea468b812b00520c0c0658de9113a09ac4978ad1088a08b4364844d1c8d114622884971a2d11863c4846088a314341b68d271cba382c46f845108ce1f0472384830e53395c14284a1117e34ba228c36d1a4e3974228872891bf349c0148e5d1c16375413b97070b7b236c44f8f211a5e12860888d9686db39741b6811d020a04547288d2f1a2e128496982dd239a37d472b86670ee211bc98e8de905123b4c7238495097e2c3a1b6c81d1c16397468b88df25a637d44078e510eea242472b828506da16f2484ce5d1c16345c46f92d31bea011c40786811212097c13582812d1237a47148365071a0dfca478e631c3a354c09a89571a5e4d0c99d49578606255a484ce5d1c16345c46f92d31bea203c728877506da34bc4ab83031bd20154484831908ce23e447a88931dbe01dc0018cb692af39747058e510eea01743d48b1f0a2203f459248df9a2e382c72e8dd5005a09dc6d688db112a203c46f84670ef925561818d2e92a34cd40018e72929b48c446a8edf1daa252e0808d2e9293345c723969f120d250e3c19176920f00bc335872ba4f249ac5c146e78cf63944487872b22ee1b9c7308fc50ede241a49fc27726de014c2de493d9baa345c0298e0b04ee391cb4f936e92433754705867b0f2a101c39591771c8e1ba473086791bea4d7c9e5490f88ce09dc01687630efe1b247308b7505b637d49848319000e4c8a3a5c8d5000e0b6c76f874a92133b8431b8e47005e4bf42224907978214445e249058d2e1ad44b596b489ef55fcad084f692070bf46f448df9ca218dc3bed2790b7919fe13282f11bd112866ea8d1719c2143446f8e470092128488f826504f65e24243847b1bd238a49f083a5074e3c7a250c6731a2e00b46d688db11ba22544b5877d0cfe395c237877109421ad46f48691119d1df668b916f08ce01dc02980550ef9237e6ea86731a2e11ac25f84451ace24cc13289951bd25b04467c2f91cc1233618c88f911ea262476f82bb0c7a190435a48c38052227c45b48bf80523c84a6692789173345c34284671a4e020c6ea80290182227444c88d911263b7c24c8e57117234bc17b8b111bd122e63cb938d1bea375469396831daa099445c48bb813e1b746a9870300623b6a45cc6b71cc122de44a80c1000e01da453cd271ca2229626080350fd6032c31e866b1132395c76f8e1b111b4bec6fa487f88ce1f0243bc68705be341a426ce610e7637d2423c421107f236c44f8f21107b043469747eb806a13048e080ca8fcf0a144c48893170601dc93c8e610f9f01543e5d4451a5d1f2623387c11cba1a1c10c8035085a394424a84c10196227444c892f1dbe10c431e86751cc64bec6fa86e925aa0b6439786bd0d9227fca7192d08f8300d426284811dae032a3bccd271c1600d46ea8277044a4dbc46d800726991d561808e608e974cd46fa46c39e7237a2317c4c12629151617b8d2e895700d422584ab113a22644978edf0a8a395c3358469086115163bf8e1b1cc214966fa809f2669137e6ea82250842097c1308e571bd219ecaa4408d813e00d4255808d1132395c76f8461266a3982255c44b0195125e0908d9688c31a6c1508f6888bb349c0148e0b1baa09dc33c92af01951146728802900ba187433884c50196227444c88a1125e228c4448de12732395c73087890a9a13ac27e8d2f00a6027407243619aa60d846ea43f1850a4c3c6fa802908da19ac5c18d0d131637a444a968305fa34ba1b0d3192d760d9451196a0811b11a404642d385f634ba15bc0cb1db25b02046c4c1011719ac98a4083813e02743e0405d81160adc4ef8b1d13ba0b4c2558e0b0a8a01741b08097010602340808ad31e320fc43798dd504f2395c361877f22a50fc62a48e511cba53fc25f92d71c8d0d862a2805d0a9212ac70582d3056e27744ef808b1a2e118424b86c924821eac2288685009233dc371845b08ba198c4088f190ab21cbc16d93f306c20fc224bcad30de609dc6ea44619a2e151402e85491ca212ac70582d3056e2c740458e5d09be53fc25f8ad31c8e09dc1408049090e11ec6ea8e29092e)))) (q (q (ReplayFast.packedGroup 6 0x22fc3e7436d80ba02340048e0b1a2e01e41188d27005212c4065889d11c6226476f833706da37d497d8641074637a402a826b04990e8e3bf869b0dc61a1c10c8303051e3c6c1d0ce9909150db6004805d011a382c68b80790462349c01484b10196227447188991dbe0cdc180812a866f349c68b8e0b1cc255fc6f48525048f0bf409542319a2e01e4728805d0962137417186f31c8e11ac118849515b908c6017825f051e37a402a8077111e224477f892d086218ec126407980ba12c426a84d91c8e349c01780cb113a2264471892f1dbe378472b80791bd20154135957f1cc2091c6fa92fb0c82093203cc7950d420a3c78e4009811a345c705805d096239741188d270052032c44e8899114223fc47188931dbe2224be08df5066e138c346804f0012349c014805d0962032c4508889113222744718edf2f8237d419b8e510eea4bfc17f8de904d64ccc39d40099ca239747058e610f525b04abf84c90c7e19bc6f48e571cc61a841478db3291a511c71986cf1c52354c1b28e1d08ce0a040048078866f12c41648e61048f0c04697805305fe37a4135824685935b0cabf84c90ce237a472b8e470d420a3c24196ae8463397470582c91ca21dd40578ae70f5a08c404642c99cba023468b8e0b00ba12c426b8e470ce202bc1188e570ee60a14b4f93931bc108c640180c19c1608c420c8bba815f035c02e408d9a2e382c02e84b11baa00b413b808d015e349c22e8e470196135444e8899113e394446c88e31dbe23ec989863b0c7a4b04730888d06020bfc69793331bd102be7058dd504ee12c426c84dd1ca2391c2358d66811b01742588e0b1cba37543398d17005a09dc5df88dd11125b0c73088d51dbe3bfc0578d2f00a64cec0468df4815f37547058d1704ee00b45df88d51dfe0c0c95b8de8811b0bfc1238de880bb0db4057808d10ee030419b8e510592119c6ea808d06da02bc08a8d27010601741d18adf09ee11643f0851f1c8e10f4573810b2f222632060c3371ca20b242338dd506da02bc04681151a4e00cc04182d5018237d444e889911b225a427b8e4725ae395c336930d04ce37a417c8e6109461512164c36d015e023408a8d2700ba5dfc2258e47161e14842348449163d0236057836d05921a1c02083f1011a025c11f408d85920e8419b80af06da0fc423388a71c8e45f42ae8d271c16023472b8e510eee010434382d91bea027c466825f050651b47148365291e0dfc6a98e1d006204d422288fd02c10fc61d08d27066e39440468e57059202bc770844b1c8e11a458743a1866e023416480af06da1bcc04b83f0866f125c057408d859202bc1b68e1b26e64b5c6fa82e31c8e349c19b8e51114e119c255808c866f0db416480af26e60b8c69392d71c8e00d424683a08593382c057836d1baa0b2472883371a4e00cc2138e4725ae5dfc72b84670eee108413c927d11b62374730889f12d63c8497087ca884f3754019836d0cf213043f580cb08ce227446c84de87e3382c7288e570eee02bc1b6805d2efe391c2348b0f162a47ac84e4337903a02ba164cdd51c1602bc08b8d2700660b2424688471cad0b266ea80af06da045c69380331c165dfc723883f09bd02be05782c906da0b7c57441b98d0e0b7cbc88e6125a61bcc8e6811d1bea041412f82891cae394436f8d2f1bd21dac0dc42c9815e345c1b68dd507e239442138d2701060b2472b833708ce22e472384f78cf218ba164cd17084e349c05780830592375219bc7970cf6405c9c68de91bea26dc7308fd9066e3c6a213c3f11ca2345c6ea802d015e0db417081051a5e014c213846709ee395c88f849500ee0124342888f01b65e444b480ad1cc2128c6fa44f79a5e39441b6805d0f2e3f647308eb109de2c6428f8b24884f0db405783f11ca2345c02e8637161e147c58a8797068a447c56743f18fd202ba164c02d26a21262057cd171c160b240578d2707e239442138e57050a1ddc27b8467118615a2213c3f11ca2382c1b684271fb239843b78d17059202bc69384f70f922b9caee8e46884f345c16480af1a4e0fc472884f700520db4343821905b211143e48df51132391c04f8edf084e45f499a8e610efe1a6c97685590e1d13de7708e47098211ac58743f19a2e382c0578d2700520b241f8846709ee1ca227ec6ed1aa513de693836d0d0e08643ca92d51bea027c06088991dbe4bec99a86d71cc21a6c298848a87e3345c70580af1a4e00a41b682c90d0e3b8472383a11cae5a7c33587e7113a11144a18e610eda0fc2222c2d90182027c6fa43a19a4e0db402e861d0f2a4b542a68df5013e030444c8edf266a398478d84fd04be0a3c38640af8592382c68b836d25a60b8c023922d0de637d4962913d1a5e02bc4078e510742125467b917d08b6111437186e50f5640aca3044458d0e0864389872e87472b7c2888ae087433f641478e611bd21dbc36f84ef09ed02be164836d05c6011c06d80af1a2e01744078e510c6e2c3c28f909d28722c52164ce0b1a2e33746708dd504ee0b2423384451a4e1de44618e4711b6108498693191cae19dc243847b1cc61bb46a996a106e638a41d083a2888b345c16484671baa382c2228e5704ee00b42de8498888b1114705836d00ba119c6ea8277005a3374670890f0dce24fc72384270b7a4c4c110867706ca398c3768d532d42) (q (ReplayFast.packedGroup 6 0x3874057cf0b0f6247da046ce5d1cc2000402e84b11baa023468b80c11a4e00cc05781abae4237d2073d7e1019102be02e80011cc2397404680af1a2d03061538dd50ce61b6425880af1bea04046978ed511e62224b6087031ca21d8ca4540af9baa19cc36c84b105e60bc46978de90d3202bc72887672d8213bcbc2898e815f0a9c3cf948a811b37543398e61000200b40578d27011a37a417b80091a5e37d49b08f20815f19cc730800100ba03046fa80af005a19cc25882f7052234bc76a88ef11e62364497888904525b0438283651ca2205426b8e47086a10c43e384672c96398a060c673001202be6f4808d84ca36a2004c2f10003382c0578e510356395c3bb80c101ce0234004805d0962000469382491bea027c0638899113e3b7c47d8977063209b41418de91c520e7c60442498d0e010416c8301047e34bc14686e08003382c3bb84b109ba1bcc723825f051a19ac2348de90d2e1ad44c289871dfe24b41268001086106ae06080e7015e3944046800926e60a841718f1b1a4e119c24488a51c8d03066ea8e0b0182395c13c80af1ca2023402e84b1035503066ea8e0b00ba002404680e7049237a413084b1018237d414a8d270066032c44e889911b23b7c739863d25f50a5670582491bd209843bf869b096213747238d6708ce52da124c77f0d3619ec371821b052a3c6c18183a08183039c04680091c16017425880c11a4e00cc065889d11b2238c1808d2f05fe37a41308dae818308743bf869b0cf61b8c16d83010916030474c82a91e35039e0578e511c1639843b7808d0012017425880e7056e395c19b8df50dbe092426e86f31c8e097c14684690cd624146f44337815e398407382b70f5602347288e0b0ede0b6457342b7811a002402e84b11c364dcc6fa82e304931b7c69392fb013e08c61b688f081cf02bc728808d1c1601742588dd501ce395c13c81ab87e2349c26e917f1c8d039e6ea80af1ca2382c730876f035634bc07396c51bd1039e6ea81ab011a19ec185800900b6086c7308e0b1a5e02bc72884ef0ede140c046805d096238f41188d27013a031c44c889f114625a447d80e70e820fe418d4231807a3cfc78c9152835702bc7288e0b1cc21dbc046800900ba12c40d58de904c2092469384dd0462391c4a68df4849300cc78080ca84630b6c5ba82a9018106ae730800900ba12c417e8df50202349c01981aa815f023405786870012017426c8d2709aa391c01a8e0b096208c473087830dc6109c72b82b71bea027c064889d1132238c76f82bb0c820cdc6f4826d04910cde10c86a50a56122a15bc009015e08c473084271cae0234343804100ba136469384d51c8e00d470582d9060208fc697828d1e4224346f44231811a02bc34380090082017426c8d2709aa391c01a84b1035637d416c823f053a03020d5c09f09760322057c08d00ba136469384d51c8e00d470584b11baa19e4057889d11b224bc96684de815f02bc730808d00ba136469384d51c8e00d42588f21019234bc04f844a815f023402e84d91baa349c26a8e47006a382c25880af1cae09e4210869111aa236c77f889f1e4203246978007013e37d41268902815f023402e84d91baa349c26a8e47006a002470584b1091a137c46a88db1dfe227c79080c91a5e001c04f8df505fa37a4130932e811b382c02e84b11cba02bc72b87730cce023472881ab1a4e0adc7308337046111760848d96856f199c26482b7132a000c1b6c89f018d06ae0468e511cba02bc72b86671c161dcc02e84b103560cdc6f4826d0d2e0e8c1b6444b860237d219bc3371cb906ae72e808d015e1eb47058e570ee6002408081aa811b39740578e570cce382c3b9808d0012017425881171a4e112c22e8e6108c208c66f4826d0d2e08c46fa8301260634ba230c28d0a863afc17f82ea88bb397402e8009015e045c6938e57096213244ca889f00ba12c40868d2f013a031a225c00910fe1212222c2d7018102be046800900ba0a8405784450d36109cb6384e2888b02bc04680090542017473084450f52138c224c4890da5111672e8e0b0ed202bc6938009011a0a84340805d096211146f48699021a34bc04e937f018e09a44508e291112473cb61866f1cc5111624686a10a861b3a057c009011a02bc9b94427891a11821f8c0331fea10821b6cd2f060237d4118c6dd24365ad2046ce5d1c160234728877500ba375433984b1046237a4130836d1cc20e8c69783011bea1b74381898f13263b7c46c8cb700062efa1d1c77526fe0c6478192fe86db098433996c1131e264c77f88d9265e00045df42319cba382c0468e510eea3754339805d096208c419bc30305fe34bc6fa86dd1d924cea118ce5d1c16023472887750f5206ac17e82e715cd06ae7308e5100ba34bcaf984ef1649023672e8e0b1baa0174258808d1a4e0bbc1188de90356395c3b9827926221b6436e8e6105fe37d2118c0331c1619cc02e84b104c22efc46a88db11ba3b7c44f88892f8208c20d5c009091a37540198e0b0ce60174258805b052a2dd413a8e29073e38f470e81ab2d4208a446a88db11ba3b7c44f88891dee08c679096c3109906ae0d592c8811b045c004407980520274b4194cd01850026004808d1a2e382c02e84b100f239441188d270052032c44e889911c6224c76f833706da395c142846f2d02) (ReplayFast.packedGroup 6 0x395c0d58e611b2e04940878e51115634ba169cd8b001d0b462ea8f08856f175c8c642a780020144aaf429b9712014456a4299864e0a56000805117750a463408f0480f319742158ded00f109c61388dc706d234fa138c36706e6351a133c21f1cfd092626d83bf153108c6145841884531c9c59342118c0e19f20d5c6811df5053e34d80e78d021b42065ceeb0765031e06380030195030e96797f107b5030677a957e811b023468982811c45023614282831a15022e35083a5074e11fa03cc4291695017623689068067119c23597891c85002608d8d9080030004004808b0f0a00cc43b8d17011a395c02e82730d6d0176000800901161e14019808d1cae21dc68b805d096201e4693808300520be46f4805501821354728846f0186533403b40c180ba12c40008009011600cc43b8d170f0a023472b82f9042237a2046c69b0de101e643b8d17096213748e686f31c8e395c1448de11bd224ac34b933880670024000808b1baa00cc12f82f91bd2099c9638e568067375404580090002017425880791a2e06ac6fa81151a4e00cc118889d11b239cc112866d1c8e395c15384891e3501e66ea808b00ba12c403c8de9011a39440d58df50182349c118889d11c64ada060c055005a12c426e8e470cf211ac97e8430811b3754045805d0962135426c8e471a4e19e40d58df50462490c989408b8012000402e84b11cba022c72b86670182349c04680e704be053c68b82f91bd209c471482291ca2138c3b8868d2f8a523c45d8df4845300040a781231a2d039e00080091cba022c0738e56829f022c72b80791bd2017400080091cba030469380290962053c697809d01862274471849a829f000417d8008811b022c72b80090002375404682670d6d023602e8001001239740458e570182023469340c18cce12c417a8df5042a1b740a78dd5008e0b74114825f268a08ec7698e631c8e108c17c8de90d2e0302114c229022a345a114c2f91bd208a4bbd8e50845312c426b8211a49a391a0a7c2f91bd2099c073c2f91bd21a5c17a8df50dba3c54169408b9cba0024000805d0f161a6c03c8de90116349c10887b9029e000400482f51bea027c02e84b10052039a108c05d0002002403c8de90116349c72e84b11baa06acb918df48357000417a8008829f345c213848909c5032623388932d010236258970711b6227c1188ac281171a6c3c58e5d096247346ea82f51bea1b74046825f0aae099468b82fb1a5e015c051898111de03240458e46819300ec0a7408da39a375417a8df50d361e2c17d8d2f2e5223546d682251a2e391c153808b891225ca03cc00905f20002004c00100ba12c4730808d001221dc68b80791cae022c6f48273015e349c0418029267e238444d80c2815f1a4468b84b109b213747288e472d3e1dac33593551bc1022e03c8e5700020234004887705be017425882890de63b4c6938e472d3e020c04540798002023400488771a2e1a1c16f8e6100ba12c48e6829b0f66349c11f8ed3010600a40258e471aa6108c03c8df5042a1b7c0648de90d3201540bb88e1267e09bc714829706fe398c70e8675015d05de10a842311da24b443d82bf1e1604d41ee8e63132e3872064c08d1e72000203cc009011a000416f8687053608fc00891cd1a4e1e5c43b8d1700ba12c417982f11e1a51e46978de90c16201c41896a3052e119c714826f00f100266ea80c91cae00246fa808d02ee345c73086df0002017425881aa82ef0174258849911b6227c49982311bc205da004cdd50192395c336808d1cc2000402e82f31a5e00246f4826716f6238446b8225261a05de72384dd1a4d03266ea8249011a3984000805d096203246fa86df02ee08446f482651a2e06ae08a8d27010606aa108c08d0cf600043cb8e6100ba12c417b90171a5e119c76a88ef11e224bc44f82311a4e1374723803b0cf210c20bbcdf51cc22dd415382911a2e37a44db933f1a4e238426e88d706c10326000808d1baa0924730805d09620bcc697829505e20a9c6f48b7500ae407c08a8d27010600cc064889d1132228c0a78e4709aa394427780e4829f24bc46c8211084619e421a887d04521574099814f06ca05dc6a942959baa092400082f31a5e398468b802d052a349c790889d11c619fc5ba8b7b0b690a56000808d05e634bc029805d09b213740048e511c8e37a423584e684930234730800100ba12c417082d51a4e37d404186df03575c7c11840c184e238a46ac837f0182354a046ce611cba000402e84b1011a395c264898f13263b7c49781ab0492345c14a8de9053237d476a93351a5e027c0808d2685330a64be282d10d161a345ba8e631c8e09c47858e291ab2354a14ac2f11bea3b542a242498356398402e84b10992265444f8993125e263c77f8de11c8e092424d8de88493000402e84b105120bc47698df505ba349c04f8029019106ae730805d096213244c78edf1dfe00046ea81ab1bea3b5469782f71bd2099c735423180663c8a0d5c05d096213244c988d91baa126468b898f1dfe00246f482672e0e2dec4a58d26811b3974730800100ba12c404691cd0d02349c0d58d172f8a37d404f8231266906ae00091cd1a4e398402e84b1005206ac14d86810db20bc41688de9047e1ecc5ba8ed304261a64025826f1c8e354c71484230ce20e341bf8e630183))) (q (ReplayFast.packedGroup 6 0xbbc72e8e0b0ce600040288e610ed200f45c4805b8f4a1ea420387c31c8d00f672e8e0b1cc21da400080511776086c13a82771c52345c02d83a705fa045c01e8e3d10aa50ec1d2878f0f5226942d6400580060bc405440038002014472e80a91bea1b740018763000a036c70587750ee61da47288e571cc2109c14782910606345c23384831a5e014c72380a326764c6c338802f11de23c4140892f112622a4240843300ea457c07140db800a000c6fa8e5d0152233c3b186dd0eca1d9c72b8e510d420bdc8e687b91a5e349c23384830146391c15d88eb0901001600187630002014472e80a91baa001470582e70eea1dcc5dd8e511cae041c5ba82772916345a002c32f000201445dd82ed0152233c72e80030ece047472840038152000c00280db051208c206dc00504be000c72e8df5000201440548dd50ce60d0470580e701b63982083c2930831039e18b88f911ea236476f895081b7097c1b38954811723e446c93ca800b37d400080511cba02a40738e0b01b6039c72e8df500060014705810705d6022c36e82150002014466d8e610532395c3338691053a2e7c4fa8701062e23e447a88f7131225fc4b482b912f61ad43fc8e7d03865b0c2d896d8853b382c142881d1a2d0a66054800501160a1a083ced316ea391c083814f808e4df411d8e5705061622045c0e71c1600140018df50002014472e80a901b6022c20c410790f2349a002c0031cba37d436e80010152375433980e71c160b9c5ba827504ee09e47148d171cae1a841e8839f2d8e387460483e91c8e001453d82bd24bd039e19780038152093c6fa800100a2397405480e71c16000c06dc3031a5e4d5c99d40a591ea0c6a001c0db01ce00040288bbb05d6011c7058df51cba336c66f80a91cc2053c7149663105e398c0458c3f188a17cc40b80d7063630a447c88f511263b7c99a933b0006001c05380a51a5e22b4083810112da394468b80f30a3601d2045cce119ba1e943d486810115053e00080511c1602a40a78b890506395c143c6a12551053e40787a881cf0a64259800081b700040288bbb054e0b9a046c08d1c0a37e41438d0481930a3c35080e68187083c6c8404facc6013c1c6948d018502a60a7825f000239746f4805101920ca470580a901b60aa472b8773066e34bc1a6829d07e10aa6705825f055234bc16a834d9cba382c693800100a23754b83830111ae398447b8769062d0aa6000805104be015c779831481b7382c00080511bd2397412f80db1cae1dcc1548d2f02020c041b48d1685530004028833681b7382c72e825f01b61dd472882a9053e1112154ce0b080e391c000805107b5036e705825f074234bc1d18d1705521062054c3291c1600040288e5d029e097c6fa86dd0152349c04f930681530ca4705800100a237a472e814f04be036c19480a905ce03240a782d5853e106206dce570ee60b5419b894b1a2d02a61948df51c1637a472e814f01521dd4728834d04be0d9a054c6dd0002014412f8317074223e447a88f71a5e23644718edf12f6040405482bb1a2e001c6d6824d1baa4bfc02384b101b50ca60648329029d03266f48e5d029e097c0648e570d2e0d847058773000201449a343f1a60634bc00080511a2e03043aa42d59cba382c3b9800100a20b521b6c00100a253221b3ce0b0002014472e8df50dba4c6a064c00100a2053c12f83611c16032447c83148193000402883611c1637a472e836d1a4e053c12f8bbb05de0a8468b83671cc21a6c02a829f05d6032475e878928150db61b08e0b0002014472e814f04be0db43b187690eea3984728869b080e391c1f882a1053e345c75e8467069a00bc87e927887e3101c7238e0b000201440a7825f07b7375479e822486db37a41ed82a11a2e0154705800100a2097c1b643db9cba37a470583a11a5e0004028825f17760b9c1d181011a2d0e8e000805106ce1d521d0c00100a2097c02b836d9de60c721b0c00100a253240a7429d853a1062170d7291e1d07162378d42821f043c6c8414f838a37a40a78e5705c2382c72e877326060d82170ce0b1a2e09b402a8e5d0ee610ea0a7c1c51bd2053c170434d820e34ba170ce5d1c1600041708b750da60d3468b948b091239447238775097e547c5c9434d8da6119c72e8e0b00020b845ba8051069a06ac1b4ce6106cf1da4060434d9c1639746ea82e7005a36b446a88db1dfe2254abf92790e7d0b86130826b04d2375468b8e290d02473ca478d531cc61b4c244848f1c8e15d42b9414f8ec6382c0a78e570f5a1e9434b826d05c2045c5ba82eb06024dfc69743379dea43a2170ce0b029e395c1368e5d0cce1eb43b18d17066e53fc2a18ee11c8e5a7c17043379a2e39743338e0b000201446ea802d1d95053e7058e5d0002014419b814f1a2e0d3434d87892d8e394472384bf07460d8622e8d2e869b382c3b1800100a21ea473096d71079053e5ba876300aa0304730831f11f223d446c88931dbe36b46ea814f08ce032403b8d2700060b5c65b8df4866f382c72e800104c209ac134834d1baa345c714836507160dfc34091cf1aa6387473181350cde125c2b58e512d8e1b44723848f097e157c2ba893103360ffa170c02f1a190b5677a849a847b044c6c841c5847a0cbc0e28000847b08f46938de91cba0ccc16a85811a2d0b5613282731baa) (q (ReplayFast.packedGroup 6 0x1440418d171c1609ac5c38b8901161284728851901fa2e12045c0831c1600f468b800100a2000c6978053014a030472b828517121db473086e305fe1a9404586870de607c4693876109d608fa060c0a5010602be7a28002814b345c69780531c1600040288de904d602940578e56814b345c7058de904d6020c00192c70149020e04180db1ca2382c72b8777007a06ba041c08304be030414782931c520bf46ea8e0b007a345c00080512dfe3cf40168003044a08848ec8e4706e6398c26e84fc8183036c728808304be382c01e8d17000201446f480c11cc22eec2258055000201440018315049a23e447a863b0c82236476f93cb25f637541718d2681b71284041ce0b007a345c00080510006020c72b80db1ca21ddc2378c3f184604ac24a84dd19ee30a422c942a81b7020c72b8e0b1a2e34bc029825f007a0004028800301b639843b689490d2230fc18e84d511f223d446c8edf114625a40828df50dbe028c15f873d219e038a06dc0db1a2e34bc17f86a500061b8c029825f01161a1c11884eb03e21d8206dc0831cae382c68b8d2f00a6097c00080511bd202be34b824c8107097c041824f014b382c6978e611a2e014c00080511bd21a6412640839a2e34bc12f80831bd20a3c17f808b9baa382c00080511bea4c6c18a863d0115020e34d80030dc619ec7058d171a5e014c12f80a500b602bc10e80830cc6475c7ec83630e3e3a640c88760815f0a2470540a59c161a6c001867b1a2e0a5436540838002014400182db05b2093418a8d271baa18ecb0188f8807b0cbc01e8d17000201440018e0b015e1d8c06d808304ee0a146ea8e570de61dfc3ca8d271cc239440528d2f05fa37d436f935725f502963b1805100a6027427780e511460292041c0af007a020c69787631c16000402882fd1bea106418e839f11ea302415c408381b602bc3b18e0b1a2e00040288003020e3984041831d11f223d446c88931146047472b894905760b64769411d80a6000c33d87951ca213bc14e80e508ce11ac04e8e471a4e13748b7410780a61d8c000805100061e0c3bf8e510552395a06dc03d1a2e041c08e40af9c1600f468b80db1cae0a1415380af060639843b68ba2819306042d99132815f382c68b80db1cae0a1401e800100a2000c69780c91cc21db44a4831d11f223640418105015e13540954105857a000a064ce0b00a60a1400080510d4a0bfc6fa80a3020a382c0008051000603242758176857b4b5415dc4991ba90a9e68b80db023a00f211fc09d02ed08c6705800100a237d4051817781ca228c787411d9c16395c142800100a208c4082cdd51e7a126206dc0030cf600f435086cd020e00f2041ce0b000201449968df4807b00f419880da807b37a468b91bf01b600f472b811d1cc205dc69782f31bea020c0828d26810709cc0418ee882ef09cc02a8b7b0fd2239c728889508de0a7208ec2fb1a2e09cc02a8d2f023a3944237977d0539047608e8d270106345c13980550006126c3ee88e708ce5a7c45484d501ca13ac2a6403d81b646fc68b8de900aa000c33d803d05e637d417d8e610dbe0a9c72881051a4e020c01489b71baa0b7c11f8ed30096391c6a984c102ee365c470840f267e09bc71442a780060bcc6fa867b0002014408e8d27136e375416f9709047e0d940258d531b2e103c714826f033a4cfc47283c2807b000c33d80db237e37a468b8d2f054e39843f48e51057609941378dd51c523c7416f91cd052e19447a08fe11da600f215dc4ef00aa000c99f88e7112a22a414e80e508d6028c0418e471bea5b2c69342a7800619ec06d91bf1e360a9c74c83232f210a9e34d86e30ec20c8c81691d681b737a468b80db1cc21a641538e0a81b737a468b8e0b01b6395c34b82a6855311bc18f932105390a9e135805500020144126cf110499036e06d8002853b000cb4080771a4e00b43798dd4852b09ac000805121fa0a5214cc4b108de0154001849b249a239c723889509ba5a0469340c18ede030214ac467090649e40178e468513000402882e11be908561d2978683e31a9410d875f091506be6218051166d06463af817b043a16420a7cc5118c631d42878c8281cf31040288b3081b710641e792c681931b8c10c8687091502a6626864880eb06440f8405b885210ac227403d8c162aac2ef40058cf657d4a55936c800702a412780a900060bfc72e80a9000600141788e0b1cc20004028803d00ea0b5c693805b1c8e4ab477e407585e2382c000805105fa3b4c6978e4700b6349c9be814f1cae2db44a4405b8ce21da49cc8f03063500f617f829505ae349c00080511cba0bc47058e610ed200f45c4831b11ee25ec1438e57050a132468b84b10f321f1201ece5d05e2382c7308769000201443d287a917760b5c693831b11f223dc471897b007a345c16484b108a100f624680c8800b001412780a8800b375472e80051c16000c05482ff1cc21da401e8b7505de02f402d8b9f000217cc7058b750ce60bfc73086d90ed2014466d8cdf062e1c0416088f911ee2df446c897b03861ff490f91a506f25b0c45e944b035d016e72e8e0b0ce60bfc73087690002014402d403d807a39746ea8e0b05fe398436c876904ea09dc13c8e291a2e395c350841d073e5b1c723803b024239443d484bf1e8648bc768403d9baa0bfc00080511776) (ReplayFast.packedGroup 6 0x5d44075415f82be168c0288aac80f3193403c415f82be0bc474282f102be0d1c798415f801e057c0b182f1086a06f4816839b22ce2f5a1cdc39b17b1058e2d1816302be06f40078f63151d058e21a815f85e240b400782f102c611140af8e7512de25b47c38f6112222fc41d7834919222fca222c163001e057c30d8a8682c7168c178902d001e186c0078e7512da24444b78f611f0e0f240b18ab284670e741cb823504660d4c1aa92831bda101a0b1c5ab02c62a0a178c00f05e2111422c91ef17ad116622282f1001e39d44b78f61079231bcae38a8e888b0bc421ac04316a50bc600782f116ca10d473a90cf12de283cab544358086057c5a642f18b460bc421a800e81b3035cbad87250e22036417782eb046a0b0c3318eeb034d10d6867861b15690bc60078e7512de3d8402182f114e9058e19d8162881b24447b08f8702c717cc22282fa81db014461a408f8a364a7a042c08f02c6062c20680ed2eee168404293e8843f087c85743ff8c42148435892b4808742e402143a1808254da1cdc15f18350d364288042820f1bbc083415f82ba47d2021d3972db606ec22c80f312de3d842f9900f00861b6a0a0c0f312de3d845c08999182d010e83b83a1272e01440218141142e28545b09397008605040288a8b02be18741d082b32db5057e02887bd0fae28dc5fc41418086065c1d081410fe2564cb6d82e90bae17220a0c1c300860e849cb861d00a2057c38d96db0bce0acc82a87bd02820ffc2a78a3715361ffc2f2847682bf010c9cb861d00a221ccb6d846108ba2a62021d39700a22ff422c83a1272e5b6c02183270346175c079896f1f0e3d844b689110b6617cc1a682fb220e10d41ff81470f7a0d241cd82b72b79010e9cb861d2db617942eb953f10e20e840d180f312de3e1c2d985f30c3a01443fe8c7f05f6441c05e815f103e0004abe81470f7a1bdc2bb8fe5064a048402185b909ca11a223bc2b728722a4cb6c8a9488d33b8429643178b620c5a230c5d71ffd11763de87d7146e1f6a22cc051272e2a62228c11f00010e860289397177507aebca81ea867f0d5444241eb83d60cf410083a1067d113e1e4844b8be61ff4079896f1f0e207c7b0896d122216cc17d814705ea1ef463f81c30c1a01441cb834907ca027cbf18cb7097a3b7c15f88f5063632f21d0d28901f2034c1198c8f074111162229106888f3d844898f870719111694084348747051c3de83a288770f241cb44358386487c3fe881f0b520f92215c5010c490cfe100973081d717cc07542bf8bfe0afa170c5132825092612f8248827f176c09f4169867e0b820a7c50f02d102a6054814e885300a4790405d850a0172213c32723010dce3e98372884313743a141eb8cc207aa0f4c1e917c9067eb968dba803f007c0cf440d879a2f22203c78f225d01f6289807c8037156c00d43f184e6343209fc55b027d0316aa280c486bf19741af43db84e611da1e1c26d0d650eae3008e20874f1ff4079896f1ec225b448885b3038631fc7df89cd017a051c25a40ed81fe05ec07643a3879250fa1d0c05b1e4e4a221c6c7f703865bcc7ac961f07c60d243de86f7056a2d0a1c2c86d1b2d0de6436841c811f17040474373888e4daa1b6cb59219e312a128c32b04a103de252852b2a6203dc31c436187f20d8215bc71d01ae150c15b436980a22be21b3c1970fca456a1b1c2f917a90d362d5834c86c324744d88ec71f3a171c2e2939c869b055417d433795f23e445644329840e102a18bc14705f75a44a8642f99692433c57442f7ac2211d217ac5f117a1057e2d980f312de3d84178815f129e30e20afc2f102bd0bce2c88e2702f50bc60e1906a85c3150cbd842df8bf6297a16cd4671fb90b56422875115390ae62dc8384836b231c85a4169885e17d415c408f879a063c0b4808f036906de0de81b6859306f41d542bf8ffa070c45642bd8a8e5e6a15dd00b29ce1eb2060c5fb01810ae622a8ece855b014459042a980a22c5a153c1c915e50a761ff8b2c8347068c59c429980a20c5213fc1bd030209fa14bc7ff07c50a56053930881831f1c0608f5885135de4564427f8b5e42d40aa8cfe825f0c94941812e84cb06f45a7424d96764b2c57c424b99d635ec13f8d5a847f2cec5908b17164e1a4cba74231830206f47e942218a825a120f8c2ad22e106e60288a6c83230144564417792823e1c876411d98063d34606410587f20412083c6fd0b9d041638485c715e103960288b38810703f429a808281b71fdcb2240c19f161c1a057c88b0395022e1ff840c8107142428385950ba618ca002cb1700e229b2001c05115ad000604184c5010600f468b800100a234bc06d8e510006395c23780051cc213bc3b580c0800b0be417a8de91bea09cc057400381b6394469780e51cc213bc001867b0106022c01e800100a20c940028c331862147c6108c270d860004028803d01162e140418d17000609941378dd51c523b4c14b948f1c8e398c7f18d530abe30ba072c0830116000c192869b1e361b8c8eb8fd90a4e3dac3b040db8fd2020a060cc231d6230ca057c46f0d2e014c001824b0fba0a644738d27037222546ea802d00ed02960f2820e8117020c01e836c8107020c705803d1a2e0004028808b014a37a41818e61015e395c142876d171102be04180a5015e37a2052c03d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x29542dc9577016232220a0c7f52112553c0a395250fb208ca058c49f21a225b4763913701ba17cc30688ad21e20d543999163061a1754405880904b65ce405840bf9836023e0a88141017e00c417b800b0b76010c5a68b5d0ffa070c8cb8b6b169258bc1a38b5b0b62023c28d82fb2c5a25b44b789cd028e1ef41b889111ec21bdc6e2857507ca487c77e882085ef05440a080bf02fd05460a080bf0062010c5ae919716d6010c05f8141068e002c7988b7306520e9a0a0c435017f05040a880bf00620f44866800b05ee3a14b17820718d60c5c82142f7801616ec866855505ee0aae01187f10556215a17bcca3232e31f20a0c151219a02fc0a08e85034105060a880bf037a00c40a041d9acbe4e541a741418282465c5f081d9154105460a882f7031e0f440058a1b143e0cc45dc8207083e3a7c17cc0ef019a0b0c9f142f782a200c417b42aba3e61fc430c818f2c5e0aaa17bc3d10016301460a851f2c66081c848896e82a302fc0de8bd703b22a3a05fc0bf026f0ca400540bf867e0f2409b8031067e02fc0a882f7232e2ac217bc031067e02fc550815187921ff40de800b0be616cc63f818101e60becb16913312da25bc0a381510f7a02744888f611f0e10ec887881f069217541f28f49196e23c444f965f1b4212f422591b1082a32ca05fc33f079202fc09bc347279102fe54782f9067e4c5c4b68ec7226e037485685b312e224ec1e4972d0fe220e41b2800b0aba014450e8a19143e30545dc851f07fa246462a8b7f017e301cabb875f1806215c35880710bc60bda05fc92f11fe1bf428f896d1d8e44dc0c08971127625bc4a081bd0be6127c919822301be038426380bf0cb621f421995bf026d0cfe1e4833f219a00c41cd919707122ad4198844a8737433463e4397882600f219fc2f9067e0e5a1aac0bd0236044c9938cc5033a32aa19fc3c9262e25b40de800b0be60144198833f262e25b47638355151e1f645fb972d226e0374185830d17720b0c12c823520ba0e721aad31712da3b1c5478bf72e5a44dc06e830b061a096c12c8bb9058a0b0c331835520bd0cfe3998753067e19941cd900310862a4219fc75302f61d1c3a683c9066210643c0972d24c61f4419f83550332064c1ca90df1a56417c9f996b705d50e6e60389470a2245e4878842508ae1fdc3fc87fb144257841fe439787920e2630e89c685f300c460241078a3e041a16ac5a110ad0aae3af965a83434fdc5fa417f80862d345c08a748293433c652411d8b723d3421b8fe30a7a051c0a440f1834e58d2035c5b9086e0aaa018c06b006218744308d97007a047c09082d4806301ac0058555006216ec08e8a1b01e1047600585bb0aaa047452980f1ad4a03c208ec00b0b7615541a580f18c32063c8f987f1190100c603580311836305454780f312e23fe4021890103b22f5c5a981810b66002c2ae83c901e2047460181470b7210dc7f1853d029306841c48067220103c60798971127616cc0218b53030244cc8568a19143a20e402883fd2c3a2464603890b01c2037c111865b078a506a018c06b01e205240a0803115662e045f940318086002c303861900464784005834b00621fc401186070be616c431082fb2c5a25b44b781470f7a24447b08f870aee3f9c64884410b320d24ac9817e8283010c4808ab102822fc20a4c06b00862404078800b0c0e0f24b9681491566295465085b3030203cc899896d12e20374488894712760cbcb0e8c8905e231a47a6843727da3e8429e81670c724512178c223174a437ca5684f906920ad42994149879203c4005834b0ffa00c41cd87fd096200c42d8963d05f625b44b7814712223d847c38c61072d00c62588a9f146228bcb0e85b3030231fc62d82fb226600c40a48d4e81e3010c0058b7116d629d43fe834b0b662e045ad82f516922d3429087bd06760be2035c00b075e16ec0358ca514b23074b528c6b0b6258b465782fa80d7002c17883af2fee03c450d8543068e081c1e8818f00d63a7c077812c81e3002c17883af2fee10243038043219e2dc44f796a50a860d1c1038b5b0b620f440c7904300d63a7c0b2812d059e03c437b8b5f0a2a27321d7c2f10ec60ebc6528c1d156a0d1c5c0844f17e90ebe1788043001615741d38a8f16a60d1c2d9818101e644cc4b780dd1ec20ebcab1811c875f594460385430be62ee406b8929025610b44ce43a780861d8c8678b7114ea2e041a3844f16990e6e3de85b105e90bc600585f305e232946518c1d069631ac2d886210a420becb16896d12de051c3de89111ec23e1c7f38c9117aa16ec1b8833b156a2fd417cc3c9074d0bc630e886d05e2081c1f642f18c3a21b4021890105e2433c60d8a8f1772076419d92ad17ad0bc60218b7116a629d42d980f3170225b44b782f9169a0cbc1e4840c83b3158c079419585de0bac11a8f4681d73e1c7b080ea82c74e8c30e886c82bf010c5b8415d8d0637ea075d61f1026077a005c00f001647bc5b2800f001639d44b7956b02be0654007400b82be003c021800b04825c6c7be81d880172d940218163205a2dcc007815f02ea07642d580430be6164c4b789711ec21aec7fc8a7516d611c402189ed02ba16ac2f9800b2112172c07592df01fa2d7a0ecc0431699058e0af8175001e010c3ef971b146e29c48d68a7681d7108c0ec8d29006a) (ReplayFast.packedGroup 6 0x2c844b689712c561ef406b86071d8e3fe437b8fe303ce407417782eb01ba001495382ff15ae4ffca90401180460044010972d1d2a49840e8835d14ae08dcacb825903a6009a19ac02102810ca68ac85b72f690c8e30494a8862f16ec77e92a5288e5e0a17bd2a525160bba16cd5bd06e90b4e7759520857300c459c425d8c2615949ba424b873a04f41ca423f80421062108c021274508060108200829300840a4420190d64e8a0ebc02116ed058e19e8f311d09052643193a2818b0084a2740b384224a1a025c80d1e320fba010c3cf029202ac007820d00420ee40258ad716fe02cc95d860510d209042398a791d7249645d18b95171e24e45cc40b38386153c10680ab067635d40598b95018a477c435854b2df629e415d8d8d171e05547788f74818b2e545d28ba30dfa3644b4c8d8f0eee0b7c6c68535173102ce06285411fae1b4c5d18d8d0eee363a025c3c90166052419d8163009616940558175001e08345368aef02b2075c120886b087e152cb7d87df16722c8415d8b170f8e355a0ebc0ab001e056410681d70c0a21a42398eb924b208fa0ebcb3b0ffe5f6c59c4163829202ac007861d067658bc8ef92bb0fbe058c5f4802482c71b4c5778b39166e2c5c3e386b11ca902ce1e481490166012e2d2804a8293075c0a48163079200920ebc16302920d3401083b907a20f240d2817f219e06820d2cbd716a649c4547416395ae2cc49cb814907a20f2459d83b900422be4536824b15de2b2412681c92392060445a90a707ae17bc0d28147001e2c847a68004829340b40b1802102920f24018802482c70f24010814900623274011814900420f4453987f11d0a104c42b939700620ee460881c30ebe2abc5f68b69192e32140a9816319665e6473382df03ad07ae100833b03d505261e48148807b382c01e8de904c209b46ea93f91cad05269cb83d101662ce45988ac90be205248e48b3a82930ee45368aef03023ddc00785b30be22b5c7428b372c5a05244a787bd04ba00120f5c1eb06f109767f18b20849716cc59840b380422be2025c61d00490086059833b079e0ee41e897530792092c0258020849721a4106841c80970f2402580b304820cec1e78e9726ca0b0493089bf0bc237eca1196cd073e20ac182841d0212044415c80fd1dfa12540548d111bd609cc73842398496097467482851ac5012e059880706760f3caba8e97058249842eb81d108c2104c1e4839f060a03f407a817b27e60f9c9118efd254e012c169422181a605c4b6a40eb809a11a2059c0eb2aea30f41608323252a0fa410690230a16474c059835706fe36ac11c82e505ce565c9f986e30d4a52fc3b040b381d60c8c10682c1252a408c8e983e92aea0f3ca11835b073e0c1405980f5046e4a0c9f9962324464bb41d0822085730c0ca134163801e05d48d740ebaea60ae4160832301d62cc41f483b905ee00940b1837f001e0b9405e82d885ef0ae40758b3107aa0092075c2b905ee002c1e8816305820fa419183b928460e7c399830501ba03ac5b880c9156503ae18b80eb169a29d490e80f30b1e2bd44b640eb8fee17cc0de80eb1196270c8d5431796e6032455a42f7879e0ee417b83c907a2008217bcb3907920f4416083e907720d7456485f105824a5453681492836051c00e8e0900090ae615c909e85b3002c5b4915f155d0ae6208880d2aea53a41608e950ebe0fa40e8817b073e0d74a9282370609057e01f81fc803b003c3ef8175003a002c59c8aef1cbe29b2010cba1167e2de456b927114f100765988c9d235a2fb2008c0210032004400e815e84bb092c13c827719dd08de07a928303a74fcc11b922282c70c8c15c415d84d635aa09bc5f30c4e04dc55841418062057419e841708320504160824f058e1e1c0df414180620574047814102c6527c8d3948d03a5058e54b800b02c630f41609439244657541f4817b01a61c2c38b825c82c73bf4025817103fa0d6c2ea82d8828300c40ae808f0016058c0a0949f234e074eaba82c12baa0fa41ae942c82830b0494a814082c70574018808f02c60b0477641639756002ca7695bc82bb00c4047800b02c6057419a9575101a0b0474a807907d2074c0e887f101023fa43ab82f7070e1edc202415d8062058c047815d001505062bb8efd0281057616083e92aea01e494d833b06ba58d40ae82f7901a3a540e882c107d24a54aba807925321664a9082591e324fcc178d2a724450b1ea5681091e25054636992870c8e054215cc2c124c253b41c1838106fe3f942bb82e705ca16e4210415faaea0b1a0a8d2871e860ae20a4c5b30302437493f41418aee3f9491195d50d0a16e4ad941378a3e2a8205fc5b303023fec93f407982f603f403c408f8062023c00583c901630d441d68fb52aea0d44afb82cb059a096c38c905e811f00c41e48351075a3ed430e8fbb10da4712018c08f02be02c40188e85017e023c0a440b1826e00c405f808f01623a14867895a8163023c01880bf068e3cc41d38ca48063023c0218b71017e023c0058555219e329401885bb06520aaa018c08f017e32848678ca5006231ec28f8a5314aa070c0058ab30b665f4c8688bf312da25bc4b883c91d8e24444a38f61127644dc06e8bd30646513c8b58ba5028202c463482f10d6201c464484750ebe114caef9162816331ec650851f14a6)) (q (ReplayFast.packedGroup 6 0x7f204dc6811d8901c687d935c807f2054002861d16ea00fc038840f08262ecc01e842b00020e7c978922f1baa469c7a1937b1cad01c600280710b721b4c75f8d8e80e32054018803f004200140388a732aea10445ba80d9018a026c5e180f71b21026e00281b100461fc430c85550c0e02cc11c815f1f6e3f047a6809a807f00140108b7501b200fc2dc86d31d7e388a01fc03f102a00c4b96800500422dd406c8a3b0362031406f802314e6105405f8bc31c4a03de37e8b47176249c454040bfa9d25cb42aa80050c0e02cc13182ff07d20fbc1ad83a9027603dc05f40df800a2dd406c88150c3a21b46e68e3508a237fc4fe826104f2044c0908de31c62348c71686a10da61b343ba84c308722f0201fc00500422dd406c803f0b721b4c75f8d8481b359745d9403f902a00c4010800500e22dd41978005036253a46ae815101660e640b88fef007e049c181827c818b1cb43038a3b07b2317494e956725324a5c331881103a21ba41f940bf8fe21864098408f80622ba203cca9702f901c640a861d070900862aa8815000a18742dd82072c5e58fc20586d31d7e0aac4368db0801b00c456d800d157500460b594ea801b47245754005802200141208071193a01e461b80bf002201c419d8021011e31bc0628aaf0bfe0032062c00500e200440b18c9e801b2da40068c10817f0314008c07900e200141208021002213340f5401180220014120808f057100460028241011e00c40b18567002101e606c80bf00f2009206cc0bf000a09040478030817f02fc062c071166102fe002824100f24e5c04780bf00222ce205fc08f00425cb49cb8005048201e419d82072c5e063c20f8b3915de093456489e715f212e458b85f103920be474f800f017e3e043e38916817f001412080210fbe003c3e38e2a811f0084b968005067608fc20b8c3d24c250e41ad835d02f6023c9318781046e588c6df9596811f49841ae81bf156e0faa03cc163000901c61008004802329b41268ac92a3a2be2002c08f000a01e4038833b004202fc81695c90ace325c5258a47155e304464f8b6922e21ffc9cf83fb2822234c49b857d0b16272ca0c8841190a1ccc06c80fd295631dc62a8c6500222e8205fd585011f0014816808f00e20092047c00500f201c4598407980422a92038c08f000a0cec01095c900f25d6c038800b0be641ec3eb8901043e031405f8b6b14ea27cc5a980f30ffe25b44b78f6101b251d45ae814702de059c17081db25062d7c05e84070eba1c3c0ca40bf800a023c03c8071018a002c83d90cf151e287c05f9316818b002c83d833b004257248168b73156a297407980bf819225bc06e8f61017d01c619d80212b922b240388079011e001419d802115f2278c4f391c90bde03645904079800a01e404780c500f22bba062c043042203149d88bd6818b21745fa40bf8042002c3eb821f2eb60cec06c80bf28ea16640cc819302de5f3482e93f308d210f416184fb04b60c1205fc02100161f5c10f975b067603640cf81a728ea55bc0ca408f80f200142b3808f017e55d4ac28b4d14262a1c06480dd041502fe03c958515dd023e010974880f30d9403c80430ace023c05f817f16a502fe03c808f0ace0314002800b0c1217cc02183650042433c0d28a8f077e054c05f80c916fe019c06e824f21be3c4ca5684e90cfa0b141339298818b0d9403c8567000a023c81681a11839023e010897d018a001403c800b0ace0d9419d8021137e3a5c16081d1011e20acb118dfb020652b2047c8070c120d9474582d904420bc40fe40798ace0d94002833b004201c441c95c914da2cdc564807915f209348e496170bde272459094192b362c9a03cc33b00425724564818113c6279c4df8e9704162c840dd80dd22625072038d2eb0009007694b929903260ec2002c0212e920012008c51d0d6201c423a400d87f645c422388ca800b0cec010807903ae004419d8021029200149c3800d1f765cb41038a4b16d22404047916b192e0cec01084191742047400780df0da6319404686b10039037e5d08c9d1822325c1a5957718ee321437e82df197a3344661828301be333a08ec23104fe019c137828104f602346ed82871b81023e0478aae81c32024aa740df8da64d8cb4c95e9075900767118e0504d209d46f28dcb1b9d00367dd8030800b004419d80210ace00745988b39166e2b244f18a6d0be216cca86897112764e1c3f88fbb15f21ff40e4916b15ae00343698005162e02fc29086b10446051c23a8b270466114cb0e875f27a249140908d18801b06042d9950d12da3b1c0f380dd12e23fe44b78f870d7625042f889e313ca278419d802108ce55dc59380df01c2050459080d70a7a0474095800f00ce1bec05f814702ae052c119800d0f7a24d42188560828314642f886fd093e48cc263965321e2206401a85510aa61cd2008c02127460cec010801100f3083420b4011804221b4b968079002100760108a4b0282279a008c33b0042105c103801115de0cd45f6401190da004419d8021082e081c01191632e5a00740e980311822240464e8aaf192e17fc3fe81531332399c46387bd137a4f3440f8c770dee035c30382ef05d64a9c16182ff05a5074e19d8021082e081c00e80110046458cb968b3115f22b2459c8a6d166e07242f887fd0b6606044a7927f05ea) (q (ReplayFast.packedGroup 6 0x63cb2d801b00425fd43048801151a170c8b19783076a06a401881d517521bac26984cf025100f61548c24806320043048ead2c12559c41a4021900216ec41682f2803f0da45fe40178cbe193cb04401580062e2a009c01f002e008400a845b0ca6195432886572b32004c3f98647007a00c43c890d8807b1fcc3c290d88063498c3d140218aaa16ec0c7801521ca4cdc2aa85bb031e3384872401f87a200c200ac0130656004c19786090cae195400985bb0022007c88d92f7002a0ccc5468872802b16ec009801f00420044304911b0ae21fcc0c78555002a467cb518725007a169c75f8ce4807b004430485bb003e15c40c787f30026446c0108015233e1c9412d855525ee40dc41486570caa167c351846309a23c64766800102160c3a00ac8332fae005416840218232045484a401fa0f618240c780130fe6194c2dd8555002e5aac00f80211066176440386a70079008600f8609002e5aac0b2907b031e195c32a80130fe6194c008802104b64a0c01e88070e2a0f9c04495b0807b063ca4283b305460002010c01f00260c9453e401f8666004a00bc0130666004c19286550ca6191c0c78017104e29f4b0492f710e5005e40a8bbd0caa194c323818f0c12005c412960910e5005e8a38834802b048c092908e802700c401087f30cae19543298647031e16ec83d86090aaa004c00a8e8b206e5e0c41a8165290a1764beb90e50d4e118c87583b301a20f4ca4782ee802b004c00287f30cae194c3238609002a167c2ec8833266e00c41e9804f05de00f41cf801f000a4cdc2dd86570caa194c328801120f61824acc856d1e66005a01ec18f1bb900c612d87f32921007e93186aa802b00442aa85bb031e43943f985a708c6004c32b86550c12005417782e7015a009c0b2801781ae446a00ac18f20f6182418b83d30bb9004e2dd8555031e1fcc347907b0c121c6c3928013062e4b5417183d304ae005c1d9882b002a1a7c04982b0802b097c6568cbb1972027c65f83dd1e6615fa009c7250e360014008818f0b7618242aa801305b6007cbc1801529ad007e00987250fe6195c32a8011031e16ec30485551056338487285a72236118c0b293f280271c941728013002f1c9438d8005031e16ec3048555206e5e0c0758015a1ca176499b883080270044304882b105233842dd8555031e061c05c87f30cae195487285a70bd2446c23180b7209d00462dd860902d63f0494592a5206e00440098015247e0bdc41597c9000100561928010802700440b590370f9a18240c79415002e00542dd80130e1e049417b40138aaa41ec2dd818f002a005c304928b254a05ac1b990370f9a007c0088031282a54a42048013030e00fc38d923f0f4200f201fc2090a9900f684c8b4080631a9c331870f03050046304818f002200861e983d126cd007e304818f00220f4c1e8816b206e18242dd952908124d9c30b861500421c6c415801e8043176430c86150c1220cc9a782f6803f15340548ce2801b0eec56b400b817e00f4005902d000a0d8c5dc400b801a0014005902d17a5002e00f94d3003e0f3c01e8005004200c4007800b0042007c1e7803d0682105caba8241000a437c1ad835d1d822cdc59d803f0596016c78986810486005c043809b2206037407e9151164d016e090810900b6020201fc24f079e0d0420b880704824a5416394ad060e20d407e86e31f5d00c6a0b923a8043007c1e7803d0682105c1039575000a100490195bb00420424a564021a1be505cadd82cb06b61be4040401f807a55d40028021003e0f242d191cb1f6a43bc90b975b00620bfc17e909b0f1e3e52010c03d003e0f241a88393072a051c3de87d71336003a00fc0051766001401083d115d2007c5ba4021800a2ba46378020807b00340028bd2804300145ba8bb3003f010c54192f9169100462dd8010801b0034005803e803b1f1c577400d803a007c1e483471e62572401080050be220540064021803e0f24058801c803f2054002808f102a001400f83cf00421d140384021803e0f3c00e8e85102a1874679874506860f3ca0b90df1f4a4d4c51d835d0d8a1afc08481e8803f007405f80050c3a2dd400f92f10f660d1c0468397000a08ec02381b10b761ecc97890fb102a049c0108ced05fa3594142815c803f0074198800516ea007474280b315d20314209800507a2007c4b78f610c3a01e401e8147073e5a845d940c5800a0f4400f896f1ec2374c03c839f028e49ec5d940b3902a18746798419000a081c5ba80d91b9237e413c827704c2388c6858ddf0f261a84b6381132a7234845e14071a82e43ec03885d5016500861f4929506b6008200ec01d017f0d3401fc00515d10076002861d003a205404783c91f76271a018ced307210076002801d15d100861c380be803b00fc1e79417000a008400f896f1ec200fc1a083cf102a00c40628bc3003e25bc7b0801d00f2037c5d88107176d031600288150c0e01c403c81471e9a3f9c8d48fa480f33dc45a4401f81e62a0a00ec815003a2f0c00f896f1ec23e1c03c8147018a1ef42ba842d01be2ec45da851f02ed037e0a98a82818b0f7c40d40798be23dc48448b47103d007e0798136803b28ec3f886192e5a181c00e91a728ca01e479b84430c964fbc00f8eea80f3181c51d87f100f102fe9538a50816741041c38575078e) (ReplayFast.packedGroup 6 0x1444f181250181032e028840107f20fdc5648f51003d030603680cb0bf6000c0288aef00ca082459680c1162e425c0a3815d01b60fdc19b400390ca10040d187f70372000c02889e113ca2bbcbed8105165a5fac0c8400380a229b400197eb00a210040c8815f003e3d7480883b907820d2486f8ad681972194072400390ca10040d1806d019608ec0678003079617d420094d3003e03bc7d8961f032a067c3de86f704960e74ab0818281df014453689b31d8e3e747e6912506ce2b22067c05114da0f0402884012ef22b247ae808a81970fdc200808b82be007a036c051164201a6301902301961abc065860320462c2419481a3019e289c131819b29be14fc30e80ef011616dc01286c700da01a400f8351042e1c5412c813681df2c240de85ff0fee184485a88c1118e25640c381b2819f032ca6f86032046312a065d4df00a22cec028826313c609741a280cb0406033a065c263065210040d1825d0ec6064402889e113ca041457787f707960fe44f194d3049e2be40e4800f28224a441909673165a1f941a489130e6616dc03683e301960ad40778238819f03e40674263a5ee10fc0dc92f71531094e3298647065a094a076c0ed164d097612e97f910be059212ec003032201441e08f5d040e2be20b2c16503ad09660628ddc84af0f345ee4237878229b20bcc7f702f208dcb2042558352060a047c08f10cd08ce3438232849b0154354957e84932c240218c408487143c736424180a20ef4536412d860204b2047c3650492023a11fd16310e107063f883b682ef0d740bb81c10229004e3b1851f0a32004cae78519184d0036028800c847701445964239849e0cac1844237923a247c7638f9d1f0e3e349cd41858b6643da053c7fd03920fd42f885ab1cea57bcb16896d1d8e24449e08f8507c20f8c05381852d7a20dc65b423586260ffa0b2d397046221bc30581651eca21ca0b2c231046a21cc0b2822e846b08c445997ed10e508c611396da819f150c09680cf046108ce34087a6846301d470b40458cd611b41f8401b87560d6c94c8171253a0e1c945801a80170114005422f93f2002a116d261001508ae1c6800a844f0adc005416982d2002a0a5c14b0015088e159800a844315e4005421f8b9a002a108cda700150836709800a8417565c00541418282002a098c131001504a6094800a840f1ed400542018836002a02cc059001507f65d5800a83d7109c00541e9937e002a0f3d59b0015078625b800a822b045400541db9252002a0ebd0050015074eb11800a81d703ac00541d1abaa002a0e6d2230015071ea1d800a81bf037c00541bfa9da002a0d8d4d7001506b6203800a81a3034400541a9845a002a0d2c2d700150686162800a833f08ac00541958672002a0c9c3270015061e38e800a83070bbc005417f8e46002a0bec721001505ee117800a82ef1c5c0054173846a002a0b7c2e500150336066800a81a7034c0054167a46e002a0b2c7250015058e7ce81cc825f04bc005400f9eba0f0400740d781ae002a0a8c1510015057eac2800a82bb17dc3e383f90fee590a0add371044d055e46290b4808b01141914151808a0652078c04501e102160228084825f011409740cb808a032a0a5c04504150526022857a82830114491413b808a4f5209bc04504a904c602286948253011436a4125808a056a06ac04501a9048e02290a8823b01146294119808a1d2208ac04528590206022808082170114a714107808a161a07bc0452a4903ce02287d481d70114a5940df808a45aa06cc045204d034602293f2818b011477540bf808a2012044c045011102e6022905c8167011481c40b1808a3fc2055c045134902a60228662804f0114013404b808a012a04fc2c10015026e1b28024811f136c5c5408d90ea1eea043c2dd1da501e638d800a80bf017c51340718b660ef496c405f80a2278a02dc2e70015013e5ee804d80a22bba022c045000a28a2022c05113cd0016002800a807f0c94005403185d6002a00dc2ed001500661b090a0801f1fdc1fc85f70a9e07241908fc304ba59cc4898295052d002e574800f003200940078ae900a22eec01194630015006657480510031003e574805117760f2400d800b177a00c401f963b14162ee45a48bd50972071c93b8fab0ba259a42f2886b179e0114055800e808b2a0c3088bbd15d215740aa81e1178634c40b98045009a1504270403faf422eea018c00b15d201445dd820d15d2002c5de801b00a22eec1e4963b00a22eec5dc8bd5273e270494889b30746441a005cae900a22eec0058bcc80372ba40288bbb1f6a0f24877835105fe55d40058f3b2bee0b34165825b05fa1e3c82f801b179900862f88ff2803759e45dd401980162eea00bc91d124a251c7ed9324801f003c5dd805115c50046bfa818f1002005c008401380a22c62008c80122c61fc430c801928f6063ca1b856f0b765fd400980110c1215545168a8d0b8637b4bc18fe306be11f423c93f5004213fc00d402180221fc430c801928f62004bfa8013031e50dc2e1856f22c637b41af93f50aaa16ec51686092f0611e423e8a8d25ca006e00d8fed0255006e0d48128803314a4009907b0aaa16ec51687f10c32063c00d84652cb6017c00c905b1e5207dc0d681a91d1e40da00cc5550b7628b4009846500be1fc430c8fb70032)))) (q (q (ReplayFast.packedGroup 6 0x381c142803b01121d8c031806100b615247708dd1005a045a02dcd1519aa016a013c0351a2a0154022803b006e022466a8e25004e018c030808700b7023c6e8814500b5023e770917d04a23c7a043c0090089009e024821b010e016c0568027018a04f4376969d02f227ec0028353011d021e024821b1dc23bf406680d10a9209441a980c507610156022816d006a34540408e5d0f3a381c6698cd50076021c23d8487006e08547128281230a1e1c72c8e4b1a5a13bc5cc404784ee37440d296b91be5011601a803b00aa0114729804700eb091c01840558112152472e8ee10f42060a022c6ad00760114696830303261e9a022c03501ba064c0954035832600d4020c1211b2100d6022803b0436022472587a70d424b5c721823d1a4a060c01884c1006a010411993f905fa068405481ad06ca0d4c69687af0266076470c404580760bfc11e8030807702246f3803b1a2a011472192d70326394c703826d0d2e1d8c9bf8074808b379c01d8d15008a047c729803b1a2a381c02a8d2d02020424086812d006101563358763078501166f38763008a37440238e0704c24cf411240458102379c01d8d150112064c7038055047a349201cc36508460dfc1c580451c32353409a80391106220447d88b1063601440b04055800a4fe4725842d0ec6130401a8e5d0f0e396400382691c4a473c1c5804518e633c42bb936b0baa08fa003d3050632001ca8d88f8808b473c1c58cc91cb500ee01d826b04e6381c0238e52807700dc044876300aa00ec23380451c863b840438e5308de392c72e87a102b700240c1408781123b84bc48e5d0f3a060a022c763008a11ac72980811c95015602a802f005a00a47218dd11a4a021cad18e06807700eca5a8e52807700ec023c79d1cb900ee703824d008d00de044825f068a381c01b8dd1030605ec72986c50d9202048b78e4b1c8619e401d81c51a2a11ac6c881031a5a014c93c815b111e224477f892d086615740c482931bce55fc023418986ca38949db91e5031107161a28037018d05ee1a28037030608f468a80371ba200b41a28e0704be1d8c08bd33d222502063cd8e5c806f0d147038763006e345414682a11bce394c98180759a5a04246c8403782f60d140e38e0704be02243b18037063e23e44c4808104ce394a01bc0371a4a05ec1a281c71c0e022408b8e25053e0a2c7298de700ea276a08bc19f009e05ec12f8763077a099c72980751a8500de1a28e0704be1d8c0cf8037009e08f468a81171c4a0ef46c8811b04ce392c0e28e52822f097c14f828b1ca6379c34b80552601025e11e8d148127394c703825f063a5e2c47c40479cb21e1c72e4037806e0d14703825f0ec6011c150828f04a63452023c3451c0e1d8c12f831f11f2262401b817b008e0224729823d1a2a020635c807588ce11b42268e42806f0d14703819504be02243b18dd100b6060c05681db1ca619b4765803b005a00dc7218d151a9a045c04980970102040408997a500ea1cc406141db868a060c6e88e0704be02243b186c50d9245bc72186790f85075e18e932124f105b60818d90811302240eb4145805a392c3b18e530f4e11bc33683f104b1047e08f8d90818f08f40c1408980d208c40c980891c0e031c0614089846208642a1806901ae076c11382d103fa097472992e90c0e415406182cf20ce0e1c0b68145011109760c98e0701ae00c42a187630d5a1e9c1808d2d260609620fec1931c0e035c01885431cba345490695a503fa1d8c3c382fd1cb2379c37f957e83fb09ac12e40c78336150c72584b10ec6035c0fe8d2504be024c68a82671ca611bc03d8891112a226c47d80c700a20c7a133c25f0ec60a3c129c2531bcd030e00280c284cb0bfc0184263842e394a12ec2fd1bcd096617f8de6820f2034302885b1f920644341810684af064c70342558326495a129c0552b4509462cb919c803716dc300809f045a0d7400d424b961231045ac8243a3de2f7211dc7cd0fa602a211cce071ca61db472c412d825a1e9a111c84b29f108862d98a6c824b14ec2dc8125086e1af4248421d843a070c132421d854e2afa10bc28f050d083642c8c4106da2c220e0c197038106360c68b2c838f034c12a41b9835e00f4358801483670ab461541958432087402d419190b650f20bcc1790726013a059c0b10dea02cc427418786ee57f20bcc2712941057659d8043193d04f60ae824b027a0dbc027415d873a0dd4027415190aa214c2cb85d50c6905360268aec809f0014027414b85fe016a09bc03f038d04be34182f2824b10dc7f18ffd0ade1f3425380a8822b17bcb7e410587a2095a022c02f008903d607a825081df17e40d940e5800a088206dc15f029502460708090819f001411140cb8376439a045c42f0485003e001800f095e0642007c3f90006014420080690ec62c844f089e50a9605347bd8a6d053a17d40658b172116068c0bc800f01162bba065c05100d2000c0a6854b1ef60a740658689164d032e0288b21085e119c2878333057639b2036c193049e094c653811502f6016a001c00300ca01b2060c11503260542036c8650802068c06080030b7e01b4308805108021fdc2fd89e301962cb42a780cf1592036c00f81c90412152c31985d30bae50e4593849f12c624541f083cd195204bc1a4820c81b7057c06040cf8006) (q (ReplayFast.packedGroup 6 0x2c9c3499615139223440f680dd28ad0126002801d035e0c4c00a809f0622011e07e9456803b014483b8ac9002e23240078b3a802f0014028801d1676203459889e302be0134a99950920a206bc5938519008e0054b07801701ba036a023c24f0656087a00ec0511662007400c4041842207ac04f822d01ca0d7403694a2803b20e403f815f009a0904002887100a2278c00e804d0292003200ec9e30245006e028801b06ca4bdc53692512a8a216c59681750fbe2ce40ac801d1aa1006e00292f706ca0144536854104062b240c0804110b658c459c801f2cde006c0c64041800a014484f8f7b003e5cd45964035800a00f45848005009200f46248005008e015401a87db00a600f40208a99035e17fc3fe81c302ae26ec9e6881f18561bdc117842d08e206d44af405380a6011a01ac0470b6e015c10181970069015e34e804680ab537c0234053832e16fc0ff88af006b00d4bb44047800a011a024c00522ea011e01e8248808b06a40b740358c3207dc01a81f280830014744801e807b0014bbc803d102a54fa01ec00500a200f402f8b3900762cc201ec00500a200dc01e801f1672073c6c980050c3a01040d78f8f12da251c29081cf101a18645938455008a182c02385e9093a13cc04c84f4808f00142ce859b03f2445c51f4045800a2c9c02081af101a1864590838f0c8a2ea45964041ab96358459087330e9e08a201ec00507ba1874028803700be2ce440090c7035e14847c7896d12f2251c8198a4305d21ccc3ab875b164e0df43f18b2101ba03cc73d804d2c1e005412781c11d1e059a01dd6590c0a216c097819080731464bef8f9f224100de002803c806b17841114003800621ba019c00525562c843148e750b2614640c685eb00d62c9a017c5fd110d00560028014805b559ca3492ed0162458a015c0b703a900a65848051046d009e0a6804d00862f6a004c8090141001e01f80291cb2381c0158183000e1dbc00440078056060c0148e591c0e001c6968027005e031c68a802d02b6392c2778005006e00d461994ab2be600cc6114037805e097c0148e591c0e001c6968de70d324dfa01ac293095900b60158dd1005e031c68a802d04be060c0148e591c0e001c6968e530cda1cac23780098012392a017c02b030637440148e591c0e001c6968027005e394c13c815b1c9613bc5cb94ab0a12141caf98b8d0b2a174c5c9846f0a36345464b81130c6500be0158183005200bc11e8d15001239640038d2d004e392c2778b97295657cc0198b8c805f00ac0c18dd11c0e09dc04b402b800e34b470380291cb2009c0158de70612084c02b802f04be09ac134826d1a2a389472993f9034a349404e80350072112472140358ede522c725402f800e34b402b8e07005239645bd88e7112a22a4017876f1c9606940208d15000e34b46928127013a4814002940501c6066c052402f800e34b40148e590d324dfc703402b805600bc1278027000a0a6a017c029004e00ba015c029004e00ac017c217047100ae12f8e07004e00ac39b8e53050a34546e58b65037100ae0148e07000e009ca55802b008234541428262805700a472c80071a5a009c72584ef000a30cc0288b248053009c0148de70056085c7298e070052379c0158d91005e34541428005004e0bfc0188e390236392c3bb803508063894145829a806b394c0148de71b2200bc68a82ff0062046c725846f1c0e1ddc1428005004e024c5c4402f82260992015c0290296379a014cd910056046c69281211a2a00a4703826b000e34b404e8183006a015c013802f24f201cc233819b05220a7c0cf81c71c4a06746a681fb062a23d4321813302e100be4488895113623ec14c8428805700d40038027005604ac0c182a1035500ae7258035000e34b47038245032a044c68a826b01ae034c0668033006e37440d286811be65ca444788f500f649e418a802f0056390c6a681b11e0e14e471283bd009a02e40cc93b4806f09ac02b802d00ee223c4488eff11ae36ba01ac0071a5a381c72990e904da3bfc47a80350062364408d8036806b364472980351a2a381c0038d2d21d23bfc47a826d024200de7258777063100d670380071a5a43a447388a9112a09b402b80671b2200d4692812b03060274b418cfb240a038c2338e43033607947708541018500d60038d2d21d223a44b5826d0d2e046c72583db0eee11bc6a6837b0d6a374433494931cb5001e022810f1b22040c01881091a2a349401481831c96381c01b80351dc212c417e8de704d60c0472c876f000d00d66928e4b1c86138c23584c1006a2c3a01bcd91021234540818d250052043c0188e0708ce0bf41808de71cb209ac126403580a2001460f402784ae00d468a80271c860124725846b005e00ec01b831100aa34b40958053008e3972029cd1500a60c447218e4b08d600bc3b18e53092a1e9c142927905fe1d444478e391be62e4445180a303ae0fe4071404780a61d8c3c38e5909de011c93c888f112e2254451896912a623ec07487410a460c740fd801880ab0c440248035007605b403a4049804e390c01a8d150102397472987a10f1a381c72c805d1a5a01160888d90804f064c02a8e53008a012401a8d150076086c01b8e07050a009c02d80870f4e001418182ff0ea20e941cf8e3901560fa49fd8b3c80b700d468a80551ca6) (ReplayFast.packedGroup 6 0x39d4314818d0022088200cc00512e23fe44b6894700120004439801d0016003456482e9164e4cdc584805f217229b4110819714865f1cb6d80d50e66175c00d917901d6114c2c680271e3e0904bde818c801b001458481af0026007c1fa800d12da25e4763903326ea29b49ec90ab0029003600281151cea006c0c6843703c10006002800b161200240d7801d0026007c0008ac9218a2cec86591c9273e187c4b6803280030014005805f000243e4179817d23fe33f4a1e8cf522d10006002800b001a00240d7801300be2cec0008085000a2c2400e8013003e29b401c8b2701fe5b6c2f2914880030014584801f16760fdc00e804d00e2000404a8a6c801b001400e805f0bda063409d800c8017001400481af003a002c4398b3b000a004c00f97b71611002e00280370a422c24009801f100200f456483f5030a29b4008916327b2063439980150bda08d2004c005003a01e400488590016010c018818d008a006c02080371d4245b43de896d21c2251c00c90e680830014124815d00820072022c009001621640b24031800a004c00f800910b2002c0ae87ff003a010c03c805f0c12011401b80310e661d1c3a9874d0f1a2c9c11d8493106a006c8e880be808b0014004885900160574124801d00be049400d804181f200142f780430a5e2c9c2888013003e0fdcb1280050026007c3ff80cb02c500c6002800910b2002c00e80430326017c0b2801b22da25b44a38197003207e4186830b019e096c0d0823a8033037407f81cb164d002e0028859003a004c00f805f0016014400c8b3b159206348e490cb0bde006c09280370a2a5944593400b800a0832004c00500f20074009801f00be20bc3de800900161d1c3a6810b0476013c0c685ab001a00645048b088033014459d9349159100360028013003e0924bdb815c801701e468096db000a064c03c87a523fe1ea402f8013001220bc3de801d001a02fc0058f99031a006c7508549006d003603c87a5105e1afc35e8037001a05a400d400d800a1ef400e801f1d4245b40c6896d0fae013c0188051001a2cec00c8ac8806300141578c4a803b0014073401b800a06ca004c0790ea243d406c825500121fbc2e991ff015206840594017a4962a62009c00500621874009801d002e057c5848025000a004c00e815f17ba2c2402f880d020e068c116801b06ba183c07b80070d0a1a0c34393b3039a30ec05a91ac80630014009801d002e06bc584805f049231045ac85f3006221cc43a880d29d254243998c350a32189c4b68ec7128e3ecc06d4031800a004c00e8c41002e06bc018851f0a3214846158053186900c60028017035e427c009805f003a2c240af8bdd049208b46258b59037a31042f9862712da25bc7b08f870062036c10581a3073e38a40c381dc8063001406e80fd2d2e30d200bc0050026007402f8017049200c40208fb5059604743ac4041800a004c00e8017049231040188b090082068c188805f17ba1efc670875919ba06340c785bb029201140e8809f02ee08b2022c1bf062d0106002803123b6005c02f80408063001400b805f0062420c020c15f008100c60029535002f0014009801d1612187446480448027001400b8051002600c430e804a806300c4002801700a209245ac81bd1882011c02480131896064c02b80611856016c02e40618326150c701405d800a384429b8549186a1c9c01b405b800a064c02d85f30c22014441d862712da25bc02e8c35287214dc24e8cc1115901764a385f309e2445406e813680b73834088813680af00140c981bd0be601446bc8d7f1962150c29b8549185630d401b85b10c4625b4b29883b1aed011e002801700a201240238c4100ae30ac1248b592bea30d428c81af0326016c54c820f019213bc6bf405b800a011c00b80510092310402b8c2b2bea30d428a80370e2a092402f96a5187604741254057800a1434288851b186a462401b4055800a143430180511d1a18c401b85950a2e3acc61a4053a00e00da024c049040e001400b805100921d4c61a8733002630ac02985110095014e002801700a2064c0298c410e4e00dc2a48e0280a7152c701404b8136057c5ee40498062011e30e8013002e01160af8024806300140098873007e382a009c005002e014404f80451882004ca7487330ea21d7c0d78c350a32267c3bd803f01ae1bdc0184013800a005c0288c2b008a310402f803f29d21ccc3a8875f035e30d4009899f008e312404f9295045a4a6c39987570ef61bdc745823b0401011e002881506d61ccc0464045800a23240d7801700a2011461589e9186a144c01f9406808b001402f801b820e203404f83ef0bca4a54116929b007e011406b854103a605bc2708131070e0d6477e4017800a2c240af804d20ee2b2400b803f008e2cec40688c92a12006c0d78b271642144ca034047800a00fc58490771592005c02f883907f2003c70781af10de07a406d8b2101ba03f459386930a260814818961a803b0014028831113c600740d78313002a01140238b3a808b027c406822d01ea0fbc0a1804b01a20112023c005003a06bc189801500a2027c83b8ac9062201240f48b2100a6011c5934053900e0fe402889e30e72144ca56814907de037453681bb27ba06044d44049800a014483b8ac907f200740d78313002a027c1888b390092))) (q (ReplayFast.packedGroup 5 0x8240414009800a000c0008013003e017c00481ff031600f4a018ea71fae526c0d18ea5003606ec0b582df0a9e0632004c05115920014009801f07ea07243b180010b7e000c41c92f70412006c8108513093e068c3fe800b0bf61bf49e682df000e26cc4dd854f0b0a332ca348ec7122243c44a2818d03de151c315803f07c6132c037809d197a246c6674003800a00040018605001206bc00780511676004453685bf25ee08248588633003600dc29a970d001a00540dc831300f900460028013003e003c0288b3b001206bc0008011001a5f7c4e488d11f9a0a22008c005001e004c00f805116760fdc3ff86110006000402f80fd279e14d456481c91f9a58c446588d3009a272cbaf975b03ce1ccc00d80fb0a1212742f1845f27be05040c6400f800a00240d7800100061874009801f1612312c0e180250c221ffc0078a99002200349e78b5907f6249ca0888cb11a6160c4e5975f0e6657d407d801b093a00ba008c00503e21aba007c0050c0a4bdc104907b00361414a8a818d0a6a153c152800d800a03b2004c00500060004845803700d2006c43281930a963dec15d8689031a022c645800f1869000e0009779000a000c5848c4b034600045ac800d035e21bc004801b00aa15047284009800a336c009801f1612070c00082df0012005c61a400d800a004c00f800318962d641fd8b090346000430e809b004a002454c8005000201a400d81930c222c242ff8013003e070c3fe854b00ca08240c695150a9e174ca1c8c3502c6127c45e89b312c62454082822a80130014009801f07f60004b3886c70319000e00080511676000c004400b800a004c00f81c919b6014400082df0cb22c9c9258a6c800700140014009800a0144009801f2f6e2cea000c00b00a2000456490b90011000600280010346004c00f800b00a2002400e85f100be47240108b3b0772063c82581a7004612a404880a70319002e0028013003e09245ac80010346007458490cd1896002402f818f20961fc44048023079a52440d380f101220634b3385ab0f7a0bec0a3817320990026002801d0002068c2f88013003e017c0048b0904922d6410e8a99219a083c0c085b31896365c899963d17023d8c43a80dd12de2f740c681931ec2500407081df04b602f40604009800a00040d1801d0026007c0288a6d2c1625b47638fcd159254fc05d8b3a8003001400e8013003e017c0008051038617cc0218b592392312c0048a9924fe2e044b78bdd1ec203ac304906b0319002600280510026007c0218b590be647246258011031a04a41214001800a00240d7801d00160004439800d15920ba459385190032) (q (ReplayFast.packedGroup 4 0x4c40034015800a004400080030032003400b854100260024584800b16b2082454c81a3003a39443168ccb199a01a40d786030c26185400f91630eb6212c010966b069601bc15f80371c92127435885e9002a04fc01594ac80430014000860300122c240d18013003e1ff40e1800300be063441190b50f7a5c5c46088c722aa25646f6817f01dd0076002800100d206bc0048b090bfe184c009801f0386145c01b834b031a153c85a8155117a0b2427682be80331d7c29a80fb0a12178c16a4017800a004c00f81a300122c240e1801b007e00041048a990006002c02f80170a8e00640d7885f00b2046200cc2df0a26332a00bc0050036002458481a316b2000c000805f006e537c0db860f031a001c2db86010059004600280090002000c009801f1612070ca0181a329be06bc00885410a6a006c0068cb305bd004600180012806001400080030346003ca6f81af006e36d400d961d001a145c6c6400f800a004c00f80091612070c00180012aee545caa38fd7001a06340d7801b0a9e0b7a005c035040603e42a381f480130004028800900162b242eb82031f55002e0288003000200245648f65007900260028051001229b40018013003e017c7ae96310052013406f80148013001400180010012537c0d7400980060004004800d0ebe) (ReplayFast.packedGroup 3 0xa0024000800300162d645848013003e017c01d81a30bfe001c06e800d153244dc1648ec702aa59ac0c6400d800a000c000801110be06bc00380fd001a0374009805f0076068c00f92f70412006c00793cd015e00da008c005000e03f400680dd00122c2402f8001000600ec0d185ff00162d641798011153234e497b8209057a183c00d815103c600dc399814f03190046002800916120004164814702aa054c0c68bdd0b6e180409c4007800a017c000800300760014000800300320034004801104122a640058b5900be068c00b80690a8206bc00e8e51002a2024424803f1c9a0c34a03876904b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39096 : (runProg 6 (evenMask 217) (s39096,get4 s39096 0) p39096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h95 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3134 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u72 Z811 72),(R Z4350 u22 22),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1625,Z5716,Z1625,Z1625⟩,⟨(R u109 Z2356 109),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3323,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1006,(R Z4962 u22 22),Z1006,Z1006⟩,⟨Z1870,(R (R Z5840 u60 60) u124 124),Z1870,Z1870⟩,(R u113 Z2552 113)⟩,⟨⟨(R u72 Z380 72),Z3560,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u87 Z1190 87),(R Z5150 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2041,Z6801,Z2041,Z2041⟩,(R Z2756 u22 22)⟩,⟨⟨(R u43 Z519 43),Z3773,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1336,Z5371,Z1336,Z1336⟩,⟨(R u43 Z2216 43),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3183 u30 30),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z904 u22 22),Z4549,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1678,Z5754,Z1678,Z1678⟩,⟨(R Z2456 u64 64),(R (R Z7734 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3380,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1031,(R (R Z5033 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u45 Z1899 45),(R (R Z5869 u60 60) u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u72 Z397 72),Z3616,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u87 Z1228 87),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2066,(R (R Z6992 u30 30) u94 94),Z2066,Z2066⟩,Z2778⟩,⟨⟨(R Z587 u16 16),Z3827,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1389 91),(R (R Z5409 u60 60) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2238 107),(R Z7377 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3235 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R (R Z4683 u60 60) u124 124),Z933,Z933⟩,⟨Z1774,(R (R Z5780 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2495 49),(R (R Z7777 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3454,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u87 Z1070 87),(R Z5065 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1956,Z6469,Z1956,Z1956⟩,Z2664⟩,⟨⟨(R u65 Z446 65),Z3672,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u72 Z1244 72),(R Z5209 u22 22),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u72 Z2090 72),(R (R Z7218 u30 30) u94 94),(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R Z2811 u23 23)⟩,⟨⟨(R u45 Z627 45),Z3881,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1430,(R Z5484 u22 22),Z1430,Z1430⟩,⟨(R u107 Z2277 107),(R (R Z7425 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2953⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3299,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R Z4904 u78 78),Z990,Z990⟩,⟨(R u107 Z1828 107),Z5805,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2520 113),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z318,Z3500,Z318,Z318⟩,⟨Z1137,(R (R Z5095 u22 22) u78 78),Z1137,Z1137⟩,⟨Z1991,(R (R (R Z6600 u30 30) u64 64) u94 94),Z1991,Z1991⟩,(R u49 Z2700 49)⟩,⟨⟨Z484,Z3716,Z484,Z484⟩,⟨Z1299,Z5298,Z1299,Z1299⟩,⟨Z2176,(R Z7301 u16 16),Z2176,Z2176⟩,Z2834⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4177 u60 60) u78 78) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1489 u30 30),(R (R Z5629 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2324 109),Z7526,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3143 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u72 Z821 72),(R (R (R Z4359 u22 22) u60 60) u124 124),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5736,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z7658 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3328,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1016,Z4990,Z1016,Z1016⟩,⟨Z1879,(R (R Z5850 u60 60) u124 124),Z1879,Z1879⟩,(R u113 Z2556 113)⟩,⟨⟨(R u72 Z384 72),Z3582,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u87 Z1197 87),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2047,(R Z6828 u64 64),Z2047,Z2047⟩,Z2763⟩,⟨⟨(R u107 Z542 107),Z3795,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1343,Z5378,Z1343,Z1343⟩,⟨(R u43 Z2221 43),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2872⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3189,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z908 u22 22),(R (R Z4580 u60 60) u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5764,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7740 u30 30) u64 64) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3388,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1035,(R (R Z5044 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u109 Z1925 109),Z5976,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u72 Z401 72),Z3620,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u87 Z1232 87),(R Z5178 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2077,(R (R Z7044 u30 30) u94 94),Z2077,Z2077⟩,Z2782⟩,⟨⟨Z603,Z3842,Z603,Z603⟩,⟨(R u91 Z1400 91),(R Z5432 u22 22),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2242,(R Z7384 u16 16),Z2242,Z2242⟩,Z2890⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3239,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4699 u60 60) u124 124),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1778,(R (R Z5786 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2507 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3460,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1077,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1077,Z1077⟩,⟨Z1965,(R (R Z6573 u30 30) u94 94),Z1965,Z1965⟩,Z2673⟩,⟨⟨Z460,Z3682,Z460,Z460⟩,⟨Z1254,(R (R (R Z5219 u22 22) u60 60) u124 124),Z1254,Z1254⟩,⟨(R u72 Z2094 72),(R (R Z7248 u30 30) u94 94),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2818⟩,⟨⟨(R u45 Z634 45),Z3885,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 Z1440 91),(R Z5495 u22 22),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2309 45),(R (R Z7444 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨Z149,Z3306,Z149,Z149⟩,⟨Z994,(R Z4914 u78 78),Z994,Z994⟩,⟨Z1849,(R (R Z5814 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2524 49),(R (R Z7807 u64 64) u95 95),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3506,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1144,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1144,Z1144⟩,⟨Z1995,(R Z6764 u16 16),Z1995,Z1995⟩,(R u113 Z2714 113)⟩,⟨⟨Z499,Z3741,Z499,Z499⟩,⟨Z1310,(R (R Z5304 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2195,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2195,Z2195⟩,Z2844⟩,⟨⟨(R Z747 u16 16),Z4229,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5641,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2328 109),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3151 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4459 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1669,(R (R Z5744 u60 60) u124 124),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7675,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z183,Z3352,Z183,Z183⟩,⟨Z1022,Z5011,Z1022,Z1022⟩,⟨Z1884,(R (R Z5857 u60 60) u124 124),Z1884,Z1884⟩,(R u49 Z2576 49)⟩,⟨⟨(R u72 Z388 72),Z3589,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1201,(R Z5158 u78 78),Z1201,Z1201⟩,⟨Z2051,(R (R Z6850 u30 30) u94 94),Z2051,Z2051⟩,Z2770⟩,⟨⟨(R u107 Z551 107),Z3811,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1353,Z5389,Z1353,Z1353⟩,⟨(R u43 Z2225 43),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2876⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3207 u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z925,(R (R Z4611 u60 60) u124 124),Z925,Z925⟩,⟨Z1754,Z5769,Z1754,Z1754⟩,⟨Z2482,(R Z7762 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z231 65),Z3417,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1040,(R (R Z5051 u60 60) u124 124),Z1040,Z1040⟩,⟨Z1943,(R Z6245 u16 16),Z1943,Z1943⟩,Z2647⟩,⟨⟨(R u72 Z405 72),Z3637,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u87 Z1236 87),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u72 Z2082 72),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2786⟩,⟨⟨Z613,Z3868,Z613,Z613⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z5439 u22 22),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u43 Z2247 43),(R (R Z7391 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨Z87,(R Z3260 u95 95),Z87,Z87⟩,⟨(R u87 Z968 87),(R (R Z4712 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1782,Z5792,Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3465,Z283,Z283⟩,⟨Z1122,(R Z5080 u78 78),Z1122,Z1122⟩,⟨Z1975,(R (R Z6585 u30 30) u94 94),Z1975,Z1975⟩,(R Z2678 u124 124)⟩,⟨⟨Z470,Z3690,Z470,Z470⟩,⟨(R u91 Z1281 91),Z5264,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7263 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u109 Z663 109),(R (R Z4110 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 Z1445 91),(R Z5505 u22 22),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2313 109),(R (R Z7457 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2982⟩⟩,⟨⟨⟨Z161,(R Z3313 u124 124),Z161,Z161⟩,⟨Z998,Z4924,Z998,Z998⟩,⟨Z1858,(R (R Z5820 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R Z7836 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z330 72),Z3524,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u87 Z1175 87),(R Z5126 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2008,(R Z6776 u16 16),Z2008,Z2008⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z506 u78 78),Z3760,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,(R (R Z5310 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2203,(R Z7332 u16 16),Z2203,Z2203⟩,Z2852⟩,⟨⟨Z772,(R (R Z4243 u60 60) u124 124),Z772,Z772⟩,⟨(R Z1517 u94 94),(R (R Z5647 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z7599 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3179 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4541 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1673 u94 94) u95 95),Z5749,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7701 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z187,Z3372,Z187,Z187⟩,⟨Z1027,(R (R Z5018 u60 60) u124 124),Z1027,Z1027⟩,⟨Z1888,Z5864,Z1888,Z1888⟩,(R u49 Z2588 49)⟩,⟨⟨(R u72 Z393 72),Z3609,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z5165 u78 78),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2057,Z6874,Z2057,Z2057⟩,Z2774⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z3818,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1357,(R (R Z5400 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u107 Z2230 107),(R (R Z7370 u16 16) u95 95),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,(R (R Z4662 u60 60) u124 124),Z929,Z929⟩,⟨Z1769,Z5775,Z1769,Z1769⟩,⟨Z2486,(R (R (R Z7772 u30 30) u94 94) u95 95),Z2486,Z2486⟩⟩,⟨⟨(R u65 Z239 65),Z3434,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5057 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1949,(R Z6400 u64 64),Z1949,Z1949⟩,(R Z2653 u60 60)⟩,⟨⟨(R u65 Z434 65),Z3653,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1240,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1240,Z1240⟩,⟨Z2086,(R Z7185 u16 16),Z2086,Z2086⟩,Z2795⟩,⟨⟨Z617,Z3876,Z617,Z617⟩,⟨Z1413,(R (R (R Z5461 u22 22) u60 60) u124 124),Z1413,Z1413⟩,⟨(R u107 Z2270 107),Z7401,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3292,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z4726 u60 60) u124 124),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u107 Z1815 107),Z5798,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3491,Z292,Z292⟩,⟨Z1128,(R (R Z5089 u22 22) u78 78),Z1128,Z1128⟩,⟨Z1985,(R (R Z6595 u30 30) u94 94),Z1985,Z1985⟩,(R u49 Z2682 49)⟩,⟨⟨Z475,Z3710,Z475,Z475⟩,⟨Z1287,(R (R Z5274 u60 60) u124 124),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2830⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4124 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1456,Z5606,Z1456,Z1456⟩,⟨(R u109 Z2320 109),Z7502,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2992⟩⟩,⟨⟨⟨Z165,Z3318,Z165,Z165⟩,⟨Z1002,(R (R Z4949 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1864,(R (R Z5832 u60 60) u124 124),Z1864,Z1864⟩,(R u49 Z2532 49)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3547,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u87 Z1181 87),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2021,Z6788,Z2021,Z2021⟩,Z2736⟩,⟨⟨(R Z510 u78 78),Z3764,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1327,(R (R Z5349 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u43 Z2210 43),(R Z7337 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z776 u95 95),(R (R Z4303 u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1582,Z5711,Z1582,Z1582⟩,⟨(R u45 Z2336 45),(R (R Z7643 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3137 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u72 Z812 72),(R Z4352 u22 22),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1630,(R (R Z5722 u60 60) u124 124),Z1630,Z1630⟩,⟨(R u109 Z2357 109),(R (R Z7654 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3325,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1007,(R (R (R Z4963 u22 22) u60 60) u124 124),Z1007,Z1007⟩,⟨Z1875,Z5843,Z1875,Z1875⟩,(R u113 Z2553 113)⟩,⟨⟨(R u72 Z381 72),Z3566,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u87 Z1193 87),(R Z5151 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2043,Z6819,Z2043,Z2043⟩,(R Z2757 u22 22)⟩,⟨⟨(R u43 Z521 43),Z3774,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1337,Z5372,Z1337,Z1337⟩,⟨(R u43 Z2217 43),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2869⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3184 u30 30) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z905 u22 22),Z4566,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5757,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z7736 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3382,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1032,(R (R Z5039 u60 60) u124 124),Z1032,Z1032⟩,⟨(R u45 Z1905 45),(R (R Z5870 u60 60) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u72 Z398 72),Z3617,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u87 Z1229 87),(R Z5173 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2074 u8 8),(R Z7000 u64 64),(R Z2074 u8 8),(R Z2074 u8 8)⟩,Z2779⟩,⟨⟨(R Z588 u16 16),Z3829,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1390 91),(R (R Z5412 u60 60) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2239 107),(R Z7379 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2887⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3236 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R (R Z4684 u60 60) u124 124),Z934,Z934⟩,⟨Z1775,(R (R Z5783 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u49 Z2497 49),(R (R Z7778 u30 30) u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3455,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u87 Z1071 87),(R Z5067 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1959,(R (R Z6533 u30 30) u94 94),Z1959,Z1959⟩,Z2666⟩,⟨⟨(R u65 Z449 65),Z3675,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1245,(R Z5216 u22 22),Z1245,Z1245⟩,⟨(R u72 Z2091 72),(R (R Z7229 u30 30) u94 94),(R u72 Z2091 72),(R u72 Z2091 72)⟩,(R Z2812 u23 23)⟩,⟨⟨(R u45 Z628 45),Z3882,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1434 u27 27),(R (R (R Z5485 u22 22) u60 60) u124 124),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 Z2299 45),Z7429,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2963⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3300,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,(R Z4905 u78 78),Z991,Z991⟩,⟨(R u107 Z1830 107),Z5807,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3501,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1140,(R (R Z5096 u22 22) u78 78),Z1140,Z1140⟩,⟨Z1992,(R Z6672 u64 64),Z1992,Z1992⟩,(R u113 Z2708 113)⟩,⟨⟨Z488,Z3733,Z488,Z488⟩,⟨Z1305,(R (R Z5300 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2177,(R Z7302 u16 16),Z2177,Z2177⟩,Z2840⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4178 u60 60) u78 78) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1490 u30 30),(R (R Z5635 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2325 109),(R Z7530 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3145 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z822,(R (R (R Z4360 u22 22) u60 60) u124 124),Z822,Z822⟩,⟨(R (R Z1650 u16 16) u64 64),Z5738,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3337,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1017,Z5002,Z1017,Z1017⟩,⟨Z1880,(R (R Z5851 u60 60) u124 124),Z1880,Z1880⟩,(R u113 Z2557 113)⟩,⟨⟨(R u72 Z385 72),Z3583,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z5155 u78 78),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2048,(R (R Z6839 u30 30) u94 94),Z2048,Z2048⟩,Z2764⟩,⟨⟨(R u107 Z545 107),Z3799,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1347,(R (R Z5379 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u43 Z2222 43),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3195,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z4592,Z920,Z920⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5765 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2475,(R Z7746 u95 95),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z225 65),Z3390,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1036,Z5045,Z1036,Z1036⟩,⟨(R u109 Z1930 109),Z6005,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2626⟩,⟨⟨(R u72 Z402 72),Z3632,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z5179 u78 78),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u72 Z2079 72),(R Z7056 u16 16),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2783⟩,⟨⟨Z605,Z3854,Z605,Z605⟩,⟨(R u91 Z1401 91),(R Z5435 u22 22),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2243 43),(R Z7386 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2891⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3242,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),(R (R Z4700 u60 60) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1779,(R (R Z5787 u60 60) u124 124),Z1779,Z1779⟩,⟨(R u113 Z2508 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3462,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u87 Z1082 87),(R Z5071 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1967,(R (R Z6577 u30 30) u94 94),Z1967,Z1967⟩,(R Z2675 u124 124)⟩,⟨⟨Z463,Z3683,Z463,Z463⟩,⟨(R Z1275 u27 27),Z5241,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u72 Z2095 72),(R (R (R Z7257 u30 30) u94 94) u95 95),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2819⟩,⟨⟨(R u109 Z657 109),Z3886,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 Z1441 91),(R (R (R Z5496 u22 22) u60 60) u124 124),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2310 45),Z7448,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z2969 u60 60)⟩⟩,⟨⟨⟨Z150,Z3310,Z150,Z150⟩,⟨Z995,(R Z4917 u78 78),Z995,Z995⟩,⟨Z1850,(R (R Z5815 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2525 49),(R (R Z7816 u64 64) u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3517,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1145 u94 94),(R (R Z5101 u22 22) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1996,(R Z6767 u16 16),Z1996,Z1996⟩,(R u113 Z2718 113)⟩,⟨⟨Z500,Z3756,Z500,Z500⟩,⟨Z1311,(R (R Z5307 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2197,(R Z7315 u16 16),Z2197,Z2197⟩,Z2846⟩,⟨⟨(R Z748 u16 16),Z4231,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5642,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2329,(R Z7556 u64 64),Z2329,Z2329⟩,(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3153,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4460 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1670,Z5746,Z1670,Z1670⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7678,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u72 Z184 72),Z3353,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1024,Z5013,Z1024,Z1024⟩,⟨Z1885,(R (R Z5860 u60 60) u124 124),Z1885,Z1885⟩,(R u49 Z2577 49)⟩,⟨⟨(R u72 Z390 72),Z3591,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1219,(R Z5160 u78 78),Z1219,Z1219⟩,⟨Z2052,(R (R Z6851 u30 30) u94 94),Z2052,Z2052⟩,Z2771⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z3813,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1354 u94 94),Z5393,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2227 107),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2877⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3208 u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R Z4612 u60 60) u124 124),Z926,Z926⟩,⟨Z1755,Z5770,Z1755,Z1755⟩,⟨Z2483,Z7763,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z232 65),Z3418,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1041,(R (R Z5054 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1944,(R (R (R Z6257 u16 16) u30 30) u94 94),Z1944,Z1944⟩,(R Z2650 u60 60)⟩,⟨⟨Z406,Z3639,Z406,Z406⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z5185 u78 78),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨Z2083,(R (R Z7180 u16 16) u95 95),Z2083,Z2083⟩,Z2787⟩,⟨⟨Z614,Z3873,Z614,Z614⟩,⟨(R u91 Z1410 91),(R (R (R Z5440 u22 22) u60 60) u124 124),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2249 43),(R Z7392 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3261 u95 95),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z969 87),(R (R Z4722 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1784,(R (R Z5793 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3467,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1124,(R Z5083 u78 78),Z1124,Z1124⟩,⟨Z1976,(R (R Z6586 u30 30) u94 94),Z1976,Z1976⟩,(R Z2679 u124 124)⟩,⟨⟨Z471,Z3696,Z471,Z471⟩,⟨(R u91 Z1283 91),(R (R Z5265 u60 60) u124 124),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u87 Z2823 87)⟩,⟨⟨(R u109 Z664 109),(R (R Z4111 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u91 Z1447 91),(R (R (R Z5506 u22 22) u60 60) u124 124),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2315 109),(R (R Z7459 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2989⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3315 u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z999,Z4931,Z999,Z999⟩,⟨Z1859,(R (R Z5825 u60 60) u124 124),Z1859,Z1859⟩,(R u49 Z2529 49)⟩,⟨⟨(R u72 Z331 72),Z3525,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u87 Z1177 87),(R Z5138 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,Z6779,Z2017,Z2017⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z507 u78 78),Z3761,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1321,(R (R Z5311 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2204,(R Z7333 u16 16),Z2204,Z2204⟩,Z2853⟩,⟨⟨(R Z773 u95 95),(R (R Z4244 u60 60) u124 124),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1518 u95 95),(R (R Z5650 u60 60) u124 124),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2333 45),(R (R Z7601 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3180 u30 30) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4542 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R Z5750 u60 60) u124 124),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7703 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z191,Z3373,Z191,Z191⟩,⟨Z1028,Z5020,Z1028,Z1028⟩,⟨Z1889,Z5865,Z1889,Z1889⟩,(R u113 Z2602 113)⟩,⟨⟨(R u72 Z394 72),Z3613,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z5166 u78 78),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2060,Z6875,Z2060,Z2060⟩,Z2775⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,⟨(R Z1358 u94 94),Z5403,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z7372 u16 16) u95 95),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3226,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R (R Z4664 u60 60) u124 124),Z930,Z930⟩,⟨Z1770,(R (R Z5776 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3439,Z244,Z244⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5058 u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1950,(R Z6448 u64 64),Z1950,Z1950⟩,(R Z2654 u60 60)⟩,⟨⟨(R u65 Z437 65),Z3654,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u72 Z1241 72),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2087,(R Z7186 u16 16),Z2087,Z2087⟩,Z2804⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,⟨Z1424,(R (R (R Z5470 u22 22) u60 60) u124 124),Z1424,Z1424⟩,⟨(R u107 Z2272 107),Z7406,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3293,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z4727 u60 60) u124 124),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u107 Z1818 107),(R (R Z5799 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3495,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1131,(R (R Z5091 u22 22) u78 78),Z1131,Z1131⟩,⟨Z1986,(R (R (R Z6597 u30 30) u64 64) u94 94),Z1986,Z1986⟩,(R u49 Z2687 49)⟩,⟨⟨Z477,Z3712,Z477,Z477⟩,⟨(R u91 Z1292 91),(R (R Z5282 u60 60) u124 124),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7295 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z693 u16 16),(R (R Z4132 u22 22) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1465 u124 124),Z5612,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z7503 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3319,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1003,(R Z4955 u22 22),Z1003,Z1003⟩,⟨Z1866,(R (R Z5835 u60 60) u124 124),Z1866,Z1866⟩,(R u113 Z2549 113)⟩,⟨⟨(R u72 Z335 72),Z3550,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u87 Z1184 87),(R Z5147 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2022,(R Z6792 u64 64),Z2022,Z2022⟩,Z2745⟩,⟨⟨(R Z511 u78 78),Z3765,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1330 u30 30),Z5363,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2212 43),(R Z7338 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u72 Z808 72),(R (R Z4304 u60 60) u124 124),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1588,Z5713,Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z7647,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3139 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z813,(R (R (R Z4357 u22 22) u60 60) u124 124),Z813,Z813⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5729 u60 60) u124 124),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2358 109),(R (R Z7655 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z176,Z3326,Z176,Z176⟩,⟨Z1008,Z4980,Z1008,Z1008⟩,⟨Z1876,(R (R Z5844 u60 60) u124 124),Z1876,Z1876⟩,(R u113 Z2554 113)⟩,⟨⟨(R u72 Z382 72),Z3569,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R u87 Z1195 87) u95 95),(R Z5152 u78 78),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2044,(R (R Z6820 u30 30) u94 94),Z2044,Z2044⟩,(R Z2759 u22 22)⟩,⟨⟨(R u43 Z525 43),Z3793,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1341,Z5375,Z1341,Z1341⟩,⟨(R u43 Z2218 43),(R Z7357 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2870⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3185,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u22 22),Z4568,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5758 u60 60) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7737 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z211 1),Z3384,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1033,Z5042,Z1033,Z1033⟩,⟨(R u109 Z1918 109),(R (R Z5872 u60 60) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u72 Z399 72),Z3618,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R Z5174 u78 78),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R Z2075 u8 8),(R (R Z7005 u30 30) u94 94),(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2780⟩,⟨⟨(R Z590 u16 16),Z3830,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1394 91),(R (R Z5415 u60 60) u124 124),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2240 107),(R Z7380 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3237,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z4697 u60 60) u124 124),Z936,Z936⟩,⟨Z1776,Z5784,Z1776,Z1776⟩,⟨(R u49 Z2505 49),(R (R Z7780 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3456,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u87 Z1072 87),(R Z5068 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1962,Z6545,Z1962,Z1962⟩,Z2667⟩,⟨⟨Z455,Z3677,Z455,Z455⟩,⟨(R u72 Z1246 72),(R Z5217 u22 22),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2092,(R Z7237 u64 64),Z2092,Z2092⟩,Z2815⟩,⟨⟨(R u45 Z631 45),Z3883,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5490 u22 22),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u45 Z2300 45),(R Z7433 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2964⟩⟩,⟨⟨⟨Z139,Z3304,Z139,Z139⟩,⟨Z992,(R Z4910 u78 78),Z992,Z992⟩,⟨Z1833,(R (R Z5808 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2522,(R Z7803 u95 95),Z2522,Z2522⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3503,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1142 u94 94),(R (R Z5097 u22 22) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1993,(R Z6688 u64 64),Z1993,Z1993⟩,(R u113 Z2712 113)⟩,⟨⟨Z489,Z3735,Z489,Z489⟩,⟨Z1307,Z5301,Z1307,Z1307⟩,⟨Z2178,(R Z7308 u16 16),Z2178,Z2178⟩,Z2841⟩,⟨⟨Z724,(R (R (R Z4179 u60 60) u78 78) u124 124),Z724,Z724⟩,⟨(R Z1491 u30 30),Z5639,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2326 109),(R (R Z7534 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3147 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u72 Z823 72),(R (R Z4457 u60 60) u124 124),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5740 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7661 u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3339,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1018,Z5006,Z1018,Z1018⟩,⟨Z1882,(R (R Z5854 u60 60) u124 124),Z1882,Z1882⟩,(R u113 Z2558 113)⟩,⟨⟨(R u72 Z386 72),Z3585,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z5156 u78 78),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2049,(R Z6847 u64 64),Z2049,Z2049⟩,Z2768⟩,⟨⟨(R u107 Z547 107),Z3800,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1348,Z5386,Z1348,Z1348⟩,⟨(R u43 Z2223 43),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3205,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,Z4596,Z921,Z921⟩,⟨Z1731,Z5766,Z1731,Z1731⟩,⟨Z2480,(R Z7758 u64 64),Z2480,Z2480⟩⟩,⟨⟨(R u65 Z226 65),Z3405,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1037,Z5046,Z1037,Z1037⟩,⟨(R u109 Z1931 109),(R Z6100 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2628⟩,⟨⟨(R u72 Z403 72),Z3633,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u87 Z1234 87),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2080,(R (R Z7141 u30 30) u94 94),Z2080,Z2080⟩,Z2784⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5436 u22 22),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u43 Z2244 43),(R Z7388 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2892⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u27 27),(R (R Z4709 u60 60) u124 124),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1780,Z5789,Z1780,Z1780⟩,⟨(R u113 Z2509 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3463,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u87 Z1083 87),(R Z5072 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1968,(R (R Z6578 u30 30) u94 94),Z1968,Z1968⟩,(R Z2676 u124 124)⟩,⟨⟨Z466,Z3684,Z466,Z466⟩,⟨(R Z1276 u27 27),(R (R Z5244 u60 60) u124 124),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2096,(R (R Z7261 u30 30) u94 94),Z2096,Z2096⟩,(R u87 Z2820 87)⟩,⟨⟨(R u109 Z659 109),(R (R Z3962 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 Z1442 91),(R (R (R Z5500 u22 22) u60 60) u124 124),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2311 45),(R Z7452 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2978⟩⟩,⟨⟨⟨Z155,(R Z3311 u124 124),Z155,Z155⟩,⟨Z996,(R (R (R Z4918 u60 60) u78 78) u124 124),Z996,Z996⟩,⟨Z1853,Z5818,Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z7822 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3519,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1146 u94 94),(R Z5117 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2000,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2000,Z2000⟩,(R u113 Z2719 113)⟩,⟨⟨Z501,Z3758,Z501,Z501⟩,⟨Z1315,Z5308,Z1315,Z1315⟩,⟨Z2201,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2201,Z2201⟩,Z2847⟩,⟨⟨(R Z749 u16 16),(R (R Z4241 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5644 u60 60) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),Z7557,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4514,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1671,(R (R Z5747 u60 60) u124 124),Z1671,Z1671⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7681 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3357,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1025,Z5014,Z1025,Z1025⟩,⟨Z1886,(R (R Z5861 u60 60) u124 124),Z1886,Z1886⟩,(R u49 Z2578 49)⟩,⟨⟨(R u72 Z391 72),Z3595,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z5161 u78 78),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2054,(R (R Z6852 u30 30) u94 94),Z2054,Z2054⟩,Z2772⟩,⟨⟨(R u107 Z556 107),Z3816,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1355 u94 94),(R (R Z5394 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2228 107),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2878⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3209 u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4624,Z927,Z927⟩,⟨Z1756,(R (R Z5771 u60 60) u124 124),Z1756,Z1756⟩,⟨Z2484,(R Z7765 u64 64),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z233 65),Z3432,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,(R (R Z5055 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1946,(R (R (R Z6259 u16 16) u30 30) u94 94),Z1946,Z1946⟩,Z2651⟩,⟨⟨(R u1 Z414 1),Z3641,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1238,(R Z5186 u78 78),Z1238,Z1238⟩,⟨(R u72 Z2084 72),(R Z7182 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2790⟩,⟨⟨Z615,Z3874,Z615,Z615⟩,⟨(R (R u91 Z1411 91) u95 95),(R Z5441 u22 22),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u43 Z2251 43),(R (R Z7394 u16 16) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3262 u95 95),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z970 91),(R (R Z4724 u60 60) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u43 Z1789 43),Z5796,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),(R (R Z7789 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3488,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1125,(R Z5084 u78 78),Z1125,Z1125⟩,⟨Z1981,(R (R Z6588 u30 30) u94 94),Z1981,Z1981⟩,(R Z2680 u124 124)⟩,⟨⟨Z472,Z3707,Z472,Z472⟩,⟨(R u91 Z1284 91),Z5266,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7272,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2827⟩,⟨⟨(R Z665 u78 78),(R (R Z4112 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1451,(R (R (R Z5507 u22 22) u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2316 109),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2990⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3316 u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1000,(R (R Z4934 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1862,Z5828,Z1862,Z1862⟩,(R u49 Z2530 49)⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3545,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u87 Z1178 87),(R Z5142 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,Z6781,Z2018,Z2018⟩,Z2731⟩,⟨⟨(R Z508 u78 78),Z3762,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1322,(R (R (R Z5324 u22 22) u60 60) u124 124),Z1322,Z1322⟩,⟨Z2205,(R (R (R Z7334 u16 16) u30 30) u94 94),Z2205,Z2205⟩,Z2856⟩,⟨⟨(R Z774 u95 95),Z4299,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1575,(R (R Z5651 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3181 u30 30) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4543 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R Z5751 u60 60) u124 124),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨Z2435,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3375,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,Z5024,Z1029,Z1029⟩,⟨Z1890,(R (R Z5866 u60 60) u124 124),Z1890,Z1890⟩,(R u113 Z2603 113)⟩,⟨⟨(R u72 Z395 72),Z3614,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5167 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2061,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2061,Z2061⟩,Z2776⟩,⟨⟨Z579,Z3825,Z579,Z579⟩,⟨(R Z1359 u94 94),(R (R Z5405 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2234 107),(R (R Z7374 u16 16) u95 95),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2884⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3232 u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R (R Z4681 u60 60) u124 124),Z931,Z931⟩,⟨Z1771,Z5778,Z1771,Z1771⟩,⟨(R u49 Z2491 49),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3451,Z247,Z247⟩,⟨(R Z1067 u22 22),(R Z5062 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1953,(R (R Z6457 u30 30) u94 94),Z1953,Z1953⟩,Z2660⟩,⟨⟨(R u65 Z440 65),Z3660,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1242,Z5197,Z1242,Z1242⟩,⟨(R u72 Z2088 72),(R (R Z7187 u16 16) u64 64),(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R Z2809 u23 23)⟩,⟨⟨(R u45 Z622 45),Z3879,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1425,(R (R (R Z5478 u22 22) u60 60) u124 124),Z1425,Z1425⟩,⟨(R u107 Z2273 107),Z7413,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3294,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z982 91),(R (R Z4728 u60 60) u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u107 Z1819 107),Z5803,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3496,Z300,Z300⟩,⟨Z1133,(R (R Z5093 u22 22) u78 78),Z1133,Z1133⟩,⟨Z1988,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1988,Z1988⟩,(R u49 Z2688 49)⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,⟨(R u91 Z1293 91),(R (R Z5289 u60 60) u124 124),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2155,(R Z7297 u16 16),Z2155,Z2155⟩,(R u87 Z2832 87)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4170 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1466,(R (R Z5614 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z7507,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3321,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1004,(R Z4958 u22 22),Z1004,Z1004⟩,⟨Z1867,(R (R Z5836 u60 60) u124 124),Z1867,Z1867⟩,(R u113 Z2550 113)⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3553,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u87 Z1186 87),(R Z5148 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,Z6794,Z2032,Z2032⟩,Z2748⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨(R Z1333 u30 30),Z5369,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2213 43),(R Z7339 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2865 u64 64)⟩,⟨⟨Z809,(R Z4318 u22 22),Z809,Z809⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5714 u60 60) u124 124),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2338 45),Z7648,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3141 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u72 Z820 72),(R (R (R Z4358 u22 22) u60 60) u124 124),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5735 u60 60) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z7656 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z177,Z3327,Z177,Z177⟩,⟨Z1009,(R (R Z4988 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1877,(R (R Z5847 u60 60) u124 124),Z1877,Z1877⟩,(R u113 Z2555 113)⟩,⟨⟨(R u72 Z383 72),Z3581,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z5153 u78 78),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2046,Z6824,Z2046,Z2046⟩,Z2762⟩,⟨⟨(R u43 Z530 43),Z3794,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1342,Z5377,Z1342,Z1342⟩,⟨(R u43 Z2219 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2871⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R (R Z4578 u60 60) u124 124),Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5761,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7739 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z3385,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1034,Z5043,Z1034,Z1034⟩,⟨(R u109 Z1924 109),Z5972,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u72 Z400 72),Z3619,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u87 Z1231 87),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2076,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2076,Z2076⟩,Z2781⟩,⟨⟨(R Z591 u16 16),Z3831,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1395 91),(R (R Z5416 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2241 107),(R Z7383 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2889⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3238,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4698 u60 60) u124 124),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1777,Z5785,Z1777,Z1777⟩,⟨(R u113 Z2506 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3458,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1076,(R Z5069 u78 78),Z1076,Z1076⟩,⟨Z1964,(R Z6568 u64 64),Z1964,Z1964⟩,Z2670⟩,⟨⟨Z459,Z3680,Z459,Z459⟩,⟨(R u72 Z1247 72),(R Z5218 u22 22),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u72 Z2093 72),(R (R Z7239 u30 30) u94 94),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u87 Z2817 87)⟩,⟨⟨(R u45 Z633 45),Z3884,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R (R Z5491 u22 22) u60 60) u124 124),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u45 Z2301 45),(R (R Z7435 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2965⟩⟩,⟨⟨⟨Z141,Z3305,Z141,Z141⟩,⟨Z993,(R Z4913 u78 78),Z993,Z993⟩,⟨Z1837,(R (R Z5811 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R Z7805 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3505,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R Z1143 u94 94),(R (R Z5098 u22 22) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1994,(R Z6709 u64 64),Z1994,Z1994⟩,(R u113 Z2713 113)⟩,⟨⟨Z495,Z3739,Z495,Z495⟩,⟨Z1309,Z5303,Z1309,Z1309⟩,⟨Z2180,(R Z7310 u16 16),Z2180,Z2180⟩,Z2843⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,(R (R Z5640 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u109 Z2327 109),(R (R Z7535 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3150 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),(R (R Z4458 u60 60) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1668,Z5743,Z1668,Z1668⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7666 u64 64) u95 95),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3351,Z182,Z182⟩,⟨Z1019,(R (R Z5009 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1883,Z5856,Z1883,Z1883⟩,Z2575⟩,⟨⟨(R u72 Z387 72),Z3586,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5157 u78 78),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2050,(R (R (R Z6848 u30 30) u94 94) u95 95),Z2050,Z2050⟩,Z2769⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z3810,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1349,(R (R Z5387 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u43 Z2224 43),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3206 u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R (R Z4609 u60 60) u124 124),Z922,Z922⟩,⟨Z1742,Z5768,Z1742,Z1742⟩,⟨Z2481,Z7759,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z227 65),Z3415,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1038,(R (R Z5048 u60 60) u124 124),Z1038,Z1038⟩,⟨Z1939,(R (R Z6198 u30 30) u94 94),Z1939,Z1939⟩,Z2634⟩,⟨⟨(R u72 Z404 72),Z3635,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5183 u78 78),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z2081,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2081,Z2081⟩,Z2785⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5438 u22 22),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u43 Z2246 43),(R Z7389 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3258,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z4711 u60 60) u124 124),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1781,Z5791,Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R (R Z7785 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3464,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1093,(R Z5079 u78 78),Z1093,Z1093⟩,⟨Z1970,(R (R Z6581 u30 30) u94 94),Z1970,Z1970⟩,Z2677⟩,⟨⟨Z469,Z3686,Z469,Z469⟩,⟨(R Z1278 u27 27),Z5258,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7262 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2821⟩,⟨⟨(R u109 Z660 109),(R (R Z4109 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 Z1444 91),(R (R (R Z5503 u22 22) u60 60) u124 124),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2312 45),(R (R Z7456 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2979⟩⟩,⟨⟨⟨Z156,(R Z3312 u124 124),Z156,Z156⟩,⟨Z997,(R Z4919 u78 78),Z997,Z997⟩,⟨Z1856,Z5819,Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R Z7826 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3521,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R Z1147 u94 94),(R (R (R Z5124 u60 60) u78 78) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2006,(R Z6774 u16 16),Z2006,Z2006⟩,(R u113 Z2720 113)⟩,⟨⟨Z505,Z3759,Z505,Z505⟩,⟨Z1316,Z5309,Z1316,Z1316⟩,⟨Z2202,(R (R Z7331 u16 16) u64 64),Z2202,Z2202⟩,Z2850⟩,⟨⟨Z750,(R (R Z4242 u60 60) u124 124),Z750,Z750⟩,⟨(R (R Z1516 u94 94) u95 95),Z5646,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),Z7592,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3163,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4516,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1672 u94 94) u95 95),Z5748,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7688 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3359,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1026,Z5015,Z1026,Z1026⟩,⟨Z1887,(R (R Z5863 u60 60) u124 124),Z1887,Z1887⟩,(R u49 Z2579 49)⟩,⟨⟨(R u72 Z392 72),Z3596,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z5162 u60 60) u78 78) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2055,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2055,Z2055⟩,Z2773⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z3817,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1356 u94 94),Z5399,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2229 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2879⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3210 u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R (R Z4640 u60 60) u124 124),Z928,Z928⟩,⟨Z1768,Z5772,Z1768,Z1768⟩,⟨Z2485,(R (R (R Z7770 u30 30) u94 94) u95 95),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z237 65),Z3433,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5056,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1947,Z6296,Z1947,Z1947⟩,(R Z2652 u60 60)⟩,⟨⟨Z429,Z3652,Z429,Z429⟩,⟨(R u72 Z1239 72),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u72 Z2085 72),(R Z7183 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2793⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z5442 u22 22),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u107 Z2269 107),Z7399,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3263 u95 95),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),(R (R Z4725 u60 60) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u43 Z1801 43),Z5797,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2514 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3489,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1127,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1127,Z1127⟩,⟨Z1982,(R (R Z6593 u30 30) u94 94),Z1982,Z1982⟩,Z2681⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,⟨Z1286,Z5273,Z1286,Z1286⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7276,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u87 Z2828 87)⟩,⟨⟨Z676,(R Z4122 u78 78),Z676,Z676⟩,⟨Z1453,(R (R Z5605 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2317 109),Z7479,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2991⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3317,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1001,Z4935,Z1001,Z1001⟩,⟨Z1863,(R (R Z5829 u60 60) u124 124),Z1863,Z1863⟩,(R u49 Z2531 49)⟩,⟨⟨(R u72 Z333 72),Z3546,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u87 Z1180 87),(R Z5143 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2020,Z6783,Z2020,Z2020⟩,Z2734⟩,⟨⟨Z509,Z3763,Z509,Z509⟩,⟨Z1323,Z5348,Z1323,Z1323⟩,⟨Z2206,(R (R Z7335 u16 16) u95 95),Z2206,Z2206⟩,Z2859⟩,⟨⟨(R Z775 u95 95),(R (R Z4301 u60 60) u124 124),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1576,Z5652,Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R Z7642 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3182 u30 30) u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4544 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1676 u95 95),Z5753,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨Z2446,(R (R (R Z7733 u30 30) u94 94) u95 95),Z2446,Z2446⟩⟩,⟨⟨(R u1 Z200 1),Z3378,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1030,(R (R Z5026 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u45 Z1892 45),(R (R Z5867 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u72 Z396 72),Z3615,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5168 u78 78),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2063,(R Z6981 u64 64),Z2063,Z2063⟩,Z2777⟩,⟨⟨(R Z586 u16 16),Z3826,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1388 91),Z5408,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2235 107),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3234 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R Z4682 u60 60) u124 124),Z932,Z932⟩,⟨Z1772,Z5779,Z1772,Z1772⟩,⟨(R u49 Z2492 49),(R (R Z7776 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z265,Z3452,Z265,Z265⟩,⟨(R Z1068 u23 23),(R Z5063 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1955,(R (R Z6460 u30 30) u94 94),Z1955,Z1955⟩,Z2661⟩,⟨⟨(R u65 Z443 65),Z3671,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u72 Z1243 72),(R (R Z5205 u60 60) u124 124),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2089,(R (R Z7193 u30 30) u94 94),Z2089,Z2089⟩,(R Z2810 u23 23)⟩,⟨⟨(R u45 Z625 45),Z3880,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1427,(R Z5483 u22 22),Z1427,Z1427⟩,⟨(R u107 Z2275 107),Z7424,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z2952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3298,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,Z4732,Z989,Z989⟩,⟨(R u107 Z1827 107),(R (R Z5804 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),(R (R Z7794 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z315,Z3498,Z315,Z315⟩,⟨Z1134,(R (R Z5094 u22 22) u78 78),Z1134,Z1134⟩,⟨Z1990,(R (R (R Z6599 u30 30) u64 64) u94 94),Z1990,Z1990⟩,(R u49 Z2694 49)⟩,⟨⟨Z483,Z3715,Z483,Z483⟩,⟨(R u91 Z1296 91),(R (R Z5295 u60 60) u124 124),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2175,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2175,Z2175⟩,(R u87 Z2833 87)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4172 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1477,(R (R Z5622 u60 60) u124 124),Z1477,Z1477⟩,⟨(R u109 Z2323 109),(R (R Z7522 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3322,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1005,(R Z4961 u22 22),Z1005,Z1005⟩,⟨Z1869,Z5839,Z1869,Z1869⟩,(R u113 Z2551 113)⟩,⟨⟨(R u87 Z346 87),Z3557,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1187 87),(R Z5149 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,Z6796,Z2038,Z2038⟩,Z2751⟩,⟨⟨(R u43 Z516 43),Z3769,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1335,(R (R Z5370 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u43 Z2214 43),(R Z7340 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2867⟩,⟨⟨Z810,(R Z4340 u22 22),Z810,Z810⟩,⟨(R (R Z1598 u23 23) u27 27),Z5715,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2339 45),(R Z7651 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 Z3121 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39096 ok39096)
