import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007675) (lf 1044957720908464176) (lf 57349)) (node (lf 972865490711134356) (lf 105564660326444) (lf 107763280150566) (lf 972865490711134356)) (node (lf 6863008549520194945170) (lf 136352327991320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002143725928598) (lf 1008905284254859310) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79791760605869320014209030) (lf 3195173) (lf 7674512142180183867400) (lf 79791760605869320014209030)) (node (lf 88255274414894044026257412) (lf 113262785462350) (lf 130857722298476) (lf 88255274414894044026257412)) (node (lf 1126002723126591642) (lf 123157785034780) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976446263456) (lf 900825490804768822) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 43433863667727) (lf 3424597) (lf 8781397853597086302220) (lf 43433863667727)) (node (lf 792726454291169416) (lf 7600815242275805528080) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443769540) (lf 927847086958428190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 136354475917390) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 878288798956634136) (lf 114359142055956) (lf 1204243)) (node (lf 61026049810471) (lf 954846689523630104) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465229) (lf 1008922876038512680) (lf 5436465229) (lf 5436465229)) (node (lf 7449976881) (lf 116008409301012) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 1335443) (lf 3187075) (lf 129756532932664) (lf 1335443)) (node (lf 10478164980977407000588) (lf 878304193596047406) (lf 114360618450986) (lf 10478164980977407000588)) (node (lf 11363716797751741530132) (lf 756691601501437980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 761931) (lf 136352328171566) (lf 761931) (lf 761931))) (node (node (lf 7379454317793767399558) (lf 3326251) (lf 8781397851398063046664) (lf 7379454317793767399558)) (node (lf 88859811084653856798556166) (lf 123158994116684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 139651667558428) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 136354475720758) (lf 1925351) (lf 1925351))) (node (node (lf 113810124955783) (lf 3309923) (lf 8707745985290935238668) (lf 113810124955783)) (node (lf 129205167038635) (lf 7379481334988652527632) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 139653010407454) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 9127485448) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509573) (lf 123158389784600) (lf 13154648132) (lf 46731190509573)) (node (lf 131403384971407) (lf 6420223625954293252120) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724066449) (lf 1008905284120641580) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577299093589848621104) (lf 14966587454) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 16375513171) (lf 13221568645)) (node (lf 999887088878043278) (lf 900818892459933748) (lf 11945836594) (lf 999887088878043278)) (node (lf 65425170178103) (lf 139649251344412) (lf 65425170178103) (lf 65425170178103)) (node (lf 2056415) (lf 7600878312461798129716) (lf 2056415) (lf 2056415))) (node (node (lf 7453250302387237781643) (lf 3227961) (lf 129751499767816) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 684626310076760080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 1144006674932367390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 139653010636858) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175837705) (lf 3391869) (lf 127552879132686) (lf 26939175837705)) (node (lf 59926672416805) (lf 7527109330774125920272) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301325) (lf 1116988376374165544) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 950356287794053132) (lf 7315693613) (lf 7315693613))) (node (node (lf 954862087250813060) (lf 13087801372) (lf 8781397866791225835556) (lf 954862087250813060)) (node (lf 3288702993) (lf 1008900884731887640) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 900825490133680172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 1071972720797663268) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 1062977070374420584) (lf 11208351879)) (node (lf 1008911880453079184) (lf 139651064447030) (lf 13153894462) (lf 1008911880453079184)) (node (lf 1405154423445291048) (lf 136351119163420) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305045) (lf 7527172400960118521908) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552835723) (lf 3375433) (lf 8781289767206029213708) (lf 112711552835723)) (node (lf 57728185999397) (lf 837748699420655632) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 6862999530218191224862) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 7600977402648716738632) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817679) (lf 837759150552727568) (lf 91269397528596) (lf 114909770817679)) (node (lf 1062946280693907596) (lf 1117005966949859344) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100948774286038799349235726) (lf 954868685393788968) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 1071979316256817164) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 107215269904414) (lf 114360215797796) (lf 1253401)) (node (lf 864788446912512144) (lf 864791194214252568) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 581655) (lf 1008919577772015660) (lf 581655) (lf 581655)) (node (lf 16712130743) (lf 1071979318001647654) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1106053) (lf 16846315707) (lf 11946057778) (lf 1106053)) (node (lf 2080612379) (lf 900827139401121836) (lf 130853024677926) (lf 2080612379)) (node (lf 8929061901273685835922) (lf 1008916277894905880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973286937) (lf 864791195690647598) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001325703) (lf 3326245) (lf 10738532360) (lf 92919001325703)) (node (lf 125906229469349) (lf 15033983168) (lf 1071986461069115454) (lf 125906229469349)) (node (lf 34638307647519) (lf 112163071557660) (lf 34638307647519) (lf 34638307647519)) (node (lf 876647) (lf 136352328237110) (lf 876647) (lf 876647))) (node (node (lf 81605370723245044522893318) (lf 3359063) (lf 8707655913298387664908) (lf 81605370723245044522893318)) (node (lf 1044931881915957384) (lf 1144006673992843280) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262142083443769480) (lf 7822320294045380313118) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 139653010849876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 810737553325326360) (lf 134150351650836) (lf 10403094675)) (node (lf 34637770711055) (lf 6198817661073102192664) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465169) (lf 139654621102120) (lf 5436465169) (lf 5436465169)) (node (lf 909393) (lf 950367283447365652) (lf 909393) (lf 909393)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 14161576004) (lf 1409359877)) (node (lf 1279072873654419468) (lf 954870335063883822) (lf 134151828045866) (lf 1279072873654419468)) (node (lf 134702322573461) (lf 136350045290524) (lf 134702322573461) (lf 134702322573461)) (node (lf 679963) (lf 1144026467215704110) (lf 679963) (lf 679963))) (node (node (lf 2885787659) (lf 3309873) (lf 8707655911099364409352) (lf 2885787659)) (node (lf 96218610196615) (lf 954876383787122766) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 136353669611548) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 927847088837476410) (lf 1990891) (lf 1990891))) (node (node (lf 7600770206283894702214) (lf 3342697) (lf 81373390077966) (lf 7600770206283894702214)) (node (lf 8633913991695816810658) (lf 1144009972527775760) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100344237589254090412032012) (lf 6862963506918730334248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 116007604043784) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 107212987154460) (lf 15973220462) (lf 99516071190675)) (node (lf 8781442908838841073806) (lf 7527028270378879615000) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 7379517379178834346028) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16846332147) (lf 1004393987374891044) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11074183301) (lf 3211535) (lf 127558314950718) (lf 11074183301)) (node (lf 106113677910169) (lf 123158390014004) (lf 114361155321906) (lf 106113677910169)) (node (lf 100617327796375) (lf 105564659351580) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 7527109350565335220276) (lf 1728667) (lf 1728667))) (node (node (lf 42333143932939) (lf 3506491) (lf 8781532959386884407304) (lf 42333143932939)) (node (lf 22542605918217) (lf 864774701002719248) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 864785697058684958) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 123158994092108) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389073414974177288) (lf 3383707) (lf 8781532962685419290638) (lf 10035389073414974177288)) (node (lf 97318390292645) (lf 927847086018904080) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 1116991674909098024) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 122604942196748) (lf 7315497005) (lf 7315497005))) (node (node (lf 3691192343) (lf 15033720860) (lf 8560081973902582349860) (lf 3691192343)) (node (lf 106114751783085) (lf 864786796167675928) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 123158188621868) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 116009617260582) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 5460866824533992112136) (lf 7305658333200028598407)) (node (lf 352291) (lf 927848738104918074) (lf 15972810814) (lf 352291)) (node (lf 1405154423310975000) (lf 123157382332444) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 778319) (lf 1117004869854134324) (lf 778319) (lf 778319))) (node (node (lf 112711552835717) (lf 3539273) (lf 81373255860236) (lf 112711552835717)) (node (lf 57727649128457) (lf 136349105750032) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 1008905283181117470) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 1008922878185996360) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697043081) (lf 918841536031588368) (lf 8781442893991406600212) (lf 114908697043081)) (node (lf 26941189349415) (lf 1144030863249014800) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858267791) (lf 7600959370658021179432) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452463) (lf 1004396184921784334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48932092846089) (lf 954852741804097566) (lf 134151425392676) (lf 48932092846089)) (node (lf 63225878470707) (lf 1008906382290108440) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777863) (lf 1117009267363840044) (lf 1777863) (lf 1777863)) (node (lf 17114783927) (lf 14966669354) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1597573) (lf 1711434936395595868) (lf 1071972721737187378) (lf 1597573)) (node (lf 3959644179) (lf 954857689941966892) (lf 8707908129171172032550) (lf 3959644179)) (node (lf 64325255864371) (lf 1144026465739309080) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368537) (lf 7822257252446690033710) (lf 14564368537) (lf 14564368537))) (node (node (lf 92919001391241) (lf 3260711) (lf 90169080578056) (lf 92919001391241)) (node (lf 6641602578041397330052) (lf 17047249088) (lf 9003074085033454960744) (lf 6641602578041397330052)) (node (lf 12953452704) (lf 17047224348) (lf 12953452704) (lf 12953452704)) (node (lf 876611) (lf 1008918478931460150) (lf 876611) (lf 876611))) (node (node (lf 113809185431687) (lf 3391835) (lf 9395748876) (lf 113809185431687)) (node (lf 90067113590792198824411146) (lf 6862963493724590800912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 1144026466141962270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899561) (lf 950340894362599432) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7748434236364146507923) (lf 105564056256536) (lf 11007164452) (lf 7748434236364146507923)) (node (lf 97318524510375) (lf 6715326495137909162008) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416017) (lf 7379481350381815316524) (lf 5436416017) (lf 5436416017)) (node (lf 7315726417) (lf 122606687879206) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 15571083368) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 139651064381486) (lf 11811668016) (lf 10551960982613777399822)) (node (lf 134152566751380) (lf 810740295393411100) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608356753915930) (lf 1117009267498057774) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403029131) (lf 3277107) (lf 74770951897096) (lf 10403029131)) (node (lf 100617059360903) (lf 123159530725460) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 17047683100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 139650863153210) (lf 1990819) (lf 1990819))) (node (node (lf 7600842271574514024582) (lf 3178869) (lf 90169483231246) (lf 7600842271574514024582)) (node (lf 1417261) (lf 7527082309176361648144) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7822194198753371848744) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 1062965519663857672) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235077) (lf 107213926793244) (lf 1062977066146562152) (lf 117108257235077)) (node (lf 1450033) (lf 1116985076765491224) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 1144014372453400620) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 122606552809508) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1006706695) (lf 3408145) (lf 134155384815678) (lf 1006706695)) (node (lf 123708011454623) (lf 837769597188259894) (lf 134152364916786) (lf 123708011454623)) (node (lf 135252212596886) (lf 954857684640038940) (lf 135252212596886) (lf 135252212596886)) (node (lf 9224371956932425629850) (lf 1116994974249336884) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42333143965709) (lf 3350935) (lf 8781713103371979554824) (lf 42333143965709)) (node (lf 57727649128487) (lf 7822104113566684741648) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 1116987276191432734) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 136353267843150) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 878285499884830736) (lf 10738630676) (lf 79724190736521)) (node (lf 130303739125925) (lf 7527172381168909221904) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 1116992774420742184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307833233580) (lf 122604942245900) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268893319) (lf 774708756708950046) (lf 7674647265562168016932) (lf 10268893319)) (node (lf 106114751783057) (lf 6862999526919656341528) (lf 106114751783057) (lf 106114751783057)) (node (lf 9003002018649834406036) (lf 1008916279237083180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150688575524852891828) (lf 122606687076390) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 8781280757807751200776) (lf 22541666230281)) (node (lf 1400995) (lf 123158390063162) (lf 129755526299716) (lf 1400995)) (node (lf 11585104751532957843482) (lf 918834384642424860) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2089183) (lf 1117009267900710964) (lf 2089183) (lf 2089183))) (node (node (lf 918828891648401546) (lf 3457357) (lf 8707529812508821061644) (lf 918828891648401546)) (node (lf 128104447402149) (lf 864777999537651728) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 1008906382692761630) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7822347340931912024140) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773257) (lf 123154966536208) (lf 801722101693562900) (lf 97317584773257)) (node (lf 34637904994343) (lf 711652306021744664) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 1144024267789762600) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983726) (lf 14966439950) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10330573028832560988168) (lf 136352529367070) (lf 792724797640802342) (lf 10330573028832560988168)) (node (lf 92487031319405306755432466) (lf 1008908581313396760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023635) (lf 139654621134892) (lf 2023635) (lf 2023635)) (node (lf 136905641238745) (lf 1062972119015325738) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1597575) (lf 140204511707358) (lf 14965784632) (lf 1597575)) (node (lf 12550627475) (lf 810743601377476654) (lf 801734196321468458) (lf 12550627475)) (node (lf 31339638464533) (lf 1144030863785885720) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 918839888777412654) (lf 16711885001) (lf 16711885001))) (node (node (lf 6198790635083801870468) (lf 3195179) (lf 747672308692598792) (lf 6198790635083801870468)) (node (lf 8412526040113556504708) (lf 139651400097864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953452704) (lf 139651399090204) (lf 12953452704) (lf 12953452704)) (node (lf 1925349) (lf 1144027567264219190) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911371) (lf 3318163) (lf 129751768203276) (lf 96217938911371)) (node (lf 102816082665643) (lf 1116987275251908624) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 1008922875367424030) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129425576) (lf 1004399483054063624) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46732801122323) (lf 927848735823216664) (lf 11946688562) (lf 46732801122323)) (node (lf 131403519221927) (lf 1008893188150378520) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573321) (lf 1116988376642601004) (lf 123709085573321) (lf 123709085573321)) (node (lf 860241) (lf 1310803) (lf 860241) (lf 860241)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 15839518828) (lf 4630814725)) (node (lf 88521357615247) (lf 105565196288035) (lf 129754184122416) (lf 88521357615247)) (node (lf 1499191) (lf 918826688060915740) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 139654621151278) (lf 2056413) (lf 2056413))) (node (node (lf 11476787339) (lf 3408183) (lf 9127313416) (lf 11476787339)) (node (lf 6715398561535624495238) (lf 16644833443) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377215173) (lf 6715371534432717832222) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1008922877246472250) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898509) (lf 3449251) (lf 9529917454) (lf 44531361898509)) (node (lf 24741897609229) (lf 864791193677381648) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 864786797241417768) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 1004380791624548364) (lf 15772246187) (lf 15772246187))) (node (node (lf 954846693886673028) (lf 100066497314844) (lf 747687701855387684) (lf 954846693886673028)) (node (lf 3288719401) (lf 6715389545532692463640) (lf 3288719401) (lf 3288719401)) (node (lf 1990867) (lf 7822257251347178405932) (lf 1990867) (lf 1990867)) (node (lf 7852433461) (lf 116009483092004) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 1062965524495695952) (lf 10134560903)) (node (lf 123708011454609) (lf 954863187500105782) (lf 15570108472) (lf 123708011454609)) (node (lf 31339772813353) (lf 810743593928343580) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820701) (lf 954868686199095348) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 6567680478356856487948) (lf 81000833945388945089052676)) (node (lf 31339370061861) (lf 756683904920027152) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 1008901984646184990) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 139652205379668) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417992841) (lf 878296495001272336) (lf 738671706910261268) (lf 88520417992841)) (node (lf 130304007577741) (lf 1144024266179149840) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028331806735) (lf 1116994973444030504) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307430383788) (lf 1044951121422778380) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10671546503) (lf 819744752982736926) (lf 1044925280483213348) (lf 10671546503)) (node (lf 106114751733905) (lf 7600869289869380583448) (lf 106114751733905) (lf 106114751733905)) (node (lf 974937) (lf 1008918478260371500) (lf 974937) (lf 974937)) (node (lf 1684411689229664310) (lf 1044957720237375526) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 79790579942186610048679940) (lf 3473695) (lf 7231763262812585050120) (lf 79790579942186610048679940)) (node (lf 88253503491431971867082756) (lf 109964250579016) (lf 130855843250256) (lf 88253503491431971867082756)) (node (lf 137451504287914) (lf 139650190983196) (lf 137451504287914) (lf 137451504287914)) (node (lf 1013431976714764496) (lf 864793395250806838) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 17043571204103) (lf 3457359) (lf 1062937482385784844) (lf 17043571204103)) (node (lf 97318121808009) (lf 6420223621556246741008) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668971721) (lf 1008908581716049950) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 139654621397068) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674566190327676371080) (lf 139647640952848) (lf 936830091722686484) (lf 7674566190327676371080)) (node (lf 61027123601455) (lf 819738698689249304) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125265038) (lf 1144026466813050920) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372022478413690945710) (lf 1044957718626762766) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954912905) (lf 107215269986344) (lf 11140530214) (lf 88520954912905)) (node (lf 102816485367955) (lf 918839887301017624) (lf 102816485367955) (lf 102816485367955)) (node (lf 1826967) (lf 7379508373079091216430) (lf 1826967) (lf 1826967)) (node (lf 1121531563521933528) (lf 14161412144) (lf 1121531563521933528) (lf 1121531563521933528)))))) (node (node (node (node (node (lf 90119) (lf 17114816755) (lf 1062965522348212272) (lf 90119)) (node (lf 972861642219094152) (lf 105564659540012) (lf 114360350015526) (lf 972861642219094152)) (node (lf 8929061901273753084066) (lf 139650862874648) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777753) (lf 1116991675311751214) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869320014209028) (lf 3227941) (lf 8707529810309797806088) (lf 79791760605869320014209028)) (node (lf 99517413531813) (lf 116561118781524) (lf 134156257230956) (lf 99517413531813)) (node (lf 34638576148527) (lf 136351924568092) (lf 34638576148527) (lf 34638576148527)) (node (lf 843877) (lf 918839889314283574) (lf 843877) (lf 843877))) (node (node (lf 81604190059559036492267526) (lf 3473749) (lf 93467883945996) (lf 81604190059559036492267526)) (node (lf 1044931881915957412) (lf 7822176171160722800656) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7969930299079227113608) (lf 123158188507166) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258185) (lf 139653010800718) (lf 7047258185) (lf 7047258185))) (node (node (lf 3422724115) (lf 774708756306296856) (lf 127553281785876) (lf 3422724115)) (node (lf 34637770743823) (lf 123155503087640) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 1117009267095404584) (lf 44535523155985) (lf 44535523155985)) (node (lf 909417) (lf 14161182740) (lf 909417) (lf 909417)))) (node (node (node (lf 1597587) (lf 3195139) (lf 130856044576824) (lf 1597587)) (node (lf 1279072873654468628) (lf 107215270035502) (lf 127554758180906) (lf 1279072873654468628)) (node (lf 11363716797751741415444) (lf 774706000279355420) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1007709) (lf 139650863054894) (lf 1007709) (lf 1007709))) (node (node (lf 7379454317793767399556) (lf 3506477) (lf 93467615510536) (lf 7379454317793767399556)) (node (lf 88859811120682653817520134) (lf 136353133649996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 954876376337989660) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 139653010604086) (lf 1990887) (lf 1990887))) (node (node (lf 113811198697607) (lf 3342691) (lf 8707800028486463782924) (lf 113811198697607)) (node (lf 102816082649227) (lf 7527055287578597376016) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928820162573) (lf 139654621020190) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 14161084424) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 136352529317912) (lf 13959954512) (lf 46732801187861)) (node (lf 131403384938639) (lf 6715371531134182948888) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556881) (lf 1144013272941756460) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852679219) (lf 122609506451536) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 16376291444) (lf 10000375941)) (node (lf 999887088878010510) (lf 927848737702264884) (lf 936846584397103154) (lf 999887088878010510)) (node (lf 34638307680295) (lf 783720896249823260) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826971) (lf 1116992775226048564) (lf 1826971) (lf 1826971))) (node (node (lf 1155085) (lf 3277113) (lf 130851011411976) (lf 1155085)) (node (lf 1384489) (lf 6198790635077291409424) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 6420241643651337650206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 136352865189960) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3416479) (lf 129751902421006) (lf 44531361882121)) (node (lf 59926672416781) (lf 1008908580776525840) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 1144009974138388520) (lf 130306155323533) (lf 130306155323533)) (node (lf 893005) (lf 1004399483322499084) (lf 893005) (lf 893005))) (node (node (lf 1237015) (lf 112163272884252) (lf 93469494558756) (lf 1237015)) (node (lf 3288670225) (lf 1116987275788779544) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 918839888643194924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205973) (lf 1004396186532397094) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 1071984269629177960) (lf 13355835527)) (node (lf 1008911880453030032) (lf 105565599850554) (lf 13959299134) (lf 1008911880453030032)) (node (lf 1405154423445291032) (lf 139649654046748) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101305037) (lf 1117002670830846004) (lf 15101305037) (lf 15101305037))) (node (node (lf 95117487743109) (lf 3408201) (lf 6124985642184786214924) (lf 95117487743109)) (node (lf 57727112224777) (lf 105562780172304) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 864790095105261598) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 7822338331533634011208) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559503) (lf 878304191582781456) (lf 93468420816916) (lf 114910844559503)) (node (lf 1062944631225090188) (lf 1144027564714082320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 123158188589096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 1099000914021089292) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13745439023113) (lf 900827138461597726) (lf 127554355527716) (lf 13745439023113)) (node (lf 864788446778294416) (lf 7379517368183718068248) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 103367511432038938879508502) (lf 1117005968828907564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 1004399485335765034) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 14161428530) (lf 1138821)) (node (lf 3959660571) (lf 918841537910636588) (lf 134151559610406) (lf 3959660571)) (node (lf 1482805) (lf 1117002668951797784) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 1116992774823395374) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187370119) (lf 3162407) (lf 936836692550746120) (lf 110511187370119)) (node (lf 99517413499013) (lf 16644571299) (lf 8707800059272789360708) (lf 99517413499013)) (node (lf 1432179320012849198) (lf 116561118134300) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 942183) (lf 139650863120438) (lf 942183) (lf 942183))) (node (node (lf 96216999387275) (lf 3408215) (lf 97865930522636) (lf 96216999387275)) (node (lf 1044931881915941000) (lf 6420241635954756255760) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443753096) (lf 1117002669354450974) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915945) (lf 139654621462612) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013707411) (lf 819744752580083736) (lf 8560226080294565445652) (lf 12013707411)) (node (lf 61027123585063) (lf 6346391613663047041048) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436448841) (lf 6641611587432091074604) (lf 5436448841) (lf 5436448841)) (node (lf 909361) (lf 950373880517230612) (lf 909361) (lf 909361)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 14161674320) (lf 2483101701)) (node (lf 1302559) (lf 123156980588590) (lf 8781695107665167712298) (lf 1302559)) (node (lf 134702322458773) (lf 139648580173852) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 1117005968963125294) (lf 1007691) (lf 1007691))) (node (node (lf 2885804043) (lf 3162419) (lf 8781442887394336833544) (lf 2885804043)) (node (lf 127005338443943) (lf 123159128334414) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 139652204494876) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 954868686601748538) (lf 1925315) (lf 1925315))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 8707529813608332689422) (lf 7600842263877932630150)) (node (lf 8633859947400709554314) (lf 6862999522521609830416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 864785697729773608) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 122604673810440) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235091) (lf 92369915805724) (lf 16375873652) (lf 117108257235091)) (node (lf 1071953480082866318) (lf 7600815246673852039192) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1008921229322190992) (lf 7822239236948668891180) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443662515) (lf 1004399484933111844) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221666949) (lf 3244303) (lf 129756532932670) (lf 13221666949)) (node (lf 123705863954585) (lf 136351522775092) (lf 127555295051826) (lf 123705863954585)) (node (lf 135801968418983) (lf 900814488306286620) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 7600896326860307644468) (lf 2056395) (lf 2056395))) (node (node (lf 42334217674763) (lf 3162431) (lf 8781587002582412951560) (lf 42334217674763)) (node (lf 57727112241189) (lf 7379382255796850196496) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 7379472335485979164702) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 136353133625420) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605750796) (lf 89619861889040) (lf 8781587005880947834894) (lf 10035389090457605750796)) (node (lf 97318390292621) (lf 123158188392464) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1144013272673321000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 14161117196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691241495) (lf 15033983004) (lf 801730897383931940) (lf 3691241495)) (node (lf 97318524526737) (lf 7379481339386699038744) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704470204565) (lf 136352328155180) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 122606687027238) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1122313) (lf 3391773) (lf 76974940848136) (lf 1122313)) (node (lf 417827) (lf 954865386523361338) (lf 16375513150) (lf 417827)) (node (lf 1531963) (lf 136351521865756) (lf 1531963) (lf 1531963)) (node (lf 778271) (lf 1008919578308886580) (lf 778271) (lf 778271))) (node (node (lf 774698310208405636) (lf 3244363) (lf 7231790286609372577804) (lf 774698310208405636)) (node (lf 57728185999369) (lf 139647640633360) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 1116991674238009374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 1117009269242888264) (lf 7449927719) (lf 7449927719))) (node (node (lf 97317584773261) (lf 927848735286345744) (lf 9002803822876323872788) (lf 97317584773261)) (node (lf 34637904994347) (lf 136354475409424) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967695) (lf 7822320299542938452008) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407143362735) (lf 1004399483456716814) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10330428896601853558792) (lf 954870333990141982) (lf 8781587017975575740452) (lf 10330428896601853558792)) (node (lf 92484965266054652776169490) (lf 1116992773347000344) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2023641) (lf 1144030865128063020) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 122606955511850) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1138823) (lf 140204578889967) (lf 679992) (lf 1138823)) (node (lf 10671579283) (lf 954870334929666092) (lf 8781695105466144456742) (lf 10671579283)) (node (lf 29140480991253) (lf 1117005967486730264) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 1008908582789791790) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187435657) (lf 3309863) (lf 8560027915313891016712) (lf 110511187435657)) (node (lf 8412526040113757855906) (lf 954873083104755784) (lf 9003083092232709718120) (lf 8412526040113757855906)) (node (lf 1581232) (lf 954873077803057180) (lf 1581232) (lf 1581232)) (node (lf 942147) (lf 1117004869988352054) (lf 942147) (lf 942147))) (node (node (lf 96217938927759) (lf 3440987) (lf 107761535320076) (lf 96217938927759)) (node (lf 90068884478223274941366282) (lf 864785696119160848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893214411) (lf 7822347315643144585246) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 116009215262728) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1220629) (lf 107215269855256) (lf 11141382182) (lf 1220629)) (node (lf 97318524510351) (lf 7379409281792660979736) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858317001) (lf 7527055302971760164908) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315726385) (lf 122606956314666) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 15838576723) (lf 4630618117)) (node (lf 10551960982613777367054) (lf 819754099167117364) (lf 107763951239216) (lf 10551960982613777367054)) (node (lf 1098977826827436180) (lf 819747494782369820) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827037) (lf 1144030865262280750) (lf 1827037) (lf 1827037))) (node (node (lf 11476770955) (lf 3309875) (lf 1044909887320424456) (lf 11476770955)) (node (lf 127005875364007) (lf 123159530987604) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 6346436652957855711262) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 1008916280176607290) (lf 1597603) (lf 1597603))) (node (node (lf 1187857) (lf 3195253) (lf 91268994875406) (lf 1187857)) (node (lf 26941055131685) (lf 1008905282241593360) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 1008900885805629480) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 1062972116733624328) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136316053) (lf 107214061027356) (lf 1099008062188847212) (lf 117110136316053)) (node (lf 26941189365777) (lf 1144006674529714200) (lf 26941189365777) (lf 26941189365777)) (node (lf 679955) (lf 864793394579718188) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 11006533668) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617319431) (lf 3440913) (lf 950373883738456132) (lf 2617319431)) (node (lf 106113677861009) (lf 105565331415094) (lf 507960) (lf 106113677861009)) (node (lf 1107986125593821334) (lf 123156845395996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 900825490670551092) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3547567) (lf 720654015100207116) (lf 42334217707533)) (node (lf 31338833174537) (lf 1008889889078575120) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 1144008873955655710) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 139651802726478) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992845) (lf 107212047613968) (lf 1062937482922655764) (lf 88520417992845)) (node (lf 130303739125901) (lf 7600959357463881646096) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1144014372184965160) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 950367282910494732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282175639) (lf 878296495940796446) (lf 9002812838871671652388) (lf 12282175639)) (node (lf 106114751766697) (lf 864790094702608408) (lf 106114751766697) (lf 106114751766697)) (node (lf 9002984002601856041108) (lf 1117002670293975084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 950373881725190182) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 5460875831733246869512) (lf 40133852274697)) (node (lf 1466531) (lf 136352529596474) (lf 130855037943876) (lf 1466531)) (node (lf 102816351084699) (lf 954863182198259740) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826975) (lf 136354475704372) (lf 1826975) (lf 1826975))) (node (node (lf 918828891447050372) (lf 3359055) (lf 9002677717688710758412) (lf 918828891447050372)) (node (lf 97318121824393) (lf 1116979578670399504) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 1116992773749653534) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1008922878454431820) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817673) (lf 123158389719056) (lf 7674647256766074994708) (lf 114909770817673)) (node (lf 26941189316623) (lf 756688302966538264) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 7822338313941447966760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1076488969238724782) (lf 116008006696974) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10330573028832560971784) (lf 139651064250398) (lf 96768163708966) (lf 10330573028832560971784)) (node (lf 102816619602099) (lf 1116994972370288664) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728663) (lf 6715425586424339398702) (lf 1728663) (lf 1728663)) (node (lf 1121531563521933528) (lf 1071979318270083114) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1204363) (lf 140204243271902) (lf 116011630624824) (lf 1204363)) (node (lf 12550627467) (lf 878300895061114926) (lf 11408965674) (lf 12550627467)) (node (lf 64325255864357) (lf 136354475474968) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564270233) (lf 927847088032170030) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379382255801213173892) (lf 3244331) (lf 91268592222216) (lf 7379382255801213173892)) (node (lf 30239724216359) (lf 927853686511222860) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953452704) (lf 954875276826345500) (lf 12953452704) (lf 12953452704)) (node (lf 1990885) (lf 1008922876978036790) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955787) (lf 3514795) (lf 130851279847436) (lf 113810124955787)) (node (lf 96218878664843) (lf 1144008873016131600) (lf 96218878664843) (lf 96218878664843)) (node (lf 1679437) (lf 1117009266424315934) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 950357387037261832) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004497941) (lf 954852741401444376) (lf 1310776) (lf 29139004497941)) (node (lf 131403519221903) (lf 1116979579207270424) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858284177) (lf 1144009974406823980) (lf 114912858284177) (lf 114912858284177)) (node (lf 860209) (lf 1728672) (lf 860209) (lf 860209)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 15972810835) (lf 9463472261)) (node (lf 88521357582479) (lf 105565197197364) (lf 130853695766576) (lf 88521357582479)) (node (lf 34638441930803) (lf 927833887449874460) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810587) (lf 6863008549512073887796) (lf 1810587) (lf 1810587))) (node (node (lf 13624270987) (lf 3424567) (lf 107761266884616) (lf 13624270987)) (node (lf 8486322024707362447522) (lf 16644833475) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377247941) (lf 7379454321087469649950) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 1117009268303364154) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854089) (lf 3187075) (lf 9529966606) (lf 26939175854089)) (node (lf 59926403964965) (lf 1116992772810129424) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 7379481348182792060968) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1004384090159480844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087250813074) (lf 102265520603164) (lf 91270471270436) (lf 954862087250813074)) (node (lf 3288719377) (lf 6862963498122637312024) (lf 3288719377) (lf 3288719377)) (node (lf 1728659) (lf 1008908582655574060) (lf 1728659) (lf 1728659)) (node (lf 13724904574675183108148) (lf 122606552858660) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208302727) (lf 3391763) (lf 1071972723750453328) (lf 11208302727)) (node (lf 864779649745617040) (lf 123157517459510) (lf 15838576696) (lf 864779649745617040)) (node (lf 31339772813337) (lf 927837185984806940) (lf 31339772813337) (lf 31339772813337)) (node (lf 761933) (lf 123158188687412) (lf 761933) (lf 761933))) (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 78074720927756) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 774698303697944592) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 1116988375703076894) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 16644833472) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015049) (lf 878297594512916496) (lf 7674584206371291693076) (lf 97316511015049)) (node (lf 130303739076749) (lf 7600977371862391160848) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 1144016571208253480) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1044957718492545036) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 837759151492251678) (lf 1098968476816965668) (lf 12282224791)) (node (lf 864788446912544936) (lf 1008905282778464280) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 729111) (lf 1117004869317263404) (lf 729111) (lf 729111)) (node (lf 16712130803) (lf 1062965521677123622) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 79791760533807327459983364) (lf 3490079) (lf 9002650693891923230728) (lf 79791760533807327459983364)) (node (lf 88255274414894044227608610) (lf 112163072270412) (lf 129757942218856) (lf 88255274414894044227608610)) (node (lf 137451504287898) (lf 105565598990364) (lf 137451504287898) (lf 137451504287898)) (node (lf 8302034753247350751392) (lf 7822257256844736544822) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 25840603766799) (lf 3539279) (lf 1071944681640542220) (lf 25840603766799)) (node (lf 128104984289445) (lf 864783497095872528) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013001) (lf 1116994972772941854) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 1008922878588649550) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638247921714299016) (lf 139651064135696) (lf 1098959680723943444) (lf 7674638247921714299016)) (node (lf 61026184060943) (lf 837753097467166744) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092016033906830) (lf 1008919577503580200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976937) (lf 1062972117136277518) (lf 7449976937) (lf 7449976937))) (node (node (lf 119307817394313) (lf 123156577935400) (lf 91263626313766) (lf 119307817394313)) (node (lf 133603213615283) (lf 927847086555775000) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023623) (lf 7527082325669036064814) (lf 2023623) (lf 2023623)) (node (lf 136905708339416) (lf 14966718512) (lf 136905708339416) (lf 136905708339416)))))) (node (node (node (node (node (lf 155655) (lf 17114816747) (lf 1071979318672736304) (lf 155655)) (node (lf 972865490711134344) (lf 107215270019116) (lf 127554489745446) (lf 972865490711134344)) (node (lf 8929043885775664726162) (lf 7600959361861928157208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385289) (lf 1144013273075974190) (lf 5973385289) (lf 5973385289))) (node (node (lf 84122371432583) (lf 3260709) (lf 8781316786604770230280) (lf 84122371432583)) (node (lf 95119098552453) (lf 116561320345684) (lf 134156391448686) (lf 95119098552453)) (node (lf 34638576148511) (lf 139650459451420) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 927847088569040950) (lf 876645) (lf 876645))) (node (node (lf 81605370651179753903570950) (lf 3490133) (lf 96766418878476) (lf 81605370651179753903570950)) (node (lf 8560081976655523119240) (lf 1008898685171728400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 136352328040478) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 139654621413454) (lf 7047028777) (lf 7047028777))) (node (node (lf 82814444134824463330082835) (lf 878296495538143256) (lf 129752305074196) (lf 82814444134824463330082835)) (node (lf 61027123585067) (lf 136349642620952) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436465225) (lf 136354475606056) (lf 5436465225) (lf 5436465225)) (node (lf 7449944145) (lf 9932890132) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 1728574) (lf 7158066364012550996100)) (node (lf 1279072873654468620) (lf 900827139535339566) (lf 129753781469226) (lf 1279072873654468620)) (node (lf 99517816152213) (lf 954849988058529820) (lf 99517816152213) (lf 99517816152213)) (node (lf 761883) (lf 7822338317239982850094) (lf 761883) (lf 761883))) (node (node (lf 1138699) (lf 3178801) (lf 96766150443016) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 139651668533324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 136353266909212) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 139654621216822) (lf 1892547) (lf 1892547))) (node (node (lf 113811198828687) (lf 3211625) (lf 8781695091172493295628) (lf 113811198828687)) (node (lf 129205167055019) (lf 1008901983706660880) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551661581) (lf 6641602578033813061672) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 9127583752) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980840614172431630340) (lf 139651064201240) (lf 15570567272) (lf 83418980840614172431630340)) (node (lf 792729753094504590) (lf 864783497632743448) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085524113) (lf 6863008545114027376684) (lf 123709085524113) (lf 123709085524113)) (node (lf 8255365235) (lf 130856850292846) (lf 8255365235) (lf 8255365235)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 16376389748) (lf 11074117765)) (node (lf 999886538786652302) (lf 954862087988478004) (lf 1098976173398360114) (lf 999886538786652302)) (node (lf 93696104730989123407855638) (lf 819749693805658140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 864793395116589108) (lf 1728715) (lf 1728715))) (node (node (lf 15944059559947) (lf 3359035) (lf 134149546344456) (lf 15944059559947)) (node (lf 26940786663461) (lf 6420151563962208682000) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 6641602572536254922782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 139651400073288) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398541) (lf 3441021) (lf 130851414065166) (lf 44533509398541)) (node (lf 59926403915789) (lf 1116994971833417744) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 7379508369780556333096) (lf 121509793800333) (lf 121509793800333)) (node (lf 892973) (lf 950357387305697292) (lf 892973) (lf 892973))) (node (node (lf 1677910035) (lf 113262784528412) (lf 792723698129174564) (lf 1677910035)) (node (lf 11215841098488869093392) (lf 1144008873553002520) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 927847087897952300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 1004399485067329574) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 1071986468652433516) (lf 11208417415)) (node (lf 303139) (lf 107215270133818) (lf 15570108478) (lf 303139)) (node (lf 11511025036863824265240) (lf 105565196288028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832804045) (lf 7822338320538517733428) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787525) (lf 3424585) (lf 6567707499954620760076) (lf 112709673787525)) (node (lf 31339370061833) (lf 927820693310242832) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 7527082316872943042590) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986815079) (lf 1008918480139419720) (lf 7986815079) (lf 7986815079))) (node (node (lf 88520417976457) (lf 105564056190992) (lf 96766955749396) (lf 88520417976457)) (node (lf 1062946280693858444) (lf 1008922874427899920) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644900102929432590) (lf 136352328122408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 950340894765252622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301641) (lf 918841536971112478) (lf 129753378816036) (lf 31337759301641)) (node (lf 1466419) (lf 7527091320773662916632) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 1144027566593130540) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 122606955462698) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204357) (lf 1144052310303654074) (lf 950373882530496562) (lf 1204357)) (node (lf 2080595987) (lf 927836092177694764) (lf 8781532975879558823974) (lf 2080595987)) (node (lf 31339638579237) (lf 1144024266716020760) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368585) (lf 1144014372587618350) (lf 14564368585) (lf 14564368585))) (node (node (lf 84122371432581) (lf 3211559) (lf 1062937482117349384) (lf 84122371432581)) (node (lf 125906229502117) (lf 16644595904) (lf 8781713136357328388164) (lf 125906229502117)) (node (lf 1432179320012849182) (lf 15033958428) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 843843) (lf 7527172402059630149686) (lf 843843) (lf 843843))) (node (node (lf 113809185431691) (lf 3424599) (lf 9395699724) (lf 113809185431691)) (node (lf 1400875) (lf 6641602564839673528336) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1144024267118673950) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 17047683296) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013723795) (lf 837759151089598488) (lf 8707800032884510294036) (lf 12013723795)) (node (lf 61026049777679) (lf 6420178589958019465240) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 6862972516317008347180) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449747505) (lf 1044951121959649300) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 14966980688) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 123158389964846) (lf 11811618864) (lf 10551960965571011592206)) (node (lf 99517749035156) (lf 774711497837576220) (lf 99517749035156) (lf 99517749035156)) (node (lf 614427) (lf 1144027566727348270) (lf 614427) (lf 614427))) (node (node (lf 5033517067) (lf 3195187) (lf 97865662087176) (lf 5033517067)) (node (lf 100616656707719) (lf 136353267867726) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 16644833308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 123158188736570) (lf 1925283) (lf 1925283))) (node (node (lf 7600842271574581174410) (lf 3441009) (lf 8781316789903305113614) (lf 7600842271574581174410)) (node (lf 8633913990596238000266) (lf 864790094165737488) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947084) (lf 7379472340983537303592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 950367282642059272) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 107213658325020) (lf 1062957274937262148) (lf 117110136283283)) (node (lf 1071953480082833550) (lf 7822176175558769311768) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1008921229322158224) (lf 1008906383632285740) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846348531) (lf 950357388916310052) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13221798021) (lf 3293455) (lf 129757338239038) (lf 13221798021)) (node (lf 106113677910161) (lf 136352529547316) (lf 129754318340146) (lf 106113677910161)) (node (lf 100617260679318) (lf 918828887084204060) (lf 100617260679318) (lf 100617260679318)) (node (lf 1663131) (lf 7822257255745224917044) (lf 1663131) (lf 1663131))) (node (node (lf 15944059559941) (lf 3244351) (lf 8707908112678497615880) (lf 15944059559941)) (node (lf 31339370061863) (lf 7526956208386795044880) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 7822194193255813709854) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 139651668508748) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 113262784528419) (lf 8707908115977032499214) (lf 10035389090457605750792)) (node (lf 130304007577771) (lf 136352327925776) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 864791195287994408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 14966423564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893331) (lf 16644595740) (lf 97867541135396) (lf 10268893331)) (node (lf 106114751783081) (lf 1116988375300423704) (lf 106114751783081) (lf 106114751783081)) (node (lf 9003002018649834406084) (lf 139650863038508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117027414004498612) (lf 14161330214) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 40133852209159) (lf 3440925) (lf 8559919828922833928200) (lf 40133852209159)) (node (lf 1351843) (lf 954870335869190202) (lf 114362363281476) (lf 1351843)) (node (lf 34638576115755) (lf 139650056749084) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 1117005969365778484) (lf 1843423) (lf 1843423))) (node (node (lf 918813498284261508) (lf 3375437) (lf 7674512144379207122956) (lf 918813498284261508)) (node (lf 97318121824421) (lf 6346391609265000529936) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 1144013272002232350) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1144030867007111240) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817677) (lf 954852740864573456) (lf 801722101290909716) (lf 114909770817677)) (node (lf 26941189349391) (lf 139653010292752) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 1008916278968647720) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 122605076414478) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330573011789929414664) (lf 123156242350110) (lf 8781695104366632828964) (lf 10330573011789929414664)) (node (lf 92487031319406406334308386) (lf 1144014371111223320) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1777815) (lf 136354475638828) (lf 1777815) (lf 1777815)) (node (lf 9372063017957968363702) (lf 1004417077522071594) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1204359) (lf 1148555360443678942) (lf 1728568) (lf 1204359)) (node (lf 10671579275) (lf 123156846370860) (lf 96768432144426) (lf 10671579275)) (node (lf 64324987412517) (lf 1008922874964770840) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950553) (lf 1116994973846683694) (lf 16711950553) (lf 16711950553))) (node (node (lf 110512261177481) (lf 3326247) (lf 8707601867903835865096) (lf 110512261177481)) (node (lf 8412490009117514285188) (lf 123158725681224) (lf 9003083094431732973676) (lf 8412490009117514285188)) (node (lf 1581216) (lf 123158724673564) (lf 1581216) (lf 1581216)) (node (lf 106994141370981130044981282) (lf 7822347328837284118582) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124972175) (lf 3473755) (lf 114358605185036) (lf 113810124972175)) (node (lf 90068884532266470469812234) (lf 7822194185559232315408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772262603) (lf 1117005967889383454) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 1004392885984198664) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46730922074131) (lf 900827138058944536) (lf 11409817642) (lf 46730922074131)) (node (lf 131403519221931) (lf 7600770210677578252312) (lf 131403519221931) (lf 131403519221931)) (node (lf 123709085573325) (lf 7600842279266732589100) (lf 123709085573325) (lf 123709085573325)) (node (lf 893009) (lf 122607358967856) (lf 893009) (lf 893009)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 15839420524) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 837768497676632116) (lf 114361021104176) (lf 86441664369572064459407374)) (node (lf 1098977826827436180) (lf 105564390883356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810643) (lf 136354475655214) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3424565) (lf 1071931485487300616) (lf 13624254603)) (node (lf 127005338427527) (lf 136353670520916) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 6420223629252828135454) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1117002671233499194) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9346855575561) (lf 3252619) (lf 93468018163726) (lf 9346855575561)) (node (lf 26941055131661) (lf 1116991673298485264) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1116987276862521384) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 1071972718918615048) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 98966985670684) (lf 6272640672762163413028) (lf 117110136283269)) (node (lf 3288719405) (lf 6420241640352802766872) (lf 3288719405) (lf 3288719405)) (node (lf 1745107) (lf 7379535393577343860780) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 14161313828) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 1062965523690389572) (lf 2617368583)) (node (lf 123705863905425) (lf 107215270101046) (lf 13153894456) (lf 123705863905425)) (node (lf 135252212498582) (lf 136350984929308) (lf 135252212498582) (lf 135252212498582)) (node (lf 6241820749) (lf 918839889180065844) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3178821) (lf 6124958620587021942796) (lf 42334217805837)) (node (lf 57728185999399) (lf 1116976280135467024) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 6641611579735509680158) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 123159530963028) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 878288798419763216) (lf 6567779561946705330196) (lf 97316511015053)) (node (lf 97318390243469) (lf 7822320286348798918672) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 864793394311282728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833036972) (lf 1004410478438940684) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10671546515) (lf 783715955963707422) (lf 11006312484) (lf 10671546515)) (node (lf 97318390276241) (lf 7379508360984463310872) (lf 97318390276241) (lf 97318390276241)) (node (lf 9003002017000365523092) (lf 1144024268058198060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117027413064843444) (lf 1004417077253636134) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 639585917635510280) (lf 40134926016521)) (node (lf 1351717) (lf 139651064479802) (lf 127557308317776) (lf 1351717)) (node (lf 138001260109995) (lf 123157516566556) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890896033) (lf 139653010587700) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 918828891648401540) (lf 3408207) (lf 10738565132) (lf 918828891648401540)) (node (lf 128104984289447) (lf 1144001176434622480) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 1144014371513876510) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1117009269511323724) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559497) (lf 136349106069520) (lf 9002812830075578630164) (lf 114910844559497)) (node (lf 61026184060967) (lf 774702701744455704) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191291231262545068174) (lf 1008918477991936040) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696787118) (lf 122605076463630) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 88520954929301) (lf 774711505823563816) (lf 8560081975002093977638) (lf 88520954929301)) (node (lf 100617462112403) (lf 1144016570134511640) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827015) (lf 6862999539014284247086) (lf 1827015) (lf 1827015)) (node (lf 136905708437736) (lf 122607358115888) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 1335435) (lf 1148555360443678942) (lf 127557509644344) (lf 1335435)) (node (lf 837756402512576650) (lf 819750800632234030) (lf 11409014826) (lf 837756402512576650)) (node (lf 64325255864341) (lf 139653010358296) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711884953) (lf 954868685796442158) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379454313395251101828) (lf 3260715) (lf 8560036922513145774088) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 954875282128011340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 123158993141788) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1117009268034928694) (lf 1876163) (lf 1876163))) (node (node (lf 113811198697611) (lf 3228003) (lf 134149814779916) (lf 113811198697611)) (node (lf 129204361732267) (lf 6641611572038928285712) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1144030864188538910) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129196200) (lf 116007603994632) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 46731190542357) (lf 954870333587488792) (lf 129753110380600) (lf 46731190542357)) (node (lf 96218744414351) (lf 1144001176971493400) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573265) (lf 864790096044785708) (lf 123709085573265) (lf 123709085573265)) (node (lf 7047094321) (lf 1310815) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 15973638254) (lf 10000343173)) (node (lf 8191075032088930599054) (lf 105565196410932) (lf 134152230699056) (lf 8191075032088930599054)) (node (lf 31339772796967) (lf 123156576927772) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827027) (lf 864791196093300788) (lf 1827027) (lf 1827027))) (node (node (lf 11476885643) (lf 3178809) (lf 114358336749576) (lf 11476885643)) (node (lf 8486285992611741450374) (lf 17047486659) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747289221) (lf 1008898686111252510) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1144030866067587130) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3219847) (lf 107761669537806) (lf 44531361898505)) (node (lf 59926403964941) (lf 1144014370574352400) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 7600842277067709333544) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 950350790235832332) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 107214866432028) (lf 8560036937906308562980) (lf 7822230218758660702340)) (node (lf 26941055115281) (lf 864785696656031768) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 1116994973712465964) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 1044957720103157796) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13355786375) (lf 3227925) (lf 1071979320820219984) (lf 13355786375)) (node (lf 1008894837821472912) (lf 123158390030390) (lf 15972810808) (lf 1008894837821472912)) (node (lf 31339772715033) (lf 954858784151683100) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241755165) (lf 136352328220724) (lf 6241755165) (lf 6241755165))) (node (node (lf 95117487743115) (lf 3293509) (lf 7674485122781442850828) (lf 95117487743115)) (node (lf 57727649128485) (lf 783705503086903312) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 1144009973467299870) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 17047486656) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 810737552788455440) (lf 8781388850795878055956) (lf 114908697059465)) (node (lf 792728653582860428) (lf 1117004867438215184) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028197556239) (lf 918839888374759464) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960527) (lf 1062965519932293132) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159239) (lf 878304192522305566) (lf 11006361636) (lf 12282159239)) (node (lf 797232803100295312) (lf 1116991673835356184) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 680007) (lf 1144026467081486380) (lf 680007) (lf 680007)) (node (lf 17114800375) (lf 1062972118746890278) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 79791760605864921497911300) (lf 3522847) (lf 81372987424776) (lf 79791760605864921497911300)) (node (lf 88255274378863047984037892) (lf 112163273834572) (lf 130857453863016) (lf 88255274378863047984037892)) (node (lf 137451504222362) (lf 918836583665713180) (lf 137451504222362) (lf 137451504222362)) (node (lf 1013431976714764448) (lf 1008908583326662710) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 43432789811215) (lf 3375445) (lf 90169349013516) (lf 43432789811215)) (node (lf 128104447385737) (lf 7379454313390888255504) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 1144016570537164830) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1117009269645541454) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850312) (lf 107212584484888) (lf 9932619796) (lf 7674638256168252850312)) (node (lf 34637770743847) (lf 105563317043224) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712209) (lf 1117005968560472104) (lf 1712209) (lf 1712209)) (node (lf 909421) (lf 1071979316391034894) (lf 909421) (lf 909421))) (node (node (lf 720660063086346376) (lf 123158389915688) (lf 1044926379994841126) (lf 720660063086346376)) (node (lf 102816619585683) (lf 954868684320047128) (lf 102816619585683) (lf 102816619585683)) (node (lf 1630359) (lf 7600869301964008489006) (lf 1630359) (lf 1630359)) (node (lf 136905574121688) (lf 122607358165040) (lf 136905574121688) (lf 136905574121688)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17114816699) (lf 116010422566962) (lf 77978150488493595035746308)) (node (lf 972865490711117960) (lf 900814494413422636) (lf 129753513033766) (lf 972865490711117960)) (node (lf 8929061900174174208146) (lf 7822320290746845429784) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385241) (lf 6863008546213539004462) (lf 5973385241) (lf 5973385241))) (node (node (lf 110510650499207) (lf 3309861) (lf 792721504474628104) (lf 110510650499207)) (node (lf 99517145063557) (lf 15033958563) (lf 1062977062656868414) (lf 99517145063557)) (node (lf 34638576082975) (lf 109964048269340) (lf 34638576082975) (lf 34638576082975)) (node (lf 942181) (lf 123158188703798) (lf 942181) (lf 942181))) (node (node (lf 81605370723237347941498886) (lf 3539285) (lf 7674638245168773726220) (lf 81605370723237347941498886)) (node (lf 1044928033423917192) (lf 1116985076228620304) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262138234951729288) (lf 139650862923806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 136354475966548) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 878297595049787416) (lf 130851816718356) (lf 10134659219)) (node (lf 61026049810447) (lf 139648177504280) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523123217) (lf 139653010489384) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449944113) (lf 122605479116820) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 872488965) (lf 3252619) (lf 1826878) (lf 872488965)) (node (lf 10478164980977407000588) (lf 918841538044854318) (lf 130853293113386) (lf 10478164980977407000588)) (node (lf 134702322573477) (lf 123155905757212) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 1008918478394589230) (lf 680011) (lf 680011))) (node (node (lf 1006739467) (lf 3211569) (lf 8560081958509419560968) (lf 1006739467)) (node (lf 100617059377319) (lf 954876381639639118) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 123159530078236) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 900825491073204282) (lf 1892515) (lf 1892515))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 8781713105571002810380) (lf 6420178585566483398790)) (node (lf 6862972516324592599178) (lf 1116988374763552784) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947140) (lf 6715389554328785485864) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 14966390792) (lf 7181262891) (lf 7181262891))) (node (node (lf 83418980840616371454885892) (lf 89620801110044) (lf 15839002732) (lf 83418980840616371454885892)) (node (lf 1071953480082866342) (lf 7379454317788934766616) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1008921229322191048) (lf 864791195556429868) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577896691) (lf 950350791846445092) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 122608700391486) (lf 13221601413)) (node (lf 88521357598865) (lf 123157383241780) (lf 11945885746) (lf 88521357598865)) (node (lf 93696104730989123407757334) (lf 837764092583575580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 7379535397975390371892) (lf 2056403) (lf 2056403))) (node (node (lf 24740957888523) (lf 3391803) (lf 8560172030501967134728) (lf 24740957888523)) (node (lf 31338833174565) (lf 6641512492847125954576) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 6862963501421172195358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 954875284074168396) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3539325) (lf 1071934784022233102) (lf 44533509398537)) (node (lf 11068532859376786292748) (lf 918839886764146704) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130305886822541) (lf 1008905283852206120) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 116007872430092) (lf 7315497005) (lf 7315497005))) (node (node (lf 2080579607) (lf 116561319460892) (lf 96768029491236) (lf 2080579607)) (node (lf 97318524526761) (lf 6641611576436974796824) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771141) (lf 954868685662224428) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641074869) (lf 950357389050527782) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 1099008066416705644) (lf 13356032135)) (node (lf 319523) (lf 927843788759089210) (lf 15838576702) (lf 319523)) (node (lf 1405154423445192728) (lf 900818886352863260) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123160135106764) (lf 1008918478797242420) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 112711552868493) (lf 3457353) (lf 666609714423037964) (lf 112711552868493)) (node (lf 57728186064937) (lf 123154966216720) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527523827993837576) (lf 7600869293167915466782) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274567) (lf 1144027568472178760) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316510998665) (lf 107215269789712) (lf 8560081965106489327636) (lf 97316510998665)) (node (lf 1433647) (lf 1117009265484791824) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 139650863005736) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 1004393985898496014) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759285257) (lf 927848736225869854) (lf 130852890460196) (lf 31337759285257)) (node (lf 32439284441139) (lf 7822239225953552613400) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827033) (lf 1008922876306948140) (lf 1827033) (lf 1827033)) (node (lf 17114783975) (lf 14161362986) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1335429) (lf 958573) (lf 1062965522482430002) (lf 1335429)) (node (lf 3959676955) (lf 927848737165393964) (lf 8781587019075087368230) (lf 3959676955)) (node (lf 31339638579221) (lf 7822338305145354944536) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885013) (lf 864793394713935918) (lf 16711885013) (lf 16711885013))) (node (node (lf 92919001325701) (lf 3227943) (lf 738665109437841416) (lf 92919001325701)) (node (lf 125906229436549) (lf 17047224483) (lf 8781713142954398154832) (lf 125906229436549)) (node (lf 1432179320012783646) (lf 16644571164) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 942187) (lf 1117002670965063734) (lf 942187) (lf 942187))) (node (node (lf 96216999387271) (lf 3359067) (lf 1062926485121597452) (lf 96216999387271)) (node (lf 32438747504683) (lf 6715389541134645952528) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302231115) (lf 7822338308443889827870) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 1004379691844468744) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 8781713109969049321492) (lf 12013756563)) (node (lf 61027123585039) (lf 6641539518842936737816) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436448785) (lf 864786797509853228) (lf 5436448785) (lf 5436448785)) (node (lf 893033) (lf 1062972117538930708) (lf 893033) (lf 893033)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 15570985064) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 136352529498158) (lf 1044931877552980016) (lf 10551960982613777399830)) (node (lf 134152566751396) (lf 783718697226534940) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007643) (lf 1008922876441165870) (lf 1007643) (lf 1007643))) (node (node (lf 9597722763) (lf 3227955) (lf 9127264264) (lf 9597722763)) (node (lf 127005875314855) (lf 139651802751054) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 17047486492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 136352328269882) (lf 1990851) (lf 1990851))) (node (node (lf 7600842271574581174406) (lf 3482023) (lf 10738581518) (lf 7600842271574581174406)) (node (lf 8633913991695749628042) (lf 7379508356586416799760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114897932) (lf 7527046293573482151976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 1044957718224109576) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190661) (lf 94568939094044) (lf 1062963872007028816) (lf 99516071190661)) (node (lf 1071952929991475342) (lf 1008898685708599320) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1008921229187940496) (lf 1116992774689177644) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 116009483042852) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 3375377) (lf 130856849883198) (lf 1105927)) (node (lf 123705863954577) (lf 139651064430644) (lf 130853829984306) (lf 123705863954577)) (node (lf 135252212596902) (lf 927836086473162780) (lf 135252212596902) (lf 135252212596902)) (node (lf 2056347) (lf 1008908583192444980) (lf 2056347) (lf 2056347))) (node (node (lf 24740957921293) (lf 3277119) (lf 8781695088973470040072) (lf 24740957921293)) (node (lf 26940786663433) (lf 7600743184681767469072) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 1008900885134540830) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 123159128309838) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605734408) (lf 734170311808974864) (lf 8781713106670514438158) (lf 10035389090457605734408)) (node (lf 95119232770189) (lf 139650862809104) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1008906383363850280) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307833233612) (lf 116007872479244) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10671562903) (lf 17047248924) (lf 801730897786585124) (lf 10671562903)) (node (lf 97318524493969) (lf 1144009973064646680) (lf 97318524493969) (lf 97318524493969)) (node (lf 8117540287063797563540) (lf 7822320301741961707564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1117027414004367540) (lf 14966636582) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 40133852209157) (lf 3473693) (lf 8707493781512778776584) (lf 40133852209157)) (node (lf 1368227) (lf 123157785894970) (lf 127556503011396) (lf 1368227)) (node (lf 11585104751532957909018) (lf 105565330522140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827023) (lf 1008922876843819060) (lf 1827023) (lf 1827023))) (node (node (lf 7527046280383705464964) (lf 3391821) (lf 8559955859918876213260) (lf 7527046280383705464964)) (node (lf 92919941079177) (lf 6715326490739862650896) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 7822239229252087496734) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 136354475868232) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559501) (lf 954870333050617872) (lf 97866467393556) (lf 114910844559501)) (node (lf 61026184060971) (lf 139654620905488) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532717199) (lf 1117002670025539624) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696983758) (lf 14161133582) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573028832560988180) (lf 123158389833758) (lf 93469628776486) (lf 10330573028832560988180)) (node (lf 92487031301390908245950482) (lf 864793393237540888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728711) (lf 139653010522156) (lf 1728711) (lf 1728711)) (node (lf 136905775554793) (lf 1044957720505810986) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1335431) (lf 140204511772894) (lf 1826872) (lf 1335431)) (node (lf 12550660251) (lf 123158389948460) (lf 97867943788586) (lf 12550660251)) (node (lf 64324987412501) (lf 1117009266021662744) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272217) (lf 1144016571610906670) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261243017) (lf 3162411) (lf 8781388844198808289288) (lf 110512261243017)) (node (lf 8412526037914533249156) (lf 136352865214536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953452704) (lf 136352864206876) (lf 12953452704) (lf 12953452704)) (node (lf 1892581) (lf 1117005969499996214) (lf 1892581) (lf 1892581))) (node (node (lf 113811198713999) (lf 3539291) (lf 127552744914956) (lf 113811198713999)) (node (lf 90068884532267569981440010) (lf 1008900884195016720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893197963) (lf 1144027565653606430) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129425608) (lf 950350789967396872) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46731190509587) (lf 918841536568459288) (lf 11812470832) (lf 46731190509587)) (node (lf 97318524477583) (lf 7822131139562495524888) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 1008901985585709100) (lf 114912858316945) (lf 114912858316945)) (node (lf 892977) (lf 14161281080) (lf 892977) (lf 892977)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 15838576735) (lf 4630683653)) (node (lf 88521357615255) (lf 878304193998700596) (lf 127555160834096) (lf 88521357615255)) (node (lf 134152566636692) (lf 900812289282998300) (lf 134152566636692) (lf 134152566636692)) (node (lf 1810635) (lf 139653010538542) (lf 1810635) (lf 1810635))) (node (node (lf 10403045515) (lf 3506485) (lf 1098953083654176776) (lf 10403045515)) (node (lf 127005875298439) (lf 139652205404244) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 6641584558137745408030) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1117005969768431674) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854093) (lf 3277175) (lf 96766553096206) (lf 26939175854093)) (node (lf 59926672416811) (lf 1144013271062708240) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 1144008874626744360) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 1071979315988381704) (lf 16846250155) (lf 16846250155))) (node (node (lf 810731505810817156) (lf 107214463729692) (lf 6494001601647080685604) (lf 810731505810817156)) (node (lf 26941189333009) (lf 6641602569237720039448) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728707) (lf 7600896322462261133356) (lf 1728707) (lf 1728707)) (node (lf 7852564565) (lf 14966620196) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 1062972120760156228) (lf 9597689991)) (node (lf 123708011454617) (lf 927848737836482614) (lf 13959299128) (lf 123708011454617)) (node (lf 1107986125593821334) (lf 139649519812636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761941) (lf 927847088434823220) (lf 761941) (lf 761941))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 6272532573176966791180) (lf 80999653353768227677749252)) (node (lf 57727112241161) (lf 1143997877899690000) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 864786796570329118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 136353670496340) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 774708755769425936) (lf 90169885884436) (lf 114908697059469)) (node (lf 130304007577765) (lf 1117002668414926864) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1008908582387138600) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 950373879980359692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282159251) (lf 810737553727979550) (lf 936838887815708708) (lf 12282159251)) (node (lf 106114751766673) (lf 7527082313574408159256) (lf 106114751766673) (lf 106114751766673)) (node (lf 729159) (lf 7822338316140471222316) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 1044951123167608870) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 78074452492296) (lf 40134926082057)) (node (lf 29140078370853) (lf 109964049014856) (lf 129756331606096) (lf 29140078370853)) (node (lf 102816283967642) (lf 136351656099868) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622460577) (lf 139654621200436) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1171471) (lf 3440975) (lf 936836692819181580) (lf 1171471)) (node (lf 128104447402121) (lf 6346436645261274316816) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 7822257243650597011486) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1144030867275546700) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844690577) (lf 136352529252368) (lf 9932570644) (lf 114910844690577)) (node (lf 34637904994319) (lf 810731499300290584) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297806) (lf 1117004869048827944) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712428351662) (lf 1004417075643023374) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88520954929289) (lf 878296496611885096) (lf 801731996895559718) (lf 88520954929289)) (node (lf 133602945179827) (lf 900825488791502872) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023647) (lf 864790096179003438) (lf 2023647) (lf 2023647)) (node (lf 136905708437720) (lf 11811840048) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 1597579) (lf 3162371) (lf 127558314950712) (lf 1597579)) (node (lf 1279038238836817932) (lf 837765199141748782) (lf 107763548586026) (lf 1279038238836817932)) (node (lf 64324987297813) (lf 139654620971032) (lf 64324987297813) (lf 64324987297813)) (node (lf 9150593986187708924056) (lf 123158188638254) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 7379454317793297612932) (lf 3309867) (lf 8707610875103090622472) (lf 7379454317793297612932)) (node (lf 88859811120685952419553314) (lf 954875284275494988) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 136353132675100) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1144030865799151670) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911367) (lf 3260771) (lf 936825693676224524) (lf 96217938911367)) (node (lf 102815948431499) (lf 864786795630805008) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162629) (lf 136354475524126) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020815994978472) (lf 122604673761288) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46732801155093) (lf 123156242300952) (lf 1310782) (lf 46732801155093)) (node (lf 131403384971431) (lf 6346436649659320827928) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085556937) (lf 7379508371979579588652) (lf 123709085556937) (lf 123709085556937)) (node (lf 663601) (lf 1826976) (lf 663601) (lf 663601)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 15973736558) (lf 11074084997)) (node (lf 999887088878043286) (lf 107215270084660) (lf 8707746005082144538672) (lf 999887088878043286)) (node (lf 34638441930791) (lf 136350716461084) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827019) (lf 7527091336166825705524) (lf 1827019) (lf 1827019))) (node (node (lf 13624500363) (lf 3211577) (lf 127552476479496) (lf 13624500363)) (node (lf 8486322021408760414342) (lf 17047683267) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172896167502018) (lf 1116985077168144414) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 136354475753530) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398543) (lf 3375485) (lf 114358739402766) (lf 44533509398543)) (node (lf 26941055082509) (lf 864793392700669968) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 1008901985317273640) (lf 130306960662733) (lf 130306960662733)) (node (lf 893029) (lf 1004393985764278284) (lf 893029) (lf 893029))) (node (node (lf 954862087049461892) (lf 12886237212) (lf 8707610890496253411364) (lf 954862087049461892)) (node (lf 3288703017) (lf 7822194189957278826520) (lf 3288703017) (lf 3288703017)) (node (lf 64327135043605) (lf 1144016571476688940) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 1062965521542905892) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 1062977069569114216) (lf 10134610055)) (node (lf 1008911880453079192) (lf 136352529563702) (lf 16375513144) (lf 1008911880453079192)) (node (lf 31339638497305) (lf 123156979630108) (lf 31339638497305) (lf 31339638497305)) (node (lf 761885) (lf 139650863104052) (lf 761885) (lf 761885))) (node (node (lf 112709673787531) (lf 3342661) (lf 8707502790911056789516) (lf 112709673787531)) (node (lf 31338833158153) (lf 810727101253779472) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 6715425577628246376478) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 17047683264) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97317584773263) (lf 819744752043212816) (lf 9002749779680795328532) (lf 97317584773263)) (node (lf 1062946280693907620) (lf 1144026465202438160) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465414) (lf 927847087629516840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 1071972719187050508) (lf 7449927759) (lf 7449927759))) (node (node (lf 6715326495144419672198) (lf 105564056305694) (lf 107763145932836) (lf 6715326495144419672198)) (node (lf 864788446912544912) (lf 1144013271599579160) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 778311) (lf 7822347323339725979692) (lf 778311) (lf 778311)) (node (lf 16712130791) (lf 1071972720931880998) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79791760605869319544422404) (lf 3178789) (lf 7231790284410349322248) (lf 79791760605869319544422404)) (node (lf 88255274414891845003001860) (lf 113262583898190) (lf 134155988795496) (lf 88255274414891845003001860)) (node (lf 1126002723126591642) (lf 954865381221548060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714698912) (lf 1144016572147777590) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 43433863553039) (lf 3391829) (lf 91268860657676) (lf 43433863553039)) (node (lf 128104984289417) (lf 7527028265980833103888) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 900825489194156062) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1144030867409764430) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252833928) (lf 734173610880778264) (lf 107762072190996) (lf 7674638256168252833928)) (node (lf 25841409253391) (lf 918817891967795224) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 1144027566324695080) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976913) (lf 950350790772703252) (lf 7449976913) (lf 7449976913))) (node (node (lf 7969714099905612644488) (lf 105564659351587) (lf 11140579366) (lf 7969714099905612644488)) (node (lf 133603213631667) (lf 123158188458008) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023575) (lf 7822230230848925761582) (lf 2023575) (lf 2023575)) (node (lf 2056315) (lf 1004417077924724784) (lf 2056315) (lf 2056315)))))))
set_option maxRecDepth 524288 in
private def p37709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e6469487dd0ce227d44fb8d25102e18e43d493c11a4e4ec49e4c7fb0d9a1f4a9e0c439090a4f029e3cd370fba19c469986150cfa18e440b53c58e8620429e1c3f308ed4f06205840307ce491a9dfc3f308f54ef630e8200a77719cc0ed823ea7731f5c3fd539d8c3a4e3a696c6070b624e7257bc72f0655240610486590b6219b412c8d2d04ae2bdc5cf8607038e171447f8901128624e443a886310da08b40f693b7826a08829dac3f308a14ece19286b4a7631f843de860f0ff6205c40d86ed0c9e4e2a9d7c20f100219ac0e583e7090a11bc463894310ea08ba9d6c4cd0a1125064a18940a7570f4424c442187ce10829d4c755274f0344697c74321f134b630a86590b62064c0ce8b9f04ae19f410081fd0d02198c2ff806b0afa34bc3fd870109fa34b430284ab0b824e9627593a391fe4e864a188e2a72318749c8539f927224029cec5c503de4e6e47f894310c54e6640393978fba4e563388816a7271714480893910da088a9c8c249039e08029c7c1d304014e3607e814ca71716d43e192c50d6921ee48d887a90d7250c435538983a64e1e3f48450a70b088c439c873129221a29c1c1cf14991d663368758a7031f749bfc7c726fb183c3fb427d807209f2259c6650966173a974c0b3073e4ba2445c07d111624ec41a46fd8dfa1bec300537b8e6a1dc29bcc80726ef1fa440b52c984de1bf496453758d521ab40c78406a6e71ab4350805b05794dc602180f2a6df0c7435a536d816603aa9b5c6d90b961f529b4c6cb0e314d9e3668718a5fb0d3497e536586621d429b1c6d30ea14d860aa80eaa6af1cbc059835306594d0621f86eb268103d63799356817b02f432840f181e2002c07a48cf919e24ac44e535f8d421d429aec6190c014d6e3ee8dcca6b3187410152f18df21cd497882c0a6af018416052f98d364be29aac6cb0de60bd438c442984e610a29a9c6d90f994d463948362a69f1c941c380ab062522661cb86f305ea4c3a341c05506fe099444c82a10d061a2413d933f268d2266132888b111a24ec49e887f113209ec3429346a69b1bb43b84429831610a4977534b84ca1afc13d84612693220449e88bea68f02ac1bf8312a68b19842e853438c321c543fc534184ca0b1c1c5829ea67b02e499e533f912e21fa46ec91911b94cf61c9832aa677248c43f53398a6e1524328533783164cd602181b6a6670d2c1965331893e16fc257532f8c1a1802996c6cd0e354cae0c593298096172c0df52c980ce0afa3fec04b25911fd63fa85eb0ff94c9e3948750a64b086c10c8024904320844454841927a2102410c821117a1182991c89b104e4a52990c6a90ee1207e40f8006a63f086423d48239046001a98ec6d70ea14c6e39b8650898f128c2a384c69157127c36285bf0961219e49d88aa906720cc43353198c96154298bc4a3098d4c560338600a6271bb438d53118dda1c62987c06105794c3615c82bb00261a8419752e784da4b9a491c93b1115223e136804d0dba0a5a413c827111d20c634a883112454c2e25280630ae21bdc26b5309887e119a983c74f260b1cac3968650856f1ad401282b70d6a00943f581dd08a94c0e13686db0f560a640068404a603223497fc93d11314bce176826d07224bfc14a86970d324bca97fc00900160af4350832a9163060c1f5482b905622c297ec72f0ea14bee251804d0dba130a97cc6a90ea14bde251804d0dba131244bc93b112d4bd63978752915b24f445652f3857a4bc6009832a8aab17b422a454f8aaa18dc2a7484592322112421c84311b324d446c52ef8f56101a976c26d009a1b7414a4883926a220a975c739017e0cb248ec827123a1a52974c73506554b9e2008403001a1a6c14c47598cc2182c33d47558eaa1a643ac529584d201541bf82a0a523213c770c94910e504be3768716825b04b4009812e96a72d4c2c8858b25cd2d4e77092e70b022d4a770c58f0b123b82866d29121994a4e59a87b916cd4a4694a877d2521433694a9292a18f2cd45ee80731cc541b686390cd0a4a41b2973cb5b0b0a2d42972c0530dd20a82971cd350e0a374a94ac78f0f064a52970c0bf0ca14b7e3d586cd0f954b7605c872f065d4b6e37c87290ef11c7e38f8d0a91cf24bc47352d98cda184c2d2867a8e3f1c1465f471d8e3e1a5c38e52d78cda16d43058600a5ab19b430a867ca5a719b42ca85130ae94ace33792b2a36b099c132826923694b46059834b01d54b3e1cf92cd8e6a1dca7a7cf4f1ea218023f6c73706551eb630086510f5a1ad440287eca597202c40486b48a174a9c12282150049141628585e90a094b2625185cb0db2131a963c6bb0e0d2e561b380fb17294b1639987310ca14b0e30d8202972b2e3407f8b94a583186c10252bf928623fa95ec6590b86088448092bb927221b295cc6130cda166495886370cf14ade0d98202a56b19bc26685130b2615d2959c4cd0af14ac6266866d0b3215d2957c80710314ab6336859f0cc619e2955c8070f62101a3bbc735065d1dd63bb86a10ee94aa6439894910c111e6105846e840f1ce432841fd840e17b40fe447788f2193c23b52a783aa084c12252a587460b02951c6cd0e2d293610b823e9497293452586b48eff1e143bf927aa5433004744845b1cb94a7e0e5822ea53b02c405a8650a537062c202529984ca09f294bc04301d9) (ReplayFast.packedGroup 6 0x14464758510830b216c0c24007905e001a414c829000d20964128006a8cb1ba4151c2670545518e0e5822f8cd608ba9e8c66d27a150a630e9428880309cc20048ab806e22aa07ac26f01e94d3e134934ea67b09c499e530f84de4c3a974c27125d14b7613892dca5df09cc9775303884e4c0a967c6f9259d1fb613887eca55f19c495752ab84e64aaa3bbc2710eed0a661368298852f09b414b44bf894612fa262c4a309891ece2dc87b2832316ec0c8429384da0a4a14ac26d05290a461368290857f09bc15f42c184de0b02193c271064d19fe336867e8cfb19b433e467b8cda19ea33cc66d0cf10af613782bc857709bc15d42b984de0ae22eac5b50ba9173e2da85ce8ba716d42e94519894e1462260c4a30981130e25184c28aeb19bc2ba46818cda1a0226bc4a509ad0cbe138832e865309c4194432d84e20cb2195c271065515de33785768ae719bc2b945798cde15e22bdc66f0af520563388814903319c440c440784e6101a204c273081110161398404880709cc201529b84e64a6a121c673048508f6339823c847f19cc11f42418ce6090240dc671103551163099444a7831f8c9e0535784e24d5a44cc26f11314bae13892eaa5e70d2497952ad8c264ab2953c673254d51860058128848b19cc122545f8e864672a2ec4cf0c01516e116862d0ac15166266859b0a11515e6e18dc50e86143c29354558a261542a29c03b0131514614d9098a89f05cc050540582fa372c3079404a89b19bc2668600a897107420f91d4a893231c43a544389e218029adc1db08a1139e22e81c91a5905f66e3817d177a372c2738dc90c324ab4a219437049e3324a2387b526b61fdaa23c607041227d60ce865f13e905f66e584e71b9218640be8255280b4ab4a1b417d9b96139c6e48619288a370c3aa94370e864b642d2817d0c6e50148d75437a86e1ea2a22c66d0cc6167c33d54439b96139c6e4866d0c321ea495686810b4a50daa00cdcd0fba1fea273cdcb09ce18546e448ff8cbe082c11144e79b8e37046e587a91b92510c2738bbc8b87238c43181ed0bc2071c2748cc90b225002273c077033a19b430285b10cbe139c2558dc30cc619e42be85950e0a37146e684cb0fba13a4471894311fe50f42e244e780ee18142d885c311fe250c471886303d607b422e85e11b4e139c3f08b9ea8231ee4a0854358a361d0c2558755236250d48d654438f5237046e58dc71b921c1433686051b9a1f74a1e91b30496332410494111b3a1fdc3fd87c50e361bb440d51b38cda37046e38a050cfa198c6e187550e8612ac8d891b3235a1b3425f53a1a74223baa20c6d10e3550fe0e98202a87b1ed43fb543ba746138aa1cc6610f521d6496c859f286f2c4c1f183c3286d50161ed94050b023712a1bcb131b861d54078874301a24422a1ac6cf097d504632f9410a867073c52654319a5607aaa17c513285b198c2ca854aa70719b412593829a6f19ac0e3822e91cb09b469b48d392722392438c8d310e122be49a88aea857117c6ce54298fc21fea87bc0d121ed4dde3399376a84f039401254258b62170aa11c0d1044950860ce8d2ca83f378c2cc8dd2a83b239449c8852a837132c274541991e6213a9f7c65d27dd505e30e87f6a82b09b421754138ff61bc43005411834627d2a07c7dd0fed50360d18222a53f10bc94f8430905b001c48c882c83df071c0f7540b963603446ee53798ce24de2a04c5b10326171294fc049052905fe3358489253d05f630d809302fe05f405780f3008e010c28185fd03fd501e4358850a80b045c95849059236241242cc8d310b1500e867909705964282479c94911e52bde01d80ea83e709c457b41eb83e6176c0f55401849e2c4a9f4c66d04964fa2223c5db0bb2111a9ffc0d10b06052a259c5b509654ff62f685ff0fed4fee1f99388a7f3044c1314d358c0e34d29fbd2070a4643fa9fac19d044517462da85d0a577197c0cd93d91a5207ba432c1ed0cba034443292bb04414fce0da81ad00494fc610593d8a7df0344110444f8cda4de2226c44d0bfe113a9f6c6390c7611ea9f5c66d27d122e62b5812c811b02340428024888b111423788b9118f250c46353e98c2e19f29f3c76527c924264a489090bc54f963f187e70d6923e649788f8a7c701cc0f84d35833a07ba3d4c7a91a694f4e06890f8902f19cc40393d3102d4f861f384788ba306cc2e853b3a5964eca9efc5b90ca14ece23d847d07fe4eca9eec6f30e354f6e3f087f6a7b3066c11153d78bc207b29eac07303d934de3688292949b19cc52647a98f5234da9e9c5f70bfe29329a2c5b5268921f6469887ca7a3198c2d1867a917724e445d53cf927221929e6c7df0fb61ad2699c5e310c2252448447a98f521f743fb86151a654f2e338823f0c9e205a9e3c80510061ad29e0c5b910061eca9d8c38724752076338880710394e4e2da86650ba14aa62da85d09a631b2c3a845cd8b6a1732200c18b080134ae1118d2990d6218a693c209038e4e1411740a3a55207ba050c0a10012028a692c6ed19671b2c38d4c2d873211525cfc7010ff527de3b287690d691ea63d48d2a92031efc3e286b48f534f1c3d48cb304a234ca3d4cc2d1a6e4e64694820f13ee240469887c70f51240633593c70f6a240469949f78cbe1ed4301861d0c1e2e7c698819d13eb16c49c947a99a6e)) (q (ReplayFast.packedGroup 6 0x192c2a954878082026aa2dc7e9102936ce1148bbd8a5a23c4437406f80de372a499c05701351d7607e893280df01b45898c4900de370c3aa80f10b871d0c068911883d71824255819d285618b4494406fa8b631245de806d162607ac6e080730eba19dc0378dcd0fba170ca008db2a90b026ca41c015036d500640393948b87182447f886b173e170a0f5cdcb0eba516c33b81eb0e2a5002a40c8f910f151fe2a180eea8131ed4a04547d8e06141a0a4c0f7029151ee020803b0a9d51e62a58047098951de02180ea8f671f941fb87b2a8eb0c8c23e475da8b601b4a38875d1b9551ce10b8244a8e32c4c6e1858f18922c4c6e180f10eaa03443a19122a8df006c0db546d80761532a35c6a30f9551a63b68576a74713ac9d185c0a7af075c9eb546790ee23dc499545b80da098a272c5e109c951662668574899313242b254578392116c0f8543b80821302a1ac6d30ff1371628a865080db372403694351b86162c6e085811b8a07ac309809528b21c546e5493983ba24e2a1acdc900da15f433194350cfd50e630a8678a86b50d46e28dc90cc601b42be943b02a650e4969543b8a26198c2a8854d0daa1d443948573287317a433c54359b9201b42c292ad1b81371e0e38209045901be0ce8dc70cca01baa15c4ab284a149c9ecc8f112054e8632a84ab28765092036c06d1b95138e27193a10a4d01b69ec8dc90b46370c2d2806d0c2a3704502867d0cc2371c6e694350fba2e7a0eac1d50049501625591aca7b301b46e4930d1b954f5e1fa8190a7171b64261534b8f6a1cf440853478a2615ca999c4cb0ac91f563b085648f9f1f5434d87cea61b185434052f18c5a1582972c6bf253142ae37c82c0a1531754853d2fb086d421e3f49394a0db184c33c4da78d9e130a2afc77b0abd36769cd81ec94070a9c22a406d80da372a4ffc6610c1619e249ec04d0dba0a62487c50f0abd242621282f108a51e961f9844c80db01b462481eb177a1e940bb8dc90cc2093c2d185a50b3a33246e18dc11b8a0824265850f08821f1c6ce87550e86248491c88690f1623cc2af44418c1e1fd42e692a90e2211023ecc5cd255206d426147a59b9241b403647038bf61fea220c04b09850836289857480df183c0c9819b25ca4aa2036cc49177a371c3038659033a01b4037820d1b86372412785a5199237040e384ab03da4e6ca12420da61a01be0368c49177a371c0ce86590c0e07ac3ec8dc3088202546e084ab284a240c48388e710664f5c272406d98922ef46e3819d0cb2181c2d88a0313fe01ac4878dc30882372412785a50b3a33246e08dc50cd608240e3806d00de12ac265850f1252509406488fd1206241c77088f311d6242447388330abe1e942718d350e06083249dc6190e2a141c2fd87f8888331245de819d0cb2181c0f58441284a23f44838ee110e237241278cc90412071c117822d044203dc061817b079e363c24484871b4e37349bc8db2888312a425584411b81243e98687d891d314cc32847d99b921d7630a86958cc619e2220c7150a0908363af875d0d2a1f644878441105a083469b41eb83d61ea45de893d162601c4624817d07c60f0c84380a1287237220f5c93d189205f46e5860f04c607ac2be893a83d724f41318bbd189224f4a028dc10c120284978817d0cc21ea458980711b960f8ca1b83c30e0a16548538dc5099613a4474883303d614ec25d90a90e361df437690aaa5e331240be8dcb20db183c49d493d927a31240be8dcb0c1e37244a4c6610cf924f649e816d02ee05cc5de89491b8218243d480771892197c0be8dcb0c1e1c1497884a9261a370c3aa8743215241b41dc878b1b1e43446e48dcd0ed2198438d87c30b994c362d18dc8a5e315f427588e311de37242d1859d28ad07ae30785cd03d6173a972c7c71b394af601e80410b9d4ade0ee92a580ba1802693c4bb0b9907ae0c987c7285607aa4a4c93d0b4a37224a1c5fb0a0124f6624817d1b96183c6e4893b8cc219e249cc1d7004924de2c087430a4e157c47988ec926b1ef49c549338cd2516a497c66b1a4d24ae170934a8a1719cc28549298b624af2490c65f27b109f6364827c923f09c4986491b84e24cca48cc267268d22c613892f084d709ac458491785ae4b9248ac611256d08c63358230853b099c14e491384de4a921f7c26b07dd0fb613583ec87e309ac1f843eb84d60faa150c26705410a9613382a4853f099c14f431384d20c4a188c26906210c561348314862f09a418b44ad893e12b2257c49f095d12c624f84b084f7099413d428184ca0a022b0c6690ac117162d885c48b8316c42e042358cd608d2116c66b045908ce33582328acb19a42b2455f8cd2157a2b1c6690ac509fe132827e84f3099413c48579236215a412c9351049217649a885c907324d441c48c1926a2302411c93d1045244649e893291af24f446b4881927a2202478c92f11e1215649788548bc724e42f148b5927222d242dc94310b506164a1818491df250c47748eb929223aa462c94911892346468892891bf234446f484d9232213241ec91910791f6649587d8918724ac461485f9256217a40fc93b103d232e49d88ca908f24ec42347d9926e1f6234ac91f0d29243e49086948c63245c318490d922a18c2485c9130c6123ae487863090b7244431845e3921a178a417c90b0bc5) (q (ReplayFast.packedGroup 6 0x892508cc450a01070622d92ba8377070400681ba940307243dc93a28a3b1bcc16041eb8a3a01b450081eb1bd62efc1288ccd04b22c545088de89427002c04d4a118cbe08245088a130c2a4e646d287dd1b7236ac40094a710ea21e4435894110aa08940688dd70fee198c95687b50cf2373c408857d0b2a01cc3cb938d1bbd07ae036851d140236340f58bc5130a260c5e18da58fd24e544018615279107ae036851d14023634128825903d5274e30a93da93a3071c1048607033a19646ce85c511fa241c7708871276e08b20f5c60703d627444e98cd3089e331c1059411198a334430a94fc83d754340f5844f1be21854a0541ebaa1a071c303819d1b4a36f40f588ff255a21b46e993cf27a9543658c8b1b27323692a7bc8eb10d136960e382090c0e067432c86150fc21fdc3fd87b50d9a36742e288fd120e3b84438822d2a1a088409a93951036255c4ac94f89b1b36345e18bc50c2a53da6c6c25104b2181c0ce86591b4a334c66893990fba18546c655078f6a503a6d2c607033a196410481c71b4a2c640f592ad1ba6526e039941f9a5607b2502c86b044507ae58c81c7041219643aa80f11bb603442c7874303d62814a0f91229b4b067432c86151b4a502c303819d0cb24e643ee8d8d9b1a526c3fb540b838e0824303819d0cb2545c3aa940b01e23774502858f0e8607ac6f291230b3237526d2cb0f16364e64a838b109b1b23f44838ee110e223fc6638da5162208240e3822d01fa3632a8bc663255a19e46ea857d0b2a01cc6f295158996525aa7fd4ff10d1544e02280eaaa1702e40124a01940237b2a75c3bb029928066f38bc129d6280428e950b0fc2285c50a8ccf03b611546f7939910364ddc6dd86f90c9e4f1c105824513ea0e8c98787b52a0554462b585acaa1753ac500851d00da333c6d6824d162e5444a858dbaaa2307240ce8659041623fc4fa886d0f6a4f3c9cf8d3503da509422e806b00e612a43d4893b1ba153aea758decaa131cbc98e54eb9bce1474115825d14022f0403695091bde53ac3f081c7033a08249ca881b1006285c50a8dbb279223fc2f6861913ea21b422a8dd10f6a4f3c37c87f503da332438880770f5153ae3f0820928223684a7583f309261fec226845107a20f64a87c6f303ba0af2a86c8ff1b7d5426a84950ba73237baa84cdad033a19646dd9507890a24baa82d4810ac94e8e22d8d2c98a318dc33c4c4d87f61ad2625c0b30655311e02d9452988b010498b4b75894e194256dc6db0f9526c6080822c935f01d40a6451d80da314c5ba8c5104a2308c12c8adb0a3a311462a8657136226bc30a87e10fee1fec3da86cd0e02311c62587091992315a623c607038e164403993a30956313433186790b2a523c627451d98aa195c5ba86070b62308c3358adb0c2a315c3ee9399188e200410794a710ea4afc42d940f0ff61ed42e0851d1896164403995048a3b4ab438a8755189a03c43d487430a3a117488755058c2a1f749cc940f0ff6311c3da8701294e4e8c43b84ab11a631342748663099619e42ca8c4eaa071c443fa53c98fd253f49e4940e9b6f0eec07d814c9b1b53bca538d8d1b6e54063b6881aa9ff3b84a5354fd8fc253eea0787fb272a206c3e294f98dda4f1aa7bc985130653d63ee94f3a72a206ca0787fb100a200ca78c6ed0d9a1ad2a77c48901f608caa76d3c7102953ae2f685eb276953a610794a5890e08c2a38c04505311c4e1e682a706051c3638687130d6950de36991b38e521ad286fc3cd092537363f487671991372e403847a9b930e8c3b94dc381fa52942b14dc18e2a1fea6c7c0fd045933269e39394989323642564a019bce181c5e0417d91be2222036cdc900da185c500867d189219840be8dcb1b9a503c3ee87b50ff61c0438a91b296271d9c3b186b4940b163c28780fd045a21d443c88ef11f214b43be8562940337046e4806d04aa3124a1b8b131b860344078824b1992185c5008a050eaa51c43a18dcb1b9a503c3ee87fb0e2a1b3438585a9278e20543b6856b1b1e03ec86f4dc180da372412a8b130c2e4ab46e08c49140228146e58dcd281e1f743fd86cd272a4f1c38586f10f5205f41f192d7078601d40fb90a4a9cf009410a811b04795396104822ea9c7135c30054e18b824f6429754df900223aaa6ec7b903464622a6dc8691dc223cca54d4a9045951860049460a9b34ffc3c0852ca9af1a8c3e644bf8db212faa6ac0af01d5534e2fd8508a9a31bc495154cf83a60812a66c4cd0ae5532e315852ca9930e8496654c7811207449ac54c58a1e23aaa61c5ff0401530602386d9098952fe265890ea97b131436a8550a977091408cc119023e0092489c06112251d76265875ca9731f7440a54b78bf62052a5ac5e90bfa080aa59c7110d6952c636e9316a95f025c96152df885a4b7c21b54ad8bfe0812a55c1cf040952a62f08560a94f12141079462a94b18b411654a3899a16aaa50c7290ea52526305894880df016c181406d80da372c0378dc9293f198c96a549d8bf615ea036c06d162631240378dc3275303c49d453a5895619549d29424a9371ed42e25499808e130a94dc7b12535525e0e380fd03da52569e79466a92702bc07754918bfe08faa47c4cb01fa523ca334d9d9b3a1712a47c8d309d152360cf8d9d2917195c0cf87b90b894e1e0ed9386a913) (ReplayFast.packedGroup 6 0x19c47f8903f2c4e3fbc35f827b10fe248c3ba839b1ed20d9c1cc960f1f8558ae02a82a0ac4f0cc4b1580f70d060e0cb0d83992c4e0d6479f5627ac4e1c8c7ee562b8cde19ccb15962d06c63dec0aa839b025958b6337867106b23ce41cd8774a0c341841ac8f5a9e9b40e41ac8f4cac570cc439e87232c360d9c1cc839b2c4d58a60aa812c9fe3589481f8331081619bc33886ed2c461dd43b7836707320e6c39096271fe23f0c7b486c300aa09ec43f8923053a10fc7f256279ee202ac34183131fba226c361888304f55896b048fb6ac471bb433786710e521dbab10c387196a2be2b0fc6eb05415876338866d1c6d586e33786710ee9586633786710ce6585e66e8e2d01fa2ca2b0ac7251999584e3a586b4ac2302bc094560f80aa1ba415047798cde19c439a86f90ef158360b28300ac1702e43bb5609850619c43368d869a7b19cc3368cbc996b19bc3398cb501fa34f2b03c13f2c05581602b8128ac0719b458256018bea17dc2fc85e71e9d333666683c4abff1be498755fd806209e2afdc66f0ce602e40308130a003400480f8ff505ba3ec2afcc61d0ff557de20c91e8a00357dc80082e11f5557de16c82e71f7957d67fe8fe3070a4012af9c6190c3a027aaf8c42f0b9610b2af7c02b253157b603380610ae957ae397834d2679372639486f90ad63722af4c0312531579e27a92fa999b333418955e587420caaaf1c8df107d578605483690625577e40084850cbe0824a31887510d6231c4a0822508e20cf4408557d8c2e09549e85531953e2a7401252438c2e095c10051d7849a54c28e8c253092145e63d58404a2b7456c8bc91d70826490a8b9c03b02a255f28add15b22e610648e8515b881a103c8ad4ee58b02161477255dd8e521d3aaedc4f70d9e01042624bd98c0a2f62a1ac6cb2869576688291c7068a48e2aebc329065e02cc1b255d580821b3c27b84c2aba70d3c02280f2aba305940b9854cab9f573c22c845b1761573e5ee845d1a9157361e48770ab970e54195509d8792124a849d09d23b246f41699092a13b572c16382df2139572e85982c923f95726007801d01d5571e91191e3066648daae2d1e3222e0cfc91b55c383f20c1a90bc5750ee5442e8e692170672442aae0c177092956fe8f08339222956f621b818b081156ee2df8d82ab2b56ecaca9103067643f2acac33d2b2956ee88c91e506724892adcc3d704a607aaadbc33d24ed56d6005801b037156ce00480150371569e3f382bb057e1d94ad355b1847202dc09355af803e004407955ada4ce487419e9110ab57150c2d555a983f20262ad3c01700324f92ad2c6d70529568e1e98492ab4349942369222ab3f092411f559d873e0aeaacdc0d1029d56661eb849298fb165433c4b418db60a4a570cae101aa033c5a04ae195c2034c63e5597a3c2445419f9234ab2b0d148e15593ab22121461480cf15e5564664180cf1689563e728848519d55636242848319a9562e94e9476ab130e54ac3c73506515616047958381120092aa1c2f905214916675954319e5474e7398ebf07ce3a828e5d29d2ab203aa8aad1cb248a474c20e9154a48b106c20c9174a39749148b6841f2395244e36b82928c4b010c0df42298df2244a10fc21f0c4a08a2ac0c1b7004a128c2e741219032206c3f393c68237048408d8024aaff011cabec0af01d955ee05980ecaaf301242ea5577809201342e755758d4a1aac3b955738d3e003c35881b70f9a4aa2ab8c6990ee5189e43c88f910ee19ac07e84cb0bc6189c2b0556f8eda4aba1a3c3c10e8a0d1aab6c6d30f9955ae30586612acb1734ab292a8aad3085c12e5567a55217340c59565809606daab1c6390c7611f2ab0c00901d9557e37e82c0aabb145c01244b38c1a12caaadc58f01a2441aaacc043008e173a94dc47d253611daaabc2a9074955569f2881aaaa7042c0878024aaa302bc095554fa78e4f9e9ca93e7103155361268496aa97192c2a55549842e0902aa3c5ed0bfa141a088c4d3022215d2aa2d44908dd550e1f38cfaaa8305f4256553f9e0603f45b6553d8ad616aaa9dc03b01d954e6287856297ab067c5ea5537863211daa9ac64b103154ce10c84049b9f07246e7542b833e2e120eac1d903a9157e2c5850f0abe50aaa98c1130481525e3319496aa5f167433f53338396132c2449332a923524433e952d8bd617b49e554918c7618e4a489394aa0b184c2d28680a84319640e49420a9c3082469b54978b4619fa500c19f14014cce0808d2daa0a08d25ecc655095653825eac6571a592e562659496958f2f545638bd9178e2e54999552b900a2052749c7431d2554a631c9394916f22dc210521989060c3c90c55198bda19f2760d5191d81548ea91952b2a524852a95c333067e440aa94c3392209548e8e395232385549e19983412449549619d9238aa470cd487e5521830e077aa8fc0492a3b1b6c14c4ea59d4a546c70a848519b5546e244848319f954662428d208147071c0518d36aa2f012c98b549780e6525a277c4f909de1802a86c6f10dde1802a05c58b27493026303860518114f2632a852d27b217129dbc4ab28494e8e1e983cd0fd9377e23d87ed08ed373e0e38cf29403195c5004db981560db41884dab86a607ca6d2c31908f936361e98364920b0c8435a48b7920a22da666d2ff114d31161058b158cbe)))) (q (q (ReplayFast.packedGroup 6 0x3e8e3388e8a87df1a1c1f74f959fa23cac7c9c6f31f23016c15f4f518e460c4a787c8d32835386e33886731c363c3c7a84f8f8df20aea7bec3871fd50dde1bb8f609ef717dc2fc84549ef3018415c437786ee124a70dc6711d610dde1bb866f0ce63d841eb812d1ee12c0670d80fd163d0dde813866f0ce20ddc1c78775207d0dde1bb8f5107ae58621bbcb0106ee124c7a84e178ce219cc66e8e171c190dde7bc837706da3faa7bccffd07063f8a7bbc66d0ce6097a580c30516023c62797c6430c824efa78acf1505d60b7c7de4f159e5e0b8478a4f3b807a027278cd0011e763ddc7fa82c705be3c6279dd00105863eac7d882cd05ca3ea479d8f149eef0b0c16282d905b63f2c79d8f1e9e330b0c8008fc51e763c627b5c05b05793d8e02d82b896030c141a48b011f9e0b0c7fd901705ca0b9c79390311e77016c79bc6f30579356e822880f20712c067fd82cd202d0c167b095a31ec6190c320830508f60fcc58090269a7b566412e4cb5826a014403c4b018ce219cc6608d430912354a182cf6306d63d843378673060a2c04acc812d15f232d47ba4b0186d619c43398d3d1eea330433780fb020256645804d3d8cde19cc09680b907ae1ddc79b904e86d719c479d8d3d090e356a182cf631ec219bc3388673060a0f5c096877506d63cec1bcc3791ed20e3c7f94379870a0e0c7be436b8ce619bc0968feb1eea588482743059ec60c1406183611ed6409c33786711e760dac1b883791f864b6c7f94f6b8cde19c47fe8fe31e760df4afa92db1f8918ce31985e7084a109c9544f63a13a3d8279cd33b1e853cde79b83791e713cde79b8ffc9ec319c43368edc9eb70af47aac0190d6902360ac808d063603027a8c6711c453d3e029961e9e9b12147584f3986ce0e3c1c58f6b2bf63f1279bc36706f60dd47ba95fb1fa13c3e2438d069dcb1be415e4e998cde19cc0ad812c9b1b11b421d83ec914f10fc14f4353870602ac1894305ac4a5824198840b0cde19c46c683b11d323c3c015827910fe248c182835306ca3d84b118f5b1e720d9c3ba43538662363474c8f0f08165894015827910fe248c44088a72c120c141a98ee506ce19bc33887751e6d3cfe02982a29e6f0cc46c68e991e1e102cb12802b04f221fc4919609060a0d4c79b4ee5878a19bc339813302763b9409683a11e6f1e5c8324ee59ea23df2182c06b076209941af835d1e6e3cfc81f9623060a3b9439496230cde19c4336876f0dc23d3c48b879d1faa150c7c8816d0b553b96b11806b0cde17d433685e71e9a580c073815302ae14247d18ee51af53d3609981470ce619bc0578129009e1ca4338866d0ede1b841508fd50a8654f279fcf3f207d3cde337867306ce3d340578131025a01840a98f9106d23e4a787ce991b1a0ec4b12960908163c3c1af8f3706b93d361b3866f0ce23d3496d8f551ed20da47b34f5586da0dcc7e14f4d9fe60db47be4f3786623d347f98f371eaa0cc47998f7d0d063f8401d866f0cda3d8c831879d2b5641727b1c05b05ee027427e960720b93cce33786731e653d3633786732c463d347f78f2f1ec63ccc7bc4f63ac461a0c79f8fd89e9b3c9c33786731e7e3d8c7a68f33815e3cca7b1c66f0cda150c0b485aa9e9b1e747f68f770d063f5279fc7290cde19c437c876e9e1f3a646c696250662102c7a683531ec23c3cb118f5b0d7e09ec43f89231ec63ce679c8f3f073e1de279cc66f0ce61ba4150804f00aa3ce405c83a102613d8e33786710ce60d9c96d8f3f06e63ce405c8f629e9b3a647a68d8c9ec7015c0984f5582ca3e927a8c66f0ce21cd43ba92cf0ede0e8437086ed1e9e1e4c7bd962b1fb93d3e7ec962b1ef13d363378671207240fc3c987350ede1bb48184f498e4a0c4a799c1512c093a663c58d8d8bea17dc2fc85e71b1a3a64799834b1e9d3d0e02a838d2c3d3cce20596251d323ccc43f88971b1a0cc47a18f4d1fd63d243418f750736413a7a4c3671e920cc405583130e4658041ac904c9e9b0d9c799887f112e248c1988fe90e4a4d3c18980032c3e3d267ba83971fa13d0e20596251d323ccc43f88971b1a0cc433786731ea23facb0d904f269e58a47ba4e999ffa3636b0486430c8219c47a4847d08f60c641f98d8d1e863a64706866f0ce238b47ca8ff5087e3f14afd87791ed64014b0c85591ea93a6674c8ff5087e3f14afd87791ed60e3c8024e998ce219cc67a866f0ce219cc74c81011ed63e540a9812c9b1b19c41a6834b1e9a3d8c6a98d8d1d153d8e338867309123f927a6c6711ec53d26b12960908163d347fd834d06963ccc43f89231e923e3c1b3839107263cfc79c805505393e3e3388f8f1ab636347584f8f8ce23e3c3398fe5998236346834f8f890e3d8e6a18d8d1c453d2633886732a363d2466e8e17890a385a7a4c34b07223cfc21f8f489eab05b47ff4f4d9ff65894198840b0cde19cc7f88f8f1e6621fc49188971e9a3d541c2934f1e763dc41ea812c9eab3d543bd8fee9eab3d5479d82f51fca4d047e14f5587160e3c7e188991ed13cee3388d429e670994198827d04f209ec01580350d7e1b1c36190611e660d647aa8f0f1e76589c7b14f8f86623fa4b07887f04f61b0c7a64f339e663e3c83390572c4f172caed560f8e4a0d9c4918897269e0c4c7b88003072e587c7e74ff1ac4a5824198840b0cde) (ReplayFast.packedGroup 6 0x16d499749378a1e196c49b5019886e10b43d587caa02f01cca7550058b6e129430e87dd0c01400692d910d0a4a49527ffd25b2506106c8f24ffd8d4a1a7438c4a0b8e861d145054ffb8946129ca164ff58c1619842e64fdd894e1aac25286a50b3a3f742ba4ff38946129c33185a30a953fc625184a50d4a1a7430985a50a02140c04a87189fdf0f5c24d4fed81aa25a27cfcf9f28060b5c17191c09fd7198c33e4fe98fba57e27f2c4a30d5e1a7430885cf0b9a06cc3e64fe3894e1aac35785b70046007c10e8fe1901a19427eec1170ee215ca7ecd15522f610348af4fcf8ee215ea7d1c0110d3a3e8617c829494631d845184f9fa19e484c16491ec9efb56fc9104f7b8b1a2f627bad5d706bd3dc633885b7094a28b63f48a2c9edb0bec94f4f6785f63ef2760c20b0bf13a6630785ce962b18742db84a50fc228b60e986009343183c25195290b9d25ce0e793bc837b1ad454486b51ece25cc5248abb004628b44d08b1514e2101c74c8a5d07ce116c0de80110046007c00c860f157a1f749ca86392b0106f64d08a490022008c55981bd033e45b274cc6b51ece25cc0118b15080e2aec5168011003e00643f08abd272a114431c85ed0fee56043e94b158d6a3b0455d4aa183b61152516ca2d152b3b045384a2d849227bc524802308d6101c9d78abd271229724b9cabb094616dc01184a500322a2455e86710fba4e645388801145a094c30e82492bf225cc4e5940f0c0227bc32f820b0f6a074c0fa81f714ba1024aef94a7090a285c43a886b118e25042168b1508de11c4408828301860344186873d0efa1c6c15f8aa106c2140c74c8593079255d2516ca89273229c43ee8011004600644d08a2d13de09349ca89cb12e6206c327820b1eda3dc4a0785ed0c1e18641228ab303722a5404d819d0b2254448404a2d93424e6453887dd041e272c32f8f71281e1fd42f6860f0c322acc38d819d125e121c2428a2d140629727b8c7b50f8e17e45594f6d80e601c454a89fd1ed318646e04f678d6a12545444f618c3a503a78ac2fb0fe93c0e927925d081a479a760d39915793a8e14c83d3052d3a6692e843d241139fe53e84ab150938b65528a9909562ada70dc34106760d14916921b221a246e059891a8a2f113415682af264a4b2c23d410d821a145c2ba4e17abba1d3c39588149b7f132c32e860909560674a1293a111fa23cc2af4d5b8cc2173a690c5cb098927d6a908187001206da321c70b296517e630389f4898f1bb439886b4871f1854a7a437981721cd4af2436ba6ae0eaa098c0470daa131a046d0271ec204c41e8808d0c8619041b58f2f08fa0e4c1c8866f0ce219b43398d2116da3c0c75180fd1ece10fc7b6436b87a219bc338866d0ce634845b68ec11e063a8c07e8f7b072e0e447b4408d811a3dc4098837907a219bc338866d2a7e19c433686731a41023609886430c820c3423e836b011a19c41cb8f7b1f9e405c21f8d5305a60b1c16a8f271f6e3e4c81843798c861904186847d0bee17e47d1845502620e641cb8f71207e0de433786710ce6341c76980fd169d0de633786711b7e3b4a1b5c5f70bf20f345018fa28263023433786430c8219c41c78e2d08fa386c70b8f7b02620dac1ec877506f258647b8436b9c5a190c320838f08fa385c7bd8d5b0c86190423e836b1cfe016c15e86f3202e40c41708fb69cff3edc79382df202d356e71686430c820e3c23e836b011a385c7bd85f70bf211443bc84271cfe0a5436b8d5a9cff00fc8188f2705d6405a098c66f0ce63a6409683d906d604c498788990d2e0a5478a4e178ce219cc70b8fd92a36121c73f41318cde19cc004800b026138b6716866f0ce63dd4096815f1f4138b61c7961d2c363df481f47798de60bb4368829500120af21c7d0270ef2586caf58f71207e0e3c33786712c3238b46dfc5591f3e05dc8164779a04e36fc3a29038871f0e3c1c4903f0ef23f3a6dfc08d0ce2366c04686710ce6334c0468671090e12246df8f2f1b613f6633886731c2e546c67a4dab816636aa7eac73b0d69245e1338916988f059c6234fd180b602627e5c6a106553f1602295a49f8702cc1934fbd8da23eee02282949f634cfcafe4fab8de60aea7d4c83911353e561078d369f271b4417e8f87807e0a5278fc2f71f253c5678a8f1f1f613dde443883d00f13c7e78f82e3203d3d5603e8f2b907a221a3a9c6a10ea50dde17f83e2811b0ddc04683c91ec10ad618e831b056a3d5415f46338df20afa2f3c66f0cda13f40ae85ac860b13f4989410b89fa0272046c493011a042c7d0408d9eee0c140858fa905863eac0469019059a0b947ca408d86ee0c142fb85f90bce09cc1fa901908aa0b6417282b11f763cac3198427084a0234aed8a8520a23e1c2df90468bcf0ddc2fb86710bf2179c229826f05623f0c10181a91f793f0e1bb85f90bee114c158826f0c8619c40fc93d71f7b2a440464fab82163ff27d4cffd20320b9c82442b58d4a0ad40124fa58de60afa31fc05b00ae0ea2085c3770c8619046d28fa51f523e8a046c3770c8618fc33685f90ce6179c12f8261011a080c0d780250636042c06e80c0811b190c31f808c9f530ddc18286430c7e17dc338866d0bf219cc5478f9f1ff6097c130901708a20b941fa8f27011b05940464fa58ce22a427d1c6710ce63e8c7a6cf4d1a0d)) (q (ReplayFast.packedGroup 6 0x5c2e37c8772ae131b6c3e95707868643f2b82c7df0ff535ae00886b496072c0c0398d6aae07012414c57018e121feab7fcb0700e635bab79c76d2de55bf695a839b2dcd577e28995de9abf34e40808d5eadf7165c0bd41f180e207c2b7cc60f272507c622e81f0a5e3006400f84a5024e15d2118c8f31dc203f411982310bc24bc2ad3c59b2b4d5a260229688adef4b7c1854b758b6e2dd256dcadb08595bd609a9116aabb09ccaae56f3822e165cb78c5130aed52a642f88da8c5f0aa4a75462b91e63b84317862b29515bbe25e85ce8247150c29b8572823b047409156ed91ae2492b75c0fd1b87370c2f08564add303ec80b54a5841e5292b73c5130b2653329efc6b525964f7ab72c50f2dc703f4a5454a581f65292a31c4890412518ab70d50d0e3152b62f594aca8eb4c94a3a8024adbf06742e256dd801e00840db56dba552175430692faaceb0f3cb3a56d98daa4c5ab6bc69b080d5b5619d9194ada700ac361827eada3062cb67c049037d34860258d20ad9b173c9c592a8a9eb06a4a7a56af87965abab65c3f32a6d5b261678f4e8563077415856c784e609c423b56c580c20afab61c6d50da61732b60c04303715afe47d887d04591f562c284cb02021f52b5ec6d50ea15aee3a291a6ad730a0c18c835ead6f165c10656b58d5a1d423eac4870ec234b23e0c4cb0fa91ece3e087b2a33b1d548ce56b3a89211c2b58c05700495abe18c835cad5b03442558928ad5700ac13f54f5843253d2a5ed4bd0a9918863108224ad53023c0d781fcad4f197406a8224ad4b4a440a65673ace608c2b51c69d00495a8628985970aa15a7e06a90f8ad3b033c112569b80c2049ab4cd55901d952fe2bf94bea8b727dca2d5697854e5a563f48454980b165433d4acf89763fd2158c7e905612b2e56585890b223012565cacb0b0a2b3a9a9c5cf26a64aa2b49c47708fa1f8c0c78404a9b703f428794db04495a460688bbd27495a3e18c9562ad1b216448345618a1e1582b45c7eb28b95a261a795f4ad0f1d1c87c566d8c2659b228cc7390a315a16936852522295a0e1dd8bc88ac3160c2b056818be22052b3fc6970ee54d163059344acfb184c26685990a0559ee427814cacf3064c6ad56778c165564b21549589965252508c599099a184c50893acaceb0a9c1805673a522052ab38cb1310295486335850f01fa160ca90822d0bba59be42d8874acdb166433c566b8d961c5ab34c91700a6222a80cc4370da64062b33c82d112554e62c081012a7159962c08101046a5204a9c490f8a1e23cc47585dd121d535e34b94d6acc74754920841322ed598634e86af0f99597e37e82beac5b1a5cb164fe18d5e1aac2538fe081eb0c0407a830aacbb1a9415e4fcf8d4a129435584a71f9d596e0579654acb30be4b105657869a1d52b2ac057024d594e22a844d0fca101a568cbad00ea2b42a58c04d296159460248296ac9f13f438e564d809257dab25c283086d56f6ade842eac9302bc09356478316101ab22c2b90576019437e56438c164d149c58d5aac830af40328450ac7f02fc197452f84da09c41ae452b8a561884297563d85060d72b1dd5ab0cf9369e2798da685630ac422b5639831611eab1bc80708f958d607d83bb029558ce36b8296ac631cbc3a7562f8d961c5cb16c6a10e9d12461e48490ac5717ac2f68450ac5303f42b0562780ae0262846d08d233958961ad8754ac471a6435487caac431b6c1aa8fbaa11b454c0f3908cac3b0d5c3aa5619889a11540eb8406ac1f071c6c756098fd2206ab03c3590ea9580e3d5959cac031b4c36a85d4abf71cbc19455f78dae0a62afac0b301dd579618f847cabc31b6c14b55df89a615eaaebc66f099a407a1d6c0b90759048e091802480df01bc18555d3890e3e52ae5c5eb0aa901be037809aa947141ca518504ab7f08b407b857aab5717aca0055a98daa545aad3c4cd02195696179959f80b60272acec6db0f9956062bb857b099a16ba970c671100e4b8423e50a9a5521834854555d84da10b2aa1c30f08e154fe1448436aa731d84a9c55258012002c09353ad8c2616649d655218a1e03f411694810ac1532e31194ca86370f1c153893906360e92a8fd267244a11b4926551b894a16dc30040dd81ba038c012551987221152a7ac3f9032307340c854ef8bca17cc10054c38bd6530aa75c1d100d152ce139826f08a55236919923d0b7e4592a45d17d24c216fc935542d8a12140c041c6cf262d02062d8865510b5000604080010105508e3f481d31405502e21b842d0f561022a01c241048618eca8c53d7822e166ca2c53c18fd21f8c20253bf822e1db42bc53bd8b3a19ec2f485ed0aea193411e53b78caa4eda7adc26f1eb52f563dc8bd4a74b1974a1153a18c0e52329abc60528154cbe30293a486ef05d41bb52db866a5782909c7e92b4d47b601e95a8a2f71074afb45b386665492288c1cb29dd06162d981848943128428850058ce24012690c6d91a41311e1798c46a2bf1bb49b450cf8df2567263ec66318f9419e0e7959ea0cb1cd4ae550638166574a830c03f2a85417630a940ea0af181ca45427d84ca09f2458c39f1161356e3058d5aa0a30944a48504f8856547a826c3fb2781412696b89ff0ad2411e37b8772a08b074c921502d8af215dc269955c8a2f0fcc14482870a2d409e12b8948a03f) (q (ReplayFast.packedGroup 6 0x5ceab70c6d12dc15ec636d96508803109420057af84e609bc226572b8d7a5caabd6c2172c6d000e37587250702000a48cc923112e4a543448918af5717d42f485fd0bde543417f84f10e355ea6911920506fe4502bd3c6cb0e9d5e9624983992c114b0604b92c0af47548c1ae806cad57401454854c3a98652b40c9806b265d4ee60f58498a6bf16e42034e07969a0eec7104d9b877e0f0457d4d999b2e33aa05dc0bb0255365e3dc8d1a945b19c45164d9583a24a926c9c69726bd3646b1193629b173b5c3dc8e5c99871b1cb554c4388da0df42218e06976b1804962904690cb365c4328bb51b36095c03648659b2e21940364b0b8fc24dfa432c1e11b36096412881eb1616330c62189ff038e36446cc8d8b03c2366c0f589ff0afa310c1288cc30412071c12c8b0b0c2a18240398d950b2a21946c94d8b988607846cd81eb0326066c9a287c71b15365658580730c12071c6ca8d8f291e189c38093b89b2336442cc859f1b2a23bc6c94d9b9b325c8c6cd5527a6f25cc4ac38814a6bb1c6c38c87e126b91dfea93877b8efe49d43bd9276aa4f49e493e8791250116cebd195270b664852bd1d1c723ca0cdc8e157a1801a1022bcfc2d321115e7616f82d323755e6e376872903795e6690182c723c1512e8bb944b24bd105620a84110836473220ad1d5082a4902bcbc2fb11c95e5617d871aabcb009499295e4ae4b1fa4b929388adef19c43f486010c8e4e52696c4cb0b0e03f469656edabf21b347b0408583a6080c22a808501265ccaa06c659281950ce2c496ea848f091ca19423d8c3a1f740e7867304964fac31a86390c761804a5c930b047957a6125968aa6775bb43834f3f80563cfc99d9298aa871b0c1a295e8a69709441204c058fc211425b4c08f035e0a1cb7b4b678cc630125b2c361269610c24b7c4872ba65124aa1496d96ce25bc4b68b6516d15e4e40d940f272a1fec3b486cd278d5e4604e8202af1f06fc10155438416550a23cc80108f15e366e286b4af171654b7853b58fc24ed2bc4c06705795e1e32f93f096cb0e3c5b257858c2a1f743f957838be617941015781a57a5b32bbfc661257a590abbec7c52ef71b2c3fa40e181c203a401253f983b64c8e11f93f904893f569918918980f1f7440d4b55873a1bcc9874b038b6e16e432286471fa92b465688b0300ee01c45aa4ad195a2301abbcc51f09ba12b2b45c6170d0152a6277871ca593467c2369194a2ff074c30d968a9e731c8c18a485fa5920afc032860090533ce413f441f8af616a220bc013001602720d3c3511f25032e065915723d2105c8e640cb819645bc20a91888197107c20992508193004c0058098818f031c01a803922fd031e8ab803723bd001e20f85bf04ca1b1424f80c90502031c003882911be217c45580d5034d031e06380cb2952069a064c5bf093e21fc4428887103e217c46e81a7019222aa0d2c18303495dde363841f006a09fabadc02d2eb601f2bbac0ab269e041c426889eaee71afc13f5771858e09fa001c2a100060c4abb7d57f22e6140abb6c64f04895dae1279504a0db1694836576984aa4faa9f1c60927c5138e3c184e2aecf095c9f556e591e63b8410496e4a77b16749de54a9a95212c2a51d763294616ba267c4cf0a0d5d9600f801101dd5d8e30c86150b5d5d8600a801b02555d7e1d182290df204b4aba87750ee64ddc34c93c6aebb1a9434e81bcaeb73cac13e4e979d2e3adc9d78e6caeb302e4197575786160c0c02d82c0aeab085ca0092af0bfe0de412240018d7a137c00095e3abc612b2b19d63306c20a429e5c249039e1f749e556a384da5a8c14b5753807e5d463688296ae9f02e4193574d8f56100aba5c20f0396121411a565188565942ba4c051004e04d403e57478d7a245cba2c4ad2e0f235c44655d9abb25c1a2edc5db0bc213a21d6c329075a0cb22e8c6110ba1229e16688a6ae871cdc1965741a4a247a4206925e9d470f9c22c92409ad709b46b58ea294071f84501573f8fd2183ca79573d8ae615dc2698126ae771f4c74c87ccae7300fc7515737814e036ab9ac05506e60a828ecc05b05de027a8e2d1c523b20b448dc55d9ae6a576419f9118ae6b0d141a09104ae0f4794b8395d8ae671bf4a7157318e6e0ca2b71c19b125d4ffe4798ee12dc5158e287858301fe158ca0c93feae5f06240db572d8b6a16e43e950178b22405a2adc5dd0ab6216aa6cd3790fd20cbc39b8814a77b04549de824f0c6e18ec2ba85fd047923be287858301fa19740688209045a5afc43a887911de2154a6c4243839e092c121572b89be12b2b94c0ab06215c9e39c832a95b72b6c2185725a5564e52b91c6150cfa18e49cb53d381e24f4ab20c44d0d461f94b20572183ba1142b8fc19d125d56fe0e185fd2b7d294e529971d83a61f84a59571b8fd25402b8cc70f0e124f1ab75c8f31dc25baa6e1c0fd1dc223cc40d875b1b855c5e00b801d024d349e3e1860f1a4d4ef612793bca76f18149db563f8e7258fa15ac26f0569157e265855e8a2f09b428b51cb8b6a472aab9c0212ae5189e2c38626838307240e0475d8b0e1d72b8ac7e9199136763038d9c9b7f16046df45558aaa1feab5ed6bd0a995276a4e881a8e77145439d57138e2a141ab88c4272e1f1eac3e947038bd21c0a715c0fd01f638aab5fc0fd2d7e158ab86c2f507c1) (ReplayFast.packedGroup 6 0x54142ce8dd51bca157c9ab470988821ed450a825904a207ac4ff87c70afa23843848c57178a2c6c6698da31bba082432f80d11242238e437887111e2251c3a194cb10211c260f587c70f7a1f0c50a89ff0cc216d412886150cda1f743fd870911c6255e00796dd2c85238e50a81eb0f8e19b412885b50cc227fc3e187bd0c2a1f743fd8709071e008c00881b72c851c263ee84ef09e61c24b9d96dd13ea061cb8a8011036d238650a81eb13fe15f422087c704a2096430a92ad18fa36c49cc88e312ae23845048a071996367c6da973f275e36a2470ca150c2a1f743fd87010c1201cc4708c23189e071ca474957a73225644ab8b0d15da2c44b9f93af161d238e9cc898513062e2c5db8bbb2e7e4ebc5dc48e1942a18543ee87fb0e0223845068a0f071d2386304941b11c2238c6e1886b198a5e1c6634db198ae2f1458d8cd31b4637546f2860900e6066ca8a4441942a185482e89d30fea315c6d88701233a1c546ea932f178a0724304935704b209440f58b1b19a61984220859100e6523c95d5357942a185498689490cfa37ac331819d1bba4d5c6df80731bca167458d532f942a41743fa919d0e2a375412b9767204e4c343318deb0afa530c6ee519d942a417430a87f70fbe1fd438089d31b624ff43d495b91bd6467412b976724864c341028663032615f403584fd1bba4cbc6ea519d942a18545e2845d03d619f43318ddd0e864672adcc9ff1fea1b3c279871aaa5b0e4cba74207840e12026f7cf932179285650a8dee9a5334a40f64f6d9eda10baa42c40708a147f601e94849bdb1e5492d4de780ee42ba6f0d291202d3746a9694f29b7734a469a4da1805a5caa667c3bb01a259ca50aca151bd933262e78c2d8f8e06da58bc0190046077ca8d48b78f72067c82b845b116d285650a87dd26fa60e48fe806c942f1c44a7c4a15942e28543ee8b171ba22f066d69394962f30b443298391782332458b8c07273236ec50b8a150fba19c49ca86390c9e201440195b91bc21d9c5898901126a1b346d08de703d61fec82b952d11fa333c77094a4ab731644432875b099603fc2b288fb10b2405aa0cc60f0ff54ee603984cb01fe161c0a694190ac936b63ee86192e321fea664ca17142a1f746168cc90d2e1a8c9dc87d30c1e1fec38586ed103a5cfc6d653b980da1f1cc1c91fd83d61252664ca17142a1f748fe87c5199147f69dc87a9185a219450b8a1500da0ee48fe87dd0ce2301c9ca84950c72193c49a95b8a3fb36843d498391782117c91651f1a3fa0b748f853b980da1f74c1c83d92fba1fec30793b8afbb285c50a97dcb07337b43ee95f9142a285ca0b97dd8d9a53e2ba6d79d213536b63d48dad1b7621946d0974d23ef10e414d845907ce5f748fb54f98fba301ca7c9394985b30b450b8a151bda5ef63ee97bc985b60e43f496092f5e01b450b8ded2e7e5e4c0f585ed185a1262c1cca15142e36b45e081c900da37b49cc87dd1b76301cbc995010eb618643078de11ba207aca968499199e0f4410784851a5a2c5ac1bd1f3226e0dfc90a5835a6160912beec6711f1e5f74b22583380961302c18c1c903e160be32f96e2b05b0aec7c786fb103521ee43d94a696eb007c011821d16e960ae1049410b05301dc0ce932eb04f1c7497191b0b04b01c4a18552f84b254bab3dc0fd2dd659eac11c24d27755c7e32c971eb0431974a6d52bb98fa37922ecc209038e4aea051c209014511162ec8444b03f0dfc02a929502062134449581d8e524d8ac0dd73d0259369e29e8da6b03358243f483992c31605e3679498b02b0e64772581380f2164403f581183ce00a403f580f82de14f4078580d84d202ac028881eb01718442e6580982ce03c2c03c03b02ce5352c02c4df005a1d1cba358038f1e4692998c0372661600602986e905ae0a8abffc09b2ffb004c07557fb88721022bfcc03b082e03aa9eec2f527b94d860579360afef237c41f807eafdf5fbc87a56d5adaa469abfac5bd0f753e8601f8fa0afe7009c290972a96a314840a18b5096ff465419c9190959b1aa43e94ac1959a034c06a8ac0959b2b340678b7eafe30cc43aa97ee96bb2d7406780d3193d5fbe8d3833d23292d765ae80d515d15fb61988754a7ff0cc40784621909e21449ff886b0c41539e0e796a92582081410085a9011206a4a7357eb83664d12bf4c3c706b95336309859918a25332bf3c257092951f630c947c9b8318643f08dc0afcb1b24257817d82fa09f2abcc04d2af15f8e9dd864f26ed176e1318261039e51ca119c5911b6e03ec42788531dc2234c2ed8232afc31f8430e9429265a1fdabefc4cb0b0e1592beec647297150960ce9424afb7183ca0747d984b24b5225bc6610c161f1c7fa84b70fb15f6632c96deaa6b1db4a4ed53529395be63e396f8afaf00ec04d97d5802603b2be9c6632fa316542a657cf8cb2067411057cd8c2a094434057cb9b4e1fd2b45c2552d155f261cd83e0a9871fd4a0b87012985023e0478202af8f1f1c2e857c588ee11f410c9178af87064c9f754db841203442c194daaf835b9443457bfa94a21cc62257bd8c3a5e4abddc7bd0f8627dabdcc1132a9159c630c87dd281e1fec3e287bf2e3259c2bdbc6190ff512de36787f281cb193431d85a1096e03942a657b58a7a55fabd9c56b0ee9594636d965108ee558c21387ab111e))))) (q (q (q (ReplayFast.packedGroup 6 0x4401181b908d6007c00c893b0cc64b541288129054d24ee4f289c304a206748a846538c2a09649e889e520a22a920f8c61513c2264c6de89e713822954542865314fa07c44b3824f27a107c630381c9033a082c25188ff0bf221b43da93cf130607b40f88a7900d624ec4fc465393ce2a142d889931382067432c820b004600440dc86690a1e194c4b393ef29be21a2329c51b033a1aac34e874f0b021d0c6df918d0b4a29e2196c0ad065a2aa44f38a990ca626744a8897d0cae536a329ca990a1e19b432981c713ce083c11586150cda1f745558b170c72274cb0486790f6a1d6c2be96bf12da17e44a94653803e008c115846b043a083c2db88011fc2194c4b4897a9533279c11582590fb2541431c8aab15322692555c6150cda1f748438b169533273c55b8dbf15312aa610789931002196c4b48967045611ac54887dd272a206c31c875b13ce41b46698a849537279c5424969838e5482196c20f045611ac056801f003225a409980fd02522a6c1538993038e16246c7887911f221549568aa8854f198c30a866d0d5616dc011801f0d4a1a74956821d1fc21f7458b96090ff655d438d83cd2b460a9c19683a4953725a410780110046007c00c8997038e363c4f389c310ea54c4502c65f033a28124b4c0110d56008c00f869d00322a6c4cb8969129206e44e1874f2a620674a23880f22a52a6e30a866315562a6c4b34aab8cc608ac30a866d08d616dc011801f25aa096410e89e712a625444b68fe12a0e511a4b4ca7d04b225a2554ca79099601cc2b2878b02992a6e2d186788b8323b447e8527101e1702540c66327d529a60e7900494af128c00880230c1e199466485cc8bbb19a442d85dd2c51290e2fc8a0f8f6a41724f3c4a30022008c6ad8c2d1fe927163f086729333183c3e385d2815b02b454047278f8e1c9a4b5c6110b9d25363308fe4815b02b455647278c222eea209d1551fb2103c20991da8ce719b430a951a8943076c602449d85fa5d4a056c49d14ae02b434e86af1b6a1f4c4e98aaa893b02b46da80110d5e008c34e8aab037e12744cc92430fa64ff224ecdb5155202b45008a4283431abc34e87d31ec103e6b6a9190815b36d455489c50ce6279c0568aab0cda274c58a87b5288e2662056c67313ce374c5348a57090a27146da8aa90d561a74b8f89990c3a02b44b582531fde283c55593d11536282cad787572d3d02b633989e71ba629a452b8485138a36d45548801039619ac10586590b62253424e801f003204cc094822f10ea21ac463885b11fe4e9423880ad0342065c39384a1104a03e489d4673938a374c534820b1b6a2aa400886af004619cc2048aaf133206e42fc87b508612abe9e58aae8ce71f8433986151555374e9cc8aae9b6b128c6da87c71fea2aaa6dec7e10ce536d66d884a30022008c6ad9027036d19ce33981db2a3536c63578daf8d661a7435586a5037936a630294108c83191c32086009b473b4c3b08e229b3f55dcba84a0d838e28325afc0d5019e2d7a467c16d01e1122e24588cf062d34ee1cb930e99ff4c146984cc38836330a669c937190e334c5fb4937899612ac49b4cd38b62196c2878669033a36fc67f8ea7041253dc47f4cd18db65c42667c3491f41332e2ca867e998f02bcab095508a5323c42944cc58416182425580d1033a24a25e5cbcb174201cc69d4bcb80e201d45e54c57833a066c6ff4c55a82a4a7a418c2670dd620c228ec3010a3a0c2a627d2b7257a0262611c2c7245d2f162b38774978719342a54bc18fd22f025ddc1b30ba52c660d996f895db0e6c1ef4a1591da14b2314c1c711dd11060ed8a0280db110403645e380e603f4a4794670e021fec3eb86270bc618a46c74a0784125f049f749838c124f52036cdf100da21964328441142a260c58c8259292e1d54a2f8dda9307110450a905119a221944c186632ece2bb45e185951bc6281c9568dd2940f03f40e38591292a4f8a4c1c133088221943aa8ddb0e86315407880d1221d219650a898304ae07ac4ff857d092609641d890510882334462a8b1917862eec43283cd0f5211740388daf0fd25824a80875b140d2eee0e38209142a03ec116887910aa405cb1a8dd301a24ab46ed4983892628548288441129237a466889830bd6184c30b94011ba62f0c6de820f177654044328487046a2c64a4b83d91bb631543d492e30b1660a211ac1c701f6378411a4bbb888228544c186171786184c6e9905119a2124c1d88de30b0a2eec6d7845d0f520f641e68b1910ca01cc3b0967a977717b42f590872c12115440283992e15260e2208a15092619f43318c550eaa376c3a18983163254141ec9826977317ac40a4bb78cc65d9a5c5c0d121a52c6e12c849896231674b454b0faaee5472586c7b513a12bb650a89ff03d619fa506c609141301cca474a07acf6378a4fac65927e9261630b8c7c92b34c54b994441888201b22afd11b0efa446225fc19d00e64edcb46959a88832854220855f04ae5d9c813866312b237ac6ee8c57142a1d0c3aa8983163654146ea84bf2809260e09993d292b32854470c2572e451c2610480fb199d157e50a87092e46285430a87090cfa198c329894908821ed462b8bc51bba37ac303819d2dbe23f448388f310e2157c58d80d1043d157e50a89491bd6067430386150cfa198c6ee8653261a) (ReplayFast.packedGroup 6 0x9443a78fe1136526c61e089b09fc303b49d344af89be12ba329c0af02ae15ac03086529fbb201c9f345df870e5dd2003c035000d156e2ef855a9fb300b4ba34001805a00027e7c26f2ebd2a6601c8a98996b009c65a49cf8c12273a317c0890c5d3f1601c97e49ecf074cb4a4df18c0e50926f5c60b2efd37a63f495269bcb1b04bbc4de38fba5bb255fc6c9157d2a0619b8a809bc30d44a844cc385be330a6eec7291a61376e0ab97b49bab0544b2d4dd38c0e5f626e6c6c5266136f601f91d896eb129c5ba4db59f9e0202693cfdd0101334e1aa8f668a330d6c7e240bf817e1462664c0bf2e4d30b63328d2698473fec04042b7af5e0ada487c669121d2eee6e69608972b16dc7f04b8b84364b825bad2f101012b363309676957f00e4258487390e64e9250dc7dd2dda3fa430e9395180e18e4bb38a1b0eda020452397929437286c50c94f895771f7c37995f8956f1a5c35187df0e162ad6a0c87d29413071c5044aaf84125a72556c2b308a92aae01d94d495535764552c36500d92a66364954104f92a5602d981495230e8caff46c38d864a62540c36d01563d4253ac6652ddd29ce2d48feb0b5929865398a61238a0b3416a91c894e729cc8f882d905c247d2539d1b9236e0b9c8de4a61858a0b2c6114a5f94be0b1c16f90a10efa427a52fca5f23821df48df4a5f85a642543be9096949f1a645664a31a1ce43cc20890e493e71b0caf749f18742582a4f5c1db2ca5279652685ff1039278e1e396b88c471db4092949c888b187412494aa81470f9c242820f0396116cb7180a30c4611124e7c587172927360678fec938b185c12d49b1819e052a4d2c5ff2801263e833863b2ecd26062e6842b0b9d25eeb3081b70ba9176e2518011004606dcb3085d28a4f176caa442a7842e50042ff9322815b409c4f34081815a2604153808113ba4e644f940ad931e02b44d88a90815b263c15393991b6202b40e181cb138a2982056c98f054e4e646d889cf130202b40088023003e00644e687d92ece04a44bd89a513ce03f429381b92251273625186ab0d3a19843318aa50e9e1d0c477897b04b2541471691ac931f020453a8db1054e0204532898111c2258e3ee8673137a008c00c81df131e2aac4f389d30c7229b43da87d913a2258a4e1c6070cb221d495f8a0f2dbd26064c082a71b622734828897b139a1a74355825125aa198c3a78011003e03b482889c3274e273a4e6c081139926061538081152a020430a824f27a2270c4c089cd95224e645324981849e1a74355861527a21d3c04080ad09461a948288a750ede54144c097b914621d0c94649c3954a414453e49b1a7320a9a2b2c14d0f0e15924d1c705283525363328e988a4f066c2938a4e854f2534153899d9b62128c25386ab0d3a168c7f98663133a15324a6cdb113460a9c12a8ff1152e2a8c25186ab0d3a25343a78743280a2ad24d4c1c7041226c24d1c0ad054e36c44e689a315462a347f88a971b7e243455a42a7951a2aec00c801f054e04a48288abe854f02b40408a7312ee2aec4d482a7134627344d089f1038e0824116887911f223bc55f8aa3255a4abc54b875b2fbd26a607b80fd13e2268610b934a854f36c405689a113e2006400f812913522a044e689770022007c1538aa29353095c54649a1810229cc9c18aba854f03b4153490d84b22522040c081139a197c1058801121a02b433486ab0d5e16dc35984a50d4a1a740de8abf20a227c44d08ab50b6226a44d197670c2e198c5168aa314be143cb3794a6935316c432f820b100219a40ce88ff10d23b8447585dd0a1e25dc5518259292d26862518949129a356c12c89a3032625dc47f88691dc217724cec0e70ea126061279497129238b24bec24f292d255632e969092a7143c2bf865d2d4e03545de493b9ab6413c7fa47d5841e1f52486c0811519242e9bb81db2ed9195603986550c3229e232ac4a3094a01ac039971314f1194e1d1812a8bbb083cb0745278946064c0ce8999156d0cb60088023065a4e040db441388b60f9c8b6432d8fba2682113c7b9082507c6aca806c810336c4056866903e2020411389672afa095453e850f0b021d0c4e0880104160cb44a48a84865b196c2d8890d11e2149c255950514f1089e11389e1039e5aaa113c66d162a295407e974b10f223e443a820f1002089c53e850f0b06196c2ee4227900219b458a8a5501fa5d2c43a8941090a072c10796ab0bfe505c4e092ad0f6a197c53c88110efa34b2040c1f101025d9c33188e1154902060f897670c76419c3368b15015a19a4287822711c220044e7820b010221d44f994a714c10a9e07e8b8a844f409c4708ab683e302b419681f113ce089c4f59051156d089e056832d03e20a9c329850f0a3600444f38023037219b42358669003e16c432a822704a209644d480ed12aa082c0ce858301a24fbc87688690cea23ac3ff8b74844f0a9c32a85b1015a0cb40f886530a1e19a498682271352082c0ce88010c62242c438939f274a4edc4aa85a513c5089e056832d03e20a9c329801113ce008c0dc9051139e200432a85b10a1e146c33486ab0d3a082c318890b10e24e7c3a7819d0caa181ca12820b044e14948c24653930241444d242a7815a0cb40f889e712760a9c4cb8653130124ee4f58a9f0ca70944a4f42a7815a0cb40f889e70ca6)) (q (ReplayFast.packedGroup 6 0x1b4435a4371859a0b9c7eb431184d63f9c13883b101860c44198843706ca22bc37086f908160dc43438fb486e321fc4918fcd204a0dc4453431184d63f9c39a8271076210b421b868b07e622c43c38311067e3ed23c3c5b90b6e53c2345c5b90b7617c42f9958708120e7c22a4311860629843d4426b84d609cc1888335061a0ec4061868b177e439c3cd8f8c8d171e1c0618db90d1609ac1398311061a0ec42138bad05060d8487385e50be21fe42da90431e2240bc81482e72b753c462da94b125ee14ec27986929b7309ac1398311061a0ec40618bad06c2439c3cd901c8f0f0cd41868786999b1364383468b866a0c341d880c30d162efa459c5211fc91a2e345902a8f0f0ec406190e48d1709ac139831121ce1e74817426b84d6402a188c26b06221e2c808431186223334213833501520c342da8fcd207a410c80a82cd0f0e288c8178f230d16576c8144311999a09ac2058311066a02a48088fc71f5a3d241628fb086230cd4054840b06223f047d78fa706de3d24375889b104e229c7dc4311866a00c4188887f0d0e22cc13c4311866a02a42dc85bb1246225c7a490231fbe0b641b492db06221a2423597fb053d3336135900b081633346dc8335015240f480a8fb51e924cfc3434db9884e410a666c26f061a16e42db85b50f36333481786f305e21b443458b030d6a40a4a58874b25d933363da84368f0f1e1c81e4bbf86c201b2459c2c51f9122be2dc85b7286d09ae135846d204922761778f6a905717c42f984508d2740bc3c9903488671bac14f43f18c8e5a021f6c28d00d909ae135901485030a2c036426b87ca0cd4054830d04d2030c20586490c8a16dc2dd828107da21fc3438f83005e060c21983f104d61a4c3478439087a10ec18a889b104a013c7e6826f0df208a415f80c1004a0a1c7dc443384d222cc415889d1e720c5418887210d220d9c1b4882d009e3f342dc85b704de1be415e86b5051210cc3698fbe91431be435a43ed912e219c18a83111b721a3c1b483ed07e210e40c18f6504523dfa140d03d066a02a47a4889b177e0a047c1468780620b6413c4281915e220c19a80a904d2102c017818304d60fc421c843d08761a1c3498281104a013c4508fb8977f1e1c81748a191420bc47e648a19f4a3f32345c68b0952030c3688fe70c8a16d431a83b1066a22842a98bbf199a3cc42928f13052a375c02485bf1e213c4e0618360999b030c7f3833507620d840618635095219142a985b5052a1ea402482e51f0243cc8104bbf9fce0a0c5d6c33500d922867f383350d161b1424f80a904da16d42f985e521ce2eb416182f105063c4c45081930b7e080c5df81e71999228617882c31fce0cd4054903d0e4a3d244508f351e223c5c21288310f463c6a79ac335015205047c54f139e3a408c5118fc8975b4054345826d21ce3f9c5d683351e263cd40a080a9207a3e2e1b796149e6b3f9c19a80a908163cd47888f49084a226c78d88af0f4636347944f1385ca3c8a5d6c5bf175933360f58f12975b064c2f285f3040616d480a8f2320a60b945d6468b9fce09b47c982fd066246f41ab90e70d163fe47c5851b0a4233348154f8b815222ac46a88971e9240f2345d1bd1f260d5c362849f237e146c2908ff90f6a416c7c9833105fa00fc34584251f16333627e962d19651a2e7f380a90be217cc8db8f491136209c450872506de09a47e9868b0f46401c7e3900d059a13f466682a10266013c04e4fd3923a20c43708fd309fa32ca82dc26d21ce0bf42f885e520b61fdcb2751bfa37a3e4c17e80331fce02a48df4f4986de3d228dfc26d21ce0d5c19886c5093e1b441348f831ff240f4212836f0e4a402c18987a31136236448e84ad0dc2136438d51bd901e40d28dcc5f10be646de2288f1ea3671b6c8cec7fb0fa1463628085432c4945ee141806c9a9b0b3421e8d4ca2db16d42dd85f30bca5e3a8aac5b50b765b3a8a9c36707c144a63749734a2430dd4b64510f8c6a179433c50e78dda439a879c5bf0a4a375a7ecc4df1fb143b60b58262a1cf16e42db86cb236543961ae806ca1a71ca43b950a18a86581a84fc051027601f284bc05507120a7284ac03b0b6e16ec05796b0a0ab16d42dd96c0a0a73e0c0f38f22a04f15647a18893109a041a7fdd239220a0cf490a4ff3a5f65ec42e64fed8a4a414a7f5c6970d321dc27f2c52320a93f869488db69b97006400f81268e13163c3844b5189ba2d422b6c66f0bde15b4328441ba89645ec8ab841b23112cbe3dc8ca8882b1054ba04a958b1e162c5974a2f8ee24dec9a84a299e5601fa513c59504c128961c08f4e930b261412d4a238e4a0e047a79301062528861798a949367446c8f383452501261e0c581b892b7085c6e54673810236c43398a270b2a198c33f80811b6219cc51385950946129c331854d094a4b4c7f0815316ea41445114673945e3f947f08db10fba19cc4c38a2512b628a40568a22930f020425184a7003e4ac4b3e823b02b259524adcfe11b621d0c34e86ab0a361d3c7f280810946162c255928b0b3a256c511939904ae28844d98cc5130d3f9651787430d3a1aac28d874f1b6202042518011003e25249868a290b3a16644d980ed12b6289406884ab22413f866d880810022129c35584a5003e1a9434e80190ee236d46938573024e256c2ca8a271446) (q (ReplayFast.packedGroup 6 0x178645b89b50fba201c3278671137233e49e58c0717e217849dd8e7d1402476475c45e1900e22dc9e58bf1180e089c32f824d16861f7440387ff0ce236b48ec8eb31d7218242c880730f72415c9d08903273e1784473894509d21e3c40849b9871e22da4dac807136a3ab24dbd1db0f861fca4dac807116e2994531838e916f201c75788071ca2089c4038639116e5d9c75f48b7900e192c5f98ebf0336414467d8209038e2484434886d1dc24f3c9cf822d20ae03dc75d890d168a03f44c18eb725623ad2113c8071376320445b82270929132626496088403200c40381d32712591c1004227916e200c402822704a626f44dc89b5136e2b7c4e38fe914365c643808643090e319c82d8c30938f31ac4dcc227137a4ebc4dc89bb195926e640186391ec23fa436687d3239247c4b8e89b8937b193c45b822720ce26ec6134227844e2e0c4ddc8b7044e201c31c90512ece2dc45bb8b7b170a02b49d78b78916f323c1138b7d138226fc45b89579006201c78b8402916f22dc61a822716fa31944038c7b138226fc78b8ea318dd22de1138b7d0fba27044df8803100a3e02457c807100a193c12f826303b63d949fc82452556054cbac815f001a58ccbd14227844e273c5978c8d138226fc3ee81e11006201431c92d50c2a36b433c87fb190e190c61a944f08be379a196c45b115d089e4e78c07065a2cbc4dd87dd0ce2089c35286a7071e22da113c9cf180e0cb44e78b2f044e26ec3ee81e11006201431c8671116e414430a905d203a19e458b87d312ae1dca45bc9cb139231d48ec88b7194d0cb611389cf015a317c4e787dd2f5e582440188072c321be405689cb278e48bc60292ab001a0054597973f194e415c4818855178232544dd864f065a309cc11850b18d22b9a056d7af1006274c1c7901d015a1f4a4ddc807190226ec4de838e865b083cbd787dd03c21ffc24395d310ea231c95f846f20ae0f941968c05245e4f1a4d3cc070fba47d2196c32d138d195e22d8420844f089c82889cf0fba54040408c07165e078440187ff139227dc64b81bb194e195c3dc819f20ae4e7c4a288110e8a1e3c3cb8c53079245ac3669166844f273c3ee95010102301c59781e11006327c11389a713ee325c6538c250c2a404463949a7939e1f74a808c9f165e200c403826f134e4ebcb0c89b8844f2cbc0f088030b7a06ec5ea82730d3e09b43e9822697ab273c3ee950101022f541c78c2697ab200c4e787dd2a02020460389f7165e071c3ee8bd51402117c1c7922f187a5a5c63a4c9f8102273c4038c8113760e3a64bc60f0ed202043ee88030c9e18e433889f7126a46fc9544c73a75e31ca634c0f7202d2cbe63489cf136e26d41c749cf98d6323c4e790511959273e65689cf0f9e07846548b2f1fc9273e6478803100e18e44868fc913fe064c2be8c8318522ba49d7820f18ee1fa4b04875b139e32942cc9501192e43cc63049cf838e5afc4e7850f192e4ab464f52418fd2193cc1181db26b60914bb092aaa02340449ed522f8bda40449fe51f58ce247628f8c803180e3fa46f184c6a3b71b3c36685cc90f7121443d93e0a3b3193c31c860f26fa1fec3768934a39f10648e751c9894640147dfc1f51d3113267b39725271212640c58a2103f902160428fbe8977204c3ad88030c96191c31c867126a6176cb6184bb0aa6030caac821f036e21a40c392a711e6180407b84c8a38b182c32586470c724ab42a99559036e00540c394e2a383082c32e890f10d24fc28dfc6970c8e18e4ab285cd002a061c25c94e28bb718e4ab985db1026200c3e693c72aca1bdc0c3864092af1664589859512ad46f63e78d8b231146de367854aa253003404e50f3890e08d2872c4870e11416e03a8232a0b336b42d650478c72185433c92d50fba20143238671180e44ec11d856b208e1802811c245180e36b4985501d8fba185482e90118d9a1fea806d4f90ff5401e656819b18353fb69a291891952066c60b4fe58b7a06ec8c481a328553f7e58a8f169e233c449024fd7af7658227e9c6d50a9a1d527e4c60b26a53f1e37b84d69ecb193c0ed82450fd23d92042c80710061fa47e381d32966191c338861d162a0e3cb0c93890406098437e808501223daa7e3c1d31f83591c2284fbf9006201c9ce964727113ee630893529f6356849254faf8f723a7270dd0af24be4dac3e6959d0d9a1b4c92a91d524b2496c26f82e31c363f127d6c0230022128c0db8e98847f073c125823e9f4f490422191f8810b18743ee8803100e192c323867104e6100cb238b1503a60e3c9ce820304c205cc0ac946901093e3644786db2e753e2e3fd95f90c2a097a7c0c6432bf13dfe1bf838724113d9622b8a912c113ce61ae8f35aa4601b2798c35f0b6601b278dc6d70da6106a464d6bd0ea921ee43d88c89e2f200c40286470ce2074c30e94291b5a190ca8697e09e27429416b92369e230b8c8dd4db98b764d7a5d6c5950a2651e4a2a48b38c3a4f6a457c3e7248110ce4598fed20b109ae135878b20790dd61ba8432914f0154b33481f868640d23d4c35100d91e1e7da82d920291b8632285b50c6a52c497b84f30aa116de13885b90b6e1cbc36b86b48d170e7c7b5426b84d64052343c2d122510c4602a82671246207c346973484d709ac7f382710e6a0c44343879b205d1a1e2dc85b70dda) (ReplayFast.packedGroup 6 0x115c00a92aa88e3066c22f98248403082c9c294a4819b02141138459019a11c425d861d0402201c4018403099218747f486392ece193c8338803100a27bc67889ed0c865ef465e91f719b1132631c9767275e296c52e91f08977089c22c808508e2033431c97670c9e419c25d8201056512ee31c97670c9e419c32f88070c0618442648f070f72068c2e288fd23a63a8468f88c5090a11e2238c0850c725d9c5238a4923e239ca066c6392ece193c833880308e23d846f187d3239247c4b8e80cd148d11c612986392ece193c833820b1006191c7398d1f16d611c49d78fb91d423c1c3f481d32c1250446d4940d0eb6180c77788692866513478044719006201cb2393890567347c9d78ea0819b27b49d78a5a818b365c8c481a31a35021604284bb0566031452980cd1d0d031604284bb0566031432386710c3a1f740e7860114d2193c5439022818b11640628085275e340a1f4d7b11f19021622c84bb0566031431c93e9010a0fa45298a55071d0fa631c93e9275e277c4f0838e834b1df440840cd8ce23f7a062c4bb056618740f0822708b2082c32f87ff0c7228f451c8a3f1476396c9f497691e2e338c5968e3d090a529c0e5887510f221ac463894111f223fc11293a52d3a11c423c80cd018a39541f492ad18fa394c72b80fd0faa5f7c392875f0626226c42e891d034a1cfc3db881088433c4484d42b388420acc71e8a3b147e2f4c25d87dd044e116410586390aba4b5430a8679148639642ad85692f0a178412d81770b46395470b874324f61e6c91c45e18fba201432781db048a58247eb90488ad30acc51d8a3f0c7212ec3ee855d044e11641058bd3148639642ad94f88abb396c159c56917fe15a425d822708b2082c49082b310da4e7c82b87dd0c72156c76a42b3844e1164210856903361784401880509762a2435a87dd1d0e0acc12f88af03b60abc22a42b3841624844348ee11006201435a819b0cbe201c327864b0ffe3e647ce9151277623acb238d03038e08b4ae98e1f13ee0acc8d484570aba56fc76745e184e609c4b6e916322de11b48be45698976089c22c820b0cbe200c40287ff0ad2066c490886d10e24e7c4a390570bc218c454d905d0f6a1f4c408887d0d6a09b4b6e916f22ee10348ab487d8fba18543fd905d0c722adc3768d9f0efa3c0a318d01d0975178613992ab00460e3a2b4c4bb0c72185433c822708b2082c3ff85690cbe06ec5fe85b1034636a4a068f8517ee21a4956859911d62fe42878bfa8ad326444c989a70975108625d8807044e11644018439080615a41f385e1084218c40dd8bfd034645ba318c6390c2a1f7440189b71322264c603924713ee120c5e444218416066c22d892110da22d4210905c8bc311642b48807100610e4201832d17fd10863da84208ad3396c5e984bb0fba089c22c820b0c2a15a472c943d0bf115a625d86150c7219e496a8a3b147e1f7411384590416197c40189b70ad22cb412d85e11cae301c4fb8df7090603fc82345e19626301a2b4c7ff049e168c2ce8ce31c2e395472b866b294e1d0c287887d206618c22b2c00b28dd12ee76d822708b2082c31c84bb0c2e4fa4bb493eb0cf239742b4859f0b2a17842b28d05275e3a222b2c63910063ee40fa88070c8e19c43f485648bc33b0c6d48ed68ad3191c5a68d051d964ebcc1090e51d123b447108a2d0eda15a4a4e44bb9cba089c22c820b0c7222dc33c867d0afa12ec2ce8c7d0b32096c60086231242381c4378b4d1d863b2c42a80732b3512ee31c84bb255a41b47658b4d0bc23b4225dc639044e116410588b70cf215f433e87ff11e2168c12d8c010336248443693cf273e415c5a68ec31da23b5c4c184bb0392582474448f18afa16a40bb8c010416197c49088691d963b44334820b0a1e4704475878b1fed22de301860b28222ff40dd819b237917863348807044e1164105865f10061ffc2c180d1274a143c434886f121e23ac478875b0a5a203cb049041080656747d99009081a404a2b2c9591f72591c229455b8c1e26da22cc459100e39142ad8ce120a2393a2adc8b7100e116472287dd044e197c31c8209128a5d9c30a87d9015a2f445958e3b038e156c24485e11bea3934a8089c31b1e392a2adc8070c725d9c5e881c70cf208243ff855b1c9223bc3848e4b2a0237d22adcd3710f2215447c8875038e15f42cf8c7d1c8e392c30480731a5a03f42ad85651411251640384591c9d17864038a37146a5cfc71d86390fba183c4db88030912301c4fb8df488b322dc11388070bc2251422c8eab1d5a201c4b08bef0c3a08243ee86390cf25da42be8b3f1b52503475388690b32370c7544459844e22dc2f08945100e25845f7822b1d5a18e496a880714ca200c4028a630fba18744db86b512ae191c338905d1f16504c55b8d9f1e2e07d46aa8e7908b2598a4b0c209100e2484434886d1dc24e7c82b8eab0c1e201c5328a630fba200c31c8c07136e27dc5898e0f13523aa24a2c807044e22dc3ee85e10c722514bb387d9015a185433c857d12c208ac4b1838e92c308244c6896114a260bc490848910d2287c6e1950114cd25164038a6f10062014bae88b723e2089c45b85e10412201c5f8892110d221b46038ee1273e415c75c97db2e7e5eec73e817f1c25178640389b5128a1784537905113b52516538905113b9)))) (q (q (ReplayFast.packedGroup 6 0x5b74136869f04e602141138459100608042de873d8fa6032a100c65f0402176e4c5899f20a24ebc4bf420184e6066c2ed841314b2296c828890d13b208044af45db8336287451580a320a2275222bc487179909deac6875f19bd001e003824189260212062d3630ea21b5c20a400784820334042822708b2197c4018807000e03141eb827706ae1cf412e84c908ae100c2ed886523ba494c923840d10f7573c72148658416121c2418cb915de2e442388cde8bb7201c4018403019a201431c867310ca06ec30596c30bb65552432cfc90f9e032c70144579006201c3f496192c121be415e801503ba5212196d1a7101e46aa13bc73d010a03141eb8007048203344018805100e097413b891b06aa132419684570e7f106cb23841488af03344018805100e18e43da87cf29ae16f43058fc92ab215940db80ed002a061c9568c7d23da0af422b87731c36297cae78d50865b0214066825d0992116440188070c720cb443d951f2c8e3f22196c085019a0974264822708b2030c622886d273e21a4479820b100620144038639065a16f430589ff1f9255642b281b701da005463e853d101e47b47fa8e1b29ae1dcc15e8a5f1a91132630a873e865b197c32586390f9e1d0c73492ad0e3a0cb426486770a9612a46f88bdc89934ab461188050c7219e463e857d0a7a1b7caaa875b158e203c2fc4277810a03141eb8241019a0974003822708b2082c4018805100e192c31c82770cee1cfc43284c91a9221ec3a18e690aa631f4956888f01421c741b1832f0026002c26286970ee60af43be8f9e90f71f3c94192671b32121c70144c98f9e06ec264925b250610748c248659f921594197836307d2223c7fa473f8ce21f741c780ad162d13260dd87cf29ba203c7f6432d81422b4440790c484ef19e44ff85510c06185430987cf014209dca088ad1061f431440790c084ef39a43a18a9524ed03160038241019a0214113845910062014403864b0c720f74194827702ee09640b588c90aa2031443295951682239414887f5001a55e420384c92a3e1d0c67240c5900e201419488030c722194aca8b4111ca0a4414987f50012003402495790d2e0af420380c5089a1cfc2f08bcc84ef201c4028329000e0904066808508b22194196887b171e2e345c48745061e09dc9128913238521ee403880506521cfc5e38ba10e8a09dc43d951f23ca4aac006829090f7244c8c8473f861e121c90e432d900e2014194822708b2200c31c832d233e25143a291a7090e591c3a891512c02315a196c22708b2200c4038639065a066c8a8964712890cb639f8cea800f021424a8007010a0f4c1208865010a0f64066825d07a620149b1880706521164401832d0fd258640569609055e0bb43e787732b2a182c63e80f0865b100c0ebc7452a3d001e4038805010a0f4c19483d904820334113845910061cf412e905d03ae100c003832d10ca203ca8f87510eaa1b5c56784152526033c70197bf19d5001e403880303ae100c04282410e7a0f64066825d20ba20141e9832908b20bd4176887b1142001c43248a18c7219e4401880501e2603c63e85430dbe0204450955490f7201432585e90bd619dc40d82290df2485a003c415221656543a887550d2e1b5456782c119d606ec027875f22fa49ac93091dd2222060c00341d7810a090439e83d9019a097482e8807100a0f4c19488030c721fa4b0c9609055e0bb43b9887b08a217b40eb867918fa55943aa88cf2b2a07aa43dc0cd1006201c32586392556591c00d800d00463f24075971503d6565436a97d10ea91cf624a8084865b4944905926b188648a2120c085019a2014403864f0c9618e443d82410fd24e1cc1193bb2c12076c955924108aa091400a801b001a008c3b38bbb0ad60af4bac83d305da07ac0758fd32b29090606681bb010a414422c82271006201c20182410e7a2474196881b07a61f9c15d88f08e7b0934403880308062014327864b0c72301c462940f27fa1fd430c82450dda03dcbac87730ad62584a8f8957082a1cf24b0c6ed0d9637741e9871a8e7b192c31c873d0e8a1d0c0f583d306c61c6c06186cf188a152c4378bd71bf62cc47308855202d2316201820b0f6a23143e986d9048a1a5c36986db2eb21dcca8f856b0a9625843a18bd70bf239924b0c79522b50906403880308061164402864f0481255e3688d6a90f7033431c867110f61f746038fad23b109061209759128b4b248cc487b810a414406684591006201c327887b0bfe1fa43f3824508060cb41e98d3b11e121ee042881b0c72033443d845910062014403864f092a093448e93872482076cb0c92ab2c8e1d9c5dd824500c2006c0069601057a5d641e982ed01d607c248ed0511006201c201832d07a63e3c478432d900e200c2018805065241447398ea110ca0f9c1969219179923c67398ea107ce573c7d39246918b17fc3e7922f0fa522de6049410915f5354004955090fb23fc43488f31dc2028c0e38e9716761d74747487b80460044251897a90bb082c0cd841319de1ee42fc47b790f62f9a3afc485090e37ca39fd2d519d118c6242971e8c4f189c6c745e18416066c0518e9d1f5e17e22b4cbeb182e0f9c0d187b922e915763e78d971736066c92291748ab70024a4144c997b6380c73884bb890e5c7a22bc7e90c8e19c4b7b895909ae) (q (ReplayFast.packedGroup 6 0x840dc955c93af08240e38dbb2f9d275691e911d066a48a24e7cffb139e275419a911893ab48944e7c343066e440a4e5c37323dd14ae2c584ab0a5527266ff8c59033a2f1a4e3d47113725b5a4e1cb0f0b9926f63f093fd08a926ee394934c9373006c00680ea936f00f40db49b5841e5acca5349a7934e473c8b849a7881a103c8ac499fa36246b426d91ae931b1a5ca35498b8e8a01b24c4c31900d925fe3b487e7103925ee3ee97b692e72ee4b22496380e632ea4b0c7ef09dd257e2798d20918b113437c88c492bb015c096812b042a419c06449578dfa3daa4a2c7751fd6284248ec7610ac5245e4a481be91e31a8c99048cf86fa5ca49809096918b0aec15e87e92e4122de02496470d360a5a158c7dd05624e52450c6970d425552432ccbd1b0a353c6ab8c3d10ca361c4fd89fd10fb3fa46f194f890cb12146c38baf305e5c7c6a393811b012176ac281fc8f6f185463e475f86563324194821b0ca11d4e2f892c527991cf632187f48e27092c4b946578742015c2b5815d0bf118c621395e08c071b0401984ac8bf302e409545e196b23b9c07e8d0c8bbb102c0df45db8d7e0b8c94c45698c02057c7cd43138e4a0e04189455d86723ed2276c6970ea512e621f8c7088b3009cb3442b382aa5542120c5452afd08d63078600844f1994a2a42018da25e52066c6d105f61c62056c6190a05028e04087732a9e1dba014c053122e1384014888a810b1f249544007800e021431180cd056208d43b68201044e116460d90071a3e028cb048ea0810b0ac411a820108b202b41598807100602140039819092502b6056864f000e0214100845910062014403881b2c1217fc201824504820f24a96806d018a075a056c007010a12e4003864f010a475c953824503b617b44038803080e02b4003808113ee0ac411a8201019a021411384590416197c32587ff0c7213b49a991db2d8655940c981b70f6a172c111803d008621c4aa38553128e16b45a9881124920f9c74944ed83761f3c0658493213a1b743688395079a4184aa3820b014222dc56884c9a172428c23690ac8563193c04280070fba301ca8082b1015a0204209922f048a12e61cd84928563001c05687dd2a02020420980cd180e325c0dd82350402089c22c820b05622f04808922f0c065a5c45b8c151a32360422f85d88563200c40387ff08060ac4105865f044621b49cf84b917d2415c74d44b98cbe082c11188691dc2529c42e8b988563066c0d187b7172d08d60568085019a4144264808520a2080400380cd044e1164105865f0c7208d4a97876d2a025274b0494cd01ee0ac40c9822310d221b477093cf0972373c1168af31306342a25ccb9b275e2faa158c8030c723f242ae4235810a41440568007019a089c22c820b0cbe200c40387ff0c7219c404084130d2e08d40c99647037624344a4860b13fe476cb61822310d221c4770894709721ed4ace85cb102213b42b482b10b5247143f48bea8ad3529c5cd44ed844e11643ff865f046a064c1058085019a06ec4a4822310e2251c00380ad0102104c48689ff09721ed440885cb1006567443688b50c72182c8ed88072c8e080432b84ed05634ab474987e905621c4c8f6954708a113b622c8201044e197c11a81930416021406681bb044621b445a8007015a0204209890d13fe12e43da86570b9618e430596c30d2e414440386710b5247143f4887d19e512e67fa8acf097216a211ac235010a414410080cd044e1164105865f100618e47e4855d10361d6c2768d99182e3bf40cd822310d223cca19896d04b24b64a4b8eeb297e3bd2276c6391f921f3c60b819b231108d60429051040202b400380cd044e116410585bd037613b42ae9501046915763e78803100e1fa4201855d0bc215a211ac7b920a218e440d875b046a19f43019410846b0964a0685f910d2304c56a9433173508060568085019a080411a84eda0a2132211ac0ad000e08043ee9501180e033464b8e6f046a089c22c820b0cbe0674111822708b2033400382010fba540460380ad192e02043b493c7046a21b49cf865f1be212a4735820b0ffe16c4334886911d6143c733819d037613b459985890bb650d430c85ad2301176e040864b0c7241642a544ed810a001c1e88492846b03345ed4201819a2f741138459010a03340038201046a06747384413900620144fb9554846b2f74739820b1006201c8288e7119d6071cb8f944711fe563c4348e433032126477087e904b208b4a80929301fa39b2100c085000e116411382010cbe200c40386391ce641447e4890d19d6064c59a892f11fe563c4348e431dc21fa42ee95011cd908060668bdc815b200c402869f0d4e080452580cd04022624042822708b208d45228a4720a202b44eb8631146508d604280070fba540406682012dba18e43078e99148e02b411a87fa8403116404280cd2f5e176c06696dd0402200c31c84131f922ae2209c2270336116404280cd2dba001cbd7820104e618e43ee860f1d3254043fd82350826296a11ac0210d4e005c32386390ce2414433c81df09e6538a100c26d0d3e09cc401873c800f001cbd780cd000e5b74042822708b2082c1008a191466120c52389890042005c40186470c7219c482889d703be5c7c522890d0c1627fc7e48d5b12ba1f7411a860109da2902100c0cd000e) (ReplayFast.packedGroup 6 0x82c287874312a92166400820b04a2414478592d50c7619749de950523ae3bfc3ba86690a1e3bb47198761297e23d481d885a8fb31f74a8047d582921f545358a6d1d7a0e3c75d47d590de052442c87d512da20040e08a370cba4e9443488711dc2251c3ec874310221ed482e892e8fb3200432e89d30f6a4f123eac14904b21f54b918c188fab0964986859d0c2a20040e08a370cba1f543ec8eff10fa21d43a189412a0e20423ecc2592a0a1f64776874312a63fbc03647d984b24c342be87d90c721974a5c875b121e24fc3a1865d141e20423eac259261a16743ec86392a0a421c68e8eed1dfe071c3ea93ab1c65216643781c1146e266c4b693a510d23b8452d81c1146e21bc4cd896d274a21a478588010cba0524b0490870eb618e451988592cda3bf2519c583121d266e0a4896f84b21252497cd1d294e3a7a496c7dd11f750d470b487d9d2a529c689486f8412082c67b41498cd605223d0d5810b551d96036875501e21d1c1e0910888df38cc4d48efe849b192c326847a8293329c75c820b182a3c1c0e08a370f423a6c2378d1915662ac40e08a371e121f743b29395049a0ac4603864f100a25b452e80d10b1e4e946d685ed10de3ba4122885500e60522237c8010416197424289b5275e529c497830d1cde21d40c9886b118e25049d28c452d4e11bc4b680c300da0f941eb8b648f433ae478387e11002082c60a8ab31562070451b87431e1258242f18bc1272a53f4774864f100a200cb158a4107ca346452a806d1486254c71795011df5178e0039086838307045db85e315662ac443e8f088bc707045db8f06838307042f18663293e1e84b1d8f0a8f4307042f1949712da527c9568f0b20a221622f1c66b1e0e3ae460a81c115662ac478487dd0eca34642f18ee917823da474d8d8108ba466a3b2c7dd1ba1178e78487dd1002329c2f18efb2a0238bc4b78a3300da3fbc4b645e3838e3c245598ab10b0a1f547178c0705621d6c3b48765147a2404248849911a61fd403683b1125a1c043a287a08383178c0e088fb0f6e29920e0c5e3038223ec33192ad04b209444b68d0914ca4e64a1c857d133529969568eea93d31fd43ed87d28bc7178c0e088fb0f6e31f42f594011e15178e0e088fb04a227a49cc8d1d11f6198c4f494390afa18540e0939904b225b477f85e3183127a647d82511a36305c47d81c11e1632a41048a9a91f70704335cf0927323c1a2f1c1c70c1219ac26585e291ef1644304807301fa23ec50641c1838209644b6825111ee4ab43318f0b0f6e50e42be8d1d133730647768eff14ca182403980fd11f71e0c27448f7838209644b68251255a21643db808113d21edc04087dd0c2a23dc4cd94f291ef198ca1c857d0f6e4ab4040825912da23dc549838e91ef02043ee86150ff61c045068aa7071d216675d8c1719523bac68d865f0c1201cc53388591d3a296c43a887710d64f3c52c983100da568c6c148598fd25824a80875b1dfa03f427441c19d723c1c60a8ab315623c243ee81c11a3209349ca82b1180e25b431c864b0c9e2014401875b1b5a3ba4304807314ba17b412280f709d23bec2b5876716262404bbe91b70fe913a62c884cb2fbe23dc47d88d310b213a43cd814c94bb1f74a0787fb0dda2402520c1db08aa290412241c19e122acc55881c11dd22f0430c8e9b153e4ebc73741c1845609747848ca70cbe20041058c1515662ac43048a5d1d36070424294a71cde24bc43a88770326231c469846f07ca2a7c2f48a3d1df6165c9a387670ec624042184a3d838e2acc55887d50b0a38bc50d8a3d1b012a7e3ee94fa953b1f14a7c4a5d84563c246538801182a2954036896f14ba38ba313c1cb0c4d2a6e0e3825912da4e644039395255a17ac3eb8eeb18fa18243138efc952b28cc7194a718f0a48da537c21f14d3501c0a749e993d20e3c68e4a679dd628cc7184a6598323bb477f8a0d1a39297e207925294a31874b8e8f7114a129763f48c07056254043b287692f5e020448097a51379296e74e94a71a352966105969c94ab34f424a4a5382021f02528c61d29fa0ac2525c57b010129264bf89e32a6e1d343a58c4c948f0f448e84a458e960c741b040df81be509a51ec7dd180e4e543b48765100628f2521c20f090e5514ae94a418df22a4451ec9010e7928de7798a371a1e3b1c8288ef6946f3b1c51b8c0f1dea095c51e4a379dea3b1c51b896d04b228f6b918ef6946f326c51b8e2502663b1c84e8dd70eaa03c43a28a39819e446251bc65f04123b1c54f8a9d01f628cc77b8dc71dc621d443c886b10aa24845578e651bae568c6b980711dea36dcb3885891de128d60e995189467164407d96e9145b4a446e34a1d943a3bdc3db8f0a943b082c785930d0afa16642ce8eed12da4e94039886f10aa566c1d8849a8adb28742b64a2ba4f6478c1a29116943f0d941ae96c32c61287697d89809437182403b89a2943302fc328456daaee3fccaf096da83ff185c12581cf03fd02ee03185ef0ca215b405d417d82fa2afa508cd5b0a7a27fa504c0452ea1280616591f893fb43a48c2833d22c527ee8f4923d067e44724f7c009002603ca4f6c16509350dee913837b2269278617886f32d890cce8c891950666465a2b9c4a5094e15cc04049dd82da126a4e7c9cf00d9276e1fc931e93b31b244144021801e))) (q (ReplayFast.packedGroup 6 0x6740a44905a5962412272c4e5130531be2c780d1222931a6765859f1d852ab63a18eca8fd71fac5564c679272575a632c00727292ee6289859702222ee262ed22324ca0df49024c57805601fc79585da98a7429409a9136989f03c433291ca8e33476c38c4c4da7264bea61ecbe309562f9261ac6590cba28da0ffd43b306607fa418c8311129044e12781132805205e1278816920b241423e4c31a3fa37aa613c07300ea2eca566c60b0cc2556407685651599281e2c18a06984b0b2479f4c1b8ae640b251ac7e1146930660a994d4982f1f8480844af8d7a12ba60ac1632a7912064038480916f109445b45db8056176a301c5250c052aae0a88aaa9827109cb014c0f8cb237c2604c02d1bc930160a48c8a971b18445c64bff808e369a5fbc39b02c622e2048c09129cd2fc6b63947497df1b2cbcd4a0d8156607a2c3c58714192abe32f8aae97d34a74b4c47b390121eca5f3c93d12752f6e305886e97af1d849404bd59c56336c07f8d1497a71f245674bd188e619425e0d1db0e2d2ee606f817a975b004c10e4b9987aa01b25cbc4a5094e292a209c41327cd2e4692e921b070e44e25c7c1dd055a114a5b2c7c716c92e360d88a74970311dca99847c96fb199439d8a47161d2d969fe8b6496f7254c40e4b778b6a313a2b0c8f30ac12d963e38b6496e34dd49624b65963206cc39393592baa1fd25a1d2cb2f192d063ef93cd2596371259fc5b52d864c1a59ace271d220a6c6ba4b338aea0202598d3050ea12cbe2c8814e897f163425f4b2d8102554a048c09129552cae33494c4953f2a7c21746fd87e64f0c226962b10560c8437e8f5a9637043caa980dd05165aba56fc13522192b1e1a290f495730a6c8fd4ab3a4ea47841659202956314d40784aa780260b02534ca6914b12a863318bac89d7163c30280750e0a12acacd941d09d52a7ea04842c953716549a34a95878e58f2549c60114db1bf4bc44a6b9e1e214a533c28306325fa2532c66306c6154c2a8859f25ed297610b8da494b71fdc99687fa94ab1b2c9ee4a53a3260dfc8ca4a4d8c0a5ab2523c74d2c25023e0d7808e9483093cbf14a3d8b0a294a519d401255e1f9c9664a2d8cc61654a2a4a1d8cb234d49cd8df094370cac0058294942b1fa45504a0fa2a246842df91aa93ef44dc9d892149343206c40c85ff2ed9266ea0085ff28e5120610b848088df160c237498f802a0734a7149698f2a48d24acc4ef12b1238635188e092a71db404089f692834f1ca5c493f962604b2497c3c700d9243e902878f240d1fce30c87f291c31aa43b9487d8b0a286a437c5a30d2920469f4863b047d1f56acd940727491d961dd891c8e13052476b44b58c26167c25a466b8b3a1db49df85fb1039142612797b8896b142428285fb096a27dc40e4499a80217ac34a40e581ca4c92248d539290226a20e0d7e303b61fa42cf867726ee582432798350c8105260e08491195605240e088e1194d12460e08ca886bf55ec1af41eb83a208120e0c14903825f9c33541c1829207044c78f0727963c220e0c1eb10de070451b8149092225b4068849919ee38442c787092c6a12244288e7b10d63ae4be19044893328dcbf3876489230524129c253092907ae0f587d50292095c0e08a3712da034424884988fab291c0a441eb829207040f5896d146e3ae43b2c0d1188a21c44a388010cba1d0c40887b51e123d8478341eb829207ac08b95351e1107ae0408f0715625ef4784414983d605243b2905119551d960f5876518fe07ac65581eb273232a23b2c7d503d630941078b81038e05240e08a3710fa09641e88c5d090e59943b247d58faa21f60f58c2512da083c40081c1146e196c5c089691946071c0a4858f10fa324c309966d0b321334a6686370aea03dc116887910aa32ac3b68c5d2a4a36dc035942c90fb07ac6128b81121e21f462e490f841e43ca43ec1c1146e07ac612820f1002196c5c08969194632a43ec8caa8fab2c6c0a44765994616749868ca88c530024bea4499946e1d540788d2e83d7070451b849912da03440f587d50292094452685ed1342414431487650cfa1a0424b95632f66595c1a590f90efa43ea3b2c251092118a64b693a9146d12663ea814903d6094452685ed13421a040b1954c88df034432e850f2dca28520f5c1eb0faa305c9cc8c1883d7070451b846f12da03443ea858f03d618a442d84988c5338c49cc8e3283d7070451b846f12da163c3b280d10faa052443e8eed0c52184c77f85992cda1a04b4781ea91eb1664340485b81f628b4b1a485989121c220f5c1c1146e1d5407881eb0e8e448a3b2c1c1146e11bc4b687d5029213642c6807310b21d9442d85a92ade3c2c96a86390c7636949d4485989b221649cc8a671a351d96237896d00e6070451b858d09b2034484e896d038228dc036875501e21d943a3912320de0f34a27487da7324abc68d876d30423bf242cca951a3911be3ea814904b211bc42c95051dd921660a482592732541477544999a364e6468e446f829209643ea81c110b21264785930d0afa167477f8d1d1c6611bca408a528933096451b9401093217ac1eb868100da1d540b780d52d0d21660a48259275518a63148d1c8fab05243ea81c110b228da42dd0f72fae422a42cd05118323af442c896d04a2414478597cd0afa216c50e8efe90b7) (q (ReplayFast.packedGroup 6 0x3c3e84882c7215d3c2e785877d23ca481c16490c09e1748248f382c921853c2678392770f1e49d2783c7951e071e6493d4f019e0249e43be92769e031e243ca92809dff144caf64ea3a1460df485c4e9f9d463a7c92c82c723c53bf68ea82c923f13bee8f3833b244d3bde34b82bc979742f4835813920ed2be694092070716499a562cbcb15f22b12159c0610565345694091e51a2a430273ece7d24e13ba693d9223067a445a771cee91dc53bd6937920105aa4952779c3891d793a5674a8ef30272450416591309de743f416591168d731ae435f91e49de33ad493d4eefa4ea478417190bc94a7294c8974eeda322464c16591a49dd705ac7154ee99dd244cc1be91349dd30e241c191ee9dcf4244860833b2145103e77391cd081e455a773c40d083245ba771d13b23fe0dfc90e4e9f9d3e3a8a73dce7b24ed3b5676a91e321220bac8ea4ed59daa0b7c17090be9dab496417190ae9d9f49f4911838722813b1e90e91dd0676499a74fc2d50596475215cc2bb05721a5c00482948a47148c93b8e9f22313afe93d8525222d3ace85f96f5228110867598420868b450c86d834522613af68ee9267068a444274ec2b90576004c7e54e979d2e3a741a29281071a450a75dc815103a5cc275cd2af2e62206274dce9b240d2286b0488a1057d3ade73892069d6b478c19d92229d67424c16582d721213aae8a19131067644d2754d0a321860e1c83b42358b6a08d21c2cea9070a48241be92269d534874934838123fd3a9e1f886712c12206c2f596449d4748148dd82e123f10e161c5838523dd3a86ba188189d3f14849384e9da3ce0e348984e9ba1fe0d148dd4e97a2360e3486d41f186c607c274ad0ff027244ca291d6850a46147c8894e9391321bcc7b59143218201442ac813d0bbd3a46901909b027a44ca747ce8f241247bc1c391329d1f3a3c7bf838122893a3e913838d226939f68ef833b243d39ee910833b23c139c68dd833b23dd39be3b186af29f139b62498edc8ec71d8c0de4de99bd237047124e6b8f1e48da629cc53220939a691b82d52459399e09e91369ccb2e1c0398c989cc307ec0fb86009cb709b41388f309cb305b47f74e578eda020413894f89ca71e5c92d4e518dda4dea113d2fb044e4bda713c7bd26f937667138dd89c9f1bb437a87fa9c9b3ef414882950f8a1fd227fc03f04da13fc3fa89012bc113fe01f826d2ea2339427f8901281d392e9bc89f09c930cc41944e478f2e39163cf92769c871b449884e338f2e38c63cd927a9c5f2adc3fa4e2bad7601b20eac1d50489067e0cf91509bd301bca148e249397004c19548b19bd222c21b6c36d226a0da4899436d86da272a713c147028244526aacd55217a04fc83b4e2586061be4bab4da79b4e44ba037c06f0615386e01f8fd09c2714945fc4e11953617a463e4e0f808a01342a94e03804e01f26ffc5e90bd637c637f94ec9ad702e46b54deb833e05226f3c26b1e95379683590c10a4a42ea6ecd06b028a42f26ebcdd720d604dc83b49cf86c2273a6ebc13b0282436a55ac7f529721f744018ab49ba35c646cac09d014218746ca4dcf85d20b3c902405f80be04a26e2c2cd215d36fe17291f89b77410c81485bf1f0536a644b80029b4f04ec844437b86f642fc172925886f70ba417390ae86df0dec1b7836d2289369691b82e1245936661a0927a9b2f0b348ea4d839b06424417491e29b070b7416d90be9b031b8c3759204949712945254d7389be2a626b5c39d2d35355e26c84dd302e49c26aac147027644fa6a3cd472472353e3be923a9a8f1e5c3c592809a7b09f49384d378e520d341ca95fb0ebe201c7f5875092bb05d41cd856b12ba0f82697c39519ae5ecc37a94009a5b13dc2a74d1f86920e5439a8a1a9a3b0df468dc43f053934661ca87351895345636480390592014c26e97452c3d344e028813d020d343e1c9816307b92d0e99e86ab0d521a8434c83932e9e055413880b30a820f7c5a1849501d60024ad84c4b8696312a2fcc2ff02b6015c1c980b92caa17e4b738f3b013a0284a3d964f27220f82686c2ff0de60e447b5468b8dda0bdc3454d0b85ee2d52674c05719d1342627e8ce49a071be439a92e9073e3dd416093790ee1340602d82f7021533e621f8b3899ef0d64c044cf189e64bea677c4fd19c5042e01d8169021533ae36b83571f4133a60ae809c99cb1bb417e944099c705d42d74cdf887e425a66cc43f28c9335e2b594c898b72d2c1e18d62972700ecb134b2186620f8a47ac61311e92c0639b975892c7258c5c9807517112be6590807715f1258e038896295e32bc458080fb02022d22578caf11a0203fc66b4ae598b62b940808adc98b703ec07e8c5a997b4dd43284cb995d6034c65048fb8fba5d8c47d4cabac7e4c6a654c7450e863762653c7371019234e7658ec31b7e3b42272c0730c12234c9e784e4994b06dcb979638849b09349754ca3a21a475419c921a958f469c5639190993f44348ea834524b5326e01d97fe992f0cc45f3860b0cc227fc4a4886f02da05dc63d4b2f80e62cba037c03b00dd3256b618b3099271594a3b4c8d9e322a4a645cabb2fc131ee1988c7a961f184449e8b0f3015321e8f2840d249918960c58624968f033c06a8b4698ff479c88d8339244d31eeaec95232d864bd2639d3851b8d2fa62da8be898e3) (ReplayFast.packedGroup 6 0x24046d687670dda16b478445f9a732562460344fb8fba4e641e883d72b123aea231c4fb1e1a361c3338291018e30240ba85f9007e327419883c9069232a43fa8fb31f16243cbd895e10c621f1c4ae82d52306102c92581492f52450493d9223087a317c0558f51033a226c4608462995300fc68484fd0b5a027467495de993b3e847c98c6f8db61fd22fcc667018e0a446c384fb181205d478681f11d3e34b427e84170c3a16b42898fa718de0f2464e85130bf215ea637d0651a1e15ea604cf0f15ce37b43be8e871f321b447e88d1f0b2630243ba833d079201b2507ca0f029113ee7868d870cce0a440638c6f1952579c6778ce309f61fd477a87fb0db61f847d083c91f16243c16a8ebf166932a63338d8718de0a440638ae71bda32a41eb83c906921df47438c151dc6317c71480d116513a1e904925d05a6430a6f6d207218231c6169925a98df3c3c6778e9e96cb464cbcf919a95cf43fc88682d320d51cce2bd85ac8ccf0a440638d8718e23a1c7808f091fa21d4c333854f09ee1ccc1698ded24ad1cce85e87952181199e3a98c71018e0a441eb83c91d0e0d247848f0d1b0e199c44794b12baa2d945858c090e6630723a9d2070f2a480a399cb350e661d4c6378b288ea73a8c1be82d324a51cce5738c6300e23a8a333cc71018e0a441eb83c91d0e3c0478486ed2b9a1aac3ba8fd1099a1cccb0d8feb04da3c3429180ad007e5ce402b962716ca199c24a81f72b621d4c9628455166a3f32764d08921ea050c8d14e8787923c247808c9d8dda28ba638cf0d0522031c0368e8725da153c2918c9d1e123c043688f932f2e4c4c14a8d1f015a01244fe85fb296a4dfc6388c1c9d0f07c478083950b5537968c89193058e466a2d5ccc90eea4dec1bc8f1885230a4476e8edb0b561b7413684a30fba4034307861925ed33c631c93188b5716ac76d8edd018e4e5c306c639291116ae76e8edb0fba358c14880c71d0e16ac0ba860d1d92379480082d30e86481a306ccf129624bec30687fa8b570f84a8085aa9d0f3b6c6b18291018e3bb4764852325da223ca5883cb1616387c743829b27ee480a776cedd1db61f7413683e11e123c0436889531dd7200c9ca4eaba34a1e3c8d34e7da3461e548d3429185220f846b18ff71ee10a4676e8d63018e07c41ca82909cf310840b88eec9ba305d42104d1582b63c3a604d1ef24360b4c851443b887611b473c4305a1fe426c0a1920281f30984bf740c7818e02cc1a580f91d420c140b5816707a2312c34c8fbb1e56361a182c0c7069602cc7508d87018e4b4401d80b30696544c78740f9818e0d2c68c83e302de3c02063c0c702d603e41eb8e2a81f3031c0b3816b01f20d547958d6281f33bac063c0c701f20f24604803b060a589c6ea824909290c16604803b018e03e41e48355060a19c47718d3f1c6a1f749ca86471d3e3dc427e8d94860b0f241aa8ee3060a3a7c69f4305860a3c0427e900902150c167f583050e65302606380f907920d546048d150ce23c3c6c284950fba4e6460382b1272a191c3988803137a15c43fd8f090c3254422b8c6ed0ee615c436687f1037a180411d97169a2b3c3c6c34c0987923b8c7878d3e88633b8c69f40f9818e0d541f08d6301f20e6c76e8291980e3c2a07cc0c706aa03e401d8d631d3e2a1c76e867107c23b6c3ee83af272a1db432380811ba103e67878d62818f0f8c4dc80c7008a58841489513052a3934058869b1e1a03e40648f67092a07e47dc843081f3031c66980451c9a3e646c240c787ba0d9c0368eb71812603c68a803b300e03ac75580c9082e015477886e91d3e0a8407c878f111a07e48f2925b11020cec06384192ee534560368ee71d6e0f741b38f0f1d8e3cec649c053087e0a7444888c308c2119c20581e103ce324c19d4c0987ba302401d80eb0192007cae48f711b0a5ef46c34c0980da39ec75b80f10a360f741b38ee700a6407409e8eab29aa0e6c7638f3b1e1e011c21f8e7d053a3454b838c08a03b3c3c582501384c25aea808c06526b91e8680484f309de18d432285530f4140262d695df0b5d401e16a8ee89ed31f7c3768f692bf2026c18349bd937a56f220bc4fd082d3fee402880303793fde0bb81751e553bce75c83791de53fce7b8964f1e1d3c2e7858fb2954f1bec55383269faf1be48678fd705793fbe1f08edd1fdb0e646034fe58ff618640504fdf944258247b14fd780264de43bb4fd3a81e1fd430c8fd18da24c4a7e5d0a321820cf48354ef39de60d12696ce9f1e1e028427e8d2c9f3b3e744874ea19a323a827dcd63708113ece7c28f9e9f5f40e43be903e9f5b414c80a4fa78bf61bc452d4f9fa4f61df493e4f0b9e02593c7854ea1a55e3a8250bc711142e292e35784a712a6292a7ced7a90f1e48941bf91429f33243c7c582d51f1b0b4c85f4f8ba4b61e3c92c4f858f061e3c9404973ac1225ca73acd851daa112e3798f371f5613e49b380651526112c20a842f1ce93e063998f7f8df22a447c782bd0fd2019c9ca864b0e62485a7bac1670076567a7b8cf5b0f2a47949038f65858e496a7add79924ad1cce37687750ee23fac399945926253cfe0f392568677458c8ab833b23093cee90d925b06764752795d19321120b248c84f198dee15d278bc37f24493c46ade84029e1f3c3cba691f89e1f3c3c164979d23a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1504962926f0ca24994016843f053a223497f88d7062e12b423595a109b2492c2d689c70f621dac14481bc8a4f1e3c85f448d821a031c3c78ef12f5201b41e38e1e821b031c17d810d091a0f540368e9b02d6464a246c10d0a4e123437883930d86232c3a946f1818e0434293848d05f6481c738806d0d86343c3a946c3821a1b0c9034527818e04348fc82fb23760bfc84d920705860f4c0368e9b1d6e02cca3b916103ce106423493492da5123606382ff021a426c8998051240e0bec24686f100da0f1c1a585268de3031c086848d240e0bec74d8d190d871df4904448d85fe426c89982fb237600ac90382c31ce247bc36180ab10fe225c7718f50821b031c17f82fb091a430492d86f103e24464086806d078e0f4c1ea896915f21bb49bd89f111964de493b814319f2499a57cc0c7091a043403683c707a62be470f496980a60b0c8a1813512d21bb49668557234e157e09a80a704c609840f0822b0abe32d24b4d14325020e34592410d818e0bec378848d12d20f3c0864b3582be469a086c33103e22cd483286ed26f64b34ac48a25100e04345a1c5fb27292cd67808a2582ee469a4b4c331018e0bec37881f1091a446492d82ff218225a41c983792a5a4abc51280cf15f2318a512caf91649277619883de92d30bec0f88345026a25a41e68b2506623a5c7798e5092d30cc417d81f107be0e5475e843f16722376b048b4e8de3031c24686f100da0f1c1e9834b244a499c1be8e1e8de3031c17f848d21820bec8f2802b24b640d481c82c306621bc40aa936101e2011c021851b24e2461436484192ee221fc443892311ba12b426e9277168625a49128a2525011bc624686f1110b05ac8d346f1891a450c19880c705fe430417d91e50056496c16186f1244a0dfc4ee46f19a3202cc968928128ee011c7a1918524e2223420c86c911025dc2246c0c705fe0bec16186f100da0f1c1e983d50f2a1df45e181f119d2014c293848d1196479c03683c7119649741ea83d3058627cc44288c32352098c93481e12611232e376856b2599123616182fb00da0f4c1ea879503e23c0488a925723c227c4aa18e7d08d621fc13088cb24c608ac21f848c8a4f07c43be80c70586346c68f826304c20784115852723ce44c487e86ed259a029c09a8cb50aae157e08288471069149e0e781e104e21df406382c3005627cc59a8887107a01fc26c85ad0abe159c29394eb0eee002c00f850a8abf157c09a91449a3f26f48c88d1d93e6221c41e8845005601f489784d90b5e146cb9b90f49a371e5416189b323c22cd473e81e104c533a6848906b217a430caa186ed259a21fc66b8557108e41dc02a80a721120984115810919c70e2485c4bc38efa1e5406386f100da0f541e983c705fe0bec161834b1786338c0298ce91a1e479c92e89f310fe248c1c28d1b24d1343e1ea83d30ad616b438a8eda99d3014c3ca82fb0586488492b91e113e621fc4918d1d24c5338e84890bd21862ffc60a856b2176324e28d85ad1813136454c4bc39dc6387a59ac02b1eee27ca558d3991db526f687a8135225d26ce4d99115026a44fa4d9c143027a436a378c0c705f60cc437881f10efa26cc1ca86ed26f65624455c1f106623bcc9cc8e348de30cc406382fb0f2a1df4378815501e222ac68c8f011f5e40f45a148ab866239ec4b48efa8de3031c17d82ff0efa26f43a0874706620b0c59a82711a3202cc7808b9723ce49740b78bff156200aca3b9273230e079c20c96d3110e237425688ab09b24a142d686cd0af61bc4a6894b51282307259ac0c705f60bfc3be89bd0f2a0cc41618f3b1cf605bc77189dd99263b1a4decee71a32430a4b4c16f073615ac45748c180b24a92421ce4710850db61b698368a4738cc7359238882f277455440c7882e031c2498d62882f031c20b91f30f2e481a20bc0c7082e39a416882cd24b1105e20b82cd1ca5105e0638523082e48e44218d091a9d210e4b492388fe31fbc3f88842858b0b148e34843a886365239bc33101d5148e06385230bf1199e78982d1059e42fa2fcd1f31b7e426a2b8c84301b5148e06384fb89f60b3c6e244fba14a0b4c91644638c762f0a20bc0c7058a365c8e342c5858e0b14916429180a6380a063c4630522031c2b884170fba13ec0f8826d193a0f5c39b86d1180e4e543768ffa89f71f749cc827109f617e41e48c07272a1ddc00f91f10191105e6c28571082e05d414883d71ee23e4c78444178ae2118c14880c70cce105c01f88c10e6e5d449c095db137a3c043a9854f0a463f4c31888c5166926f66548cee882f4e640f88e9f1ee217e420b83c9065e1ddc40294b88e6f1f747f48fe48ccf15c414880c70cce1cdc1e483491c6a26f47848fb312ba3e724ded64f1c863c0239bc06d1f260f747c58fb3121e0e5480346679fe63a7a2b8c46305221cdc2b883d11b0a13ec69f8ee302be12522b8c7370cce09b42318671052236143ee88c107ba0d2424a8c0705624e5469f8fd3051a1efc32388051dc606f42b886a50ece416478448c184da4e5c4018c071fa61b6c4a947378cce09b42318ded1f321df43688e871c863f4c37687dd05624e543df88050379199e2318291018e07c4787866707a20f5c69f806d1de63a6a333c0c703e209c47878463052236149cc93970e6e200c00385f907920cbc60389bd003e) (ReplayFast.packedGroup 6 0x19c03288db0662149cb0d85710dc20f5c76d8edd2852242c12f98028dc307740f880a505da0d4c37c8a9107323e3c15e806700ca236c19885272c3615c400a80090f1e445c8a0813516d61f84a14823503722b4c92c81e7230515c610088e509b21b847b78f4b2052180c0538135004e14942b84527814a07740f882ed06a60e6437c82bd00ca019c7c78a211e4e3c8c29388e58da24d7246dc0a503ba07c4176835307321be415e8009052a0f741ed8feb2b823dfa1a9c0a503ba07c41a98fb304de1bcc44c86d1019a11845cb89410ef20f4476e44a1abe61fea1a9c3531f65122e56f913886a707740f880a506a6118613786f30da22c0c44c8b9705da03344a08edd07923cdc7d5800900ce0194ba8808d26b90d4e0ee81f10da2029437982ed11ca3e4c14a800900923e941f180cd0402125430c8b0b287e0cee9ed8cd1094209720eec353110a0d4c052833b06620d548f281dd05860bd417983d324f643042ed802b110e20f47d98f090ca6450c23084d909be16bc29e927088c3014403f81e104c6469a0eec35306760d548f28331014a118437c8a2107320af4860862903ba146c57c927b0a7a0b8c6b9927088c33ecc1a99281244a0cec198903520720294379889922860e1c23083c91e6e3a4c7d5806700ca18a4aef927726ba16b43878e3488c3243c052433b86a6029424581dd067627cc8a1433b86a60294245839903ba49ec1ee82ed00da262c37c82c11e760b0c21c8a21218203c428d89b900a23c24c0792711b42137c46d88df118620fc23084673022102c0f093350675122e052848b138f0bd47d9448b814a262c13783dd072e2e5c450848b008a3934786448b89163eca4b4c2e124b5122e1a991e5244a02941ee8397228602ac137898b172e2284940926706ce1c94036903520723e9421c848b2a3e112479d8d871e1a0b7c8608c4700761c8e3f888b286a702941a989c70df20e6439183d902de0f5c15e8af913dd1c8e05289c7073225a417683550e4525a605289c70732288437c896906a628341e98a911f1e0af43148af90a7a1e3c91190bf22823b546c2942928fa49941c18ac495f31be415e8f7f1dfe1dd2506c96900da1e3c75a47238a823eec0098ef686a725a405289c70e460d4c4f9c6531e111c8e0b78f0886a702944e38399144225a41f083df05860bb4198878f23c6488c85f914113e61c8c43f889706a649924e3c9691f65261ea148abb058125a6052896903bb334c17a88990de609bc1cc961b1f1e3cdc0ee80090032019c7c0816f0c52271c3f49715272a5bdc3668647000e13e4b1594a9086e2c2c6458986938f3fac3ba92b5262525a64b480a505ea22644e3806d07ae0f2479b8fab00ca5824786877d1f5e3c043f0903d09de40224e3ccd30efa3bea4c5c0092ff925a605282f512d20e641f0816f02d639f24b4cf0102de029417a890f9fde3b6a063cdd718a5029606380a509251d4e0f39184839f02cc1a79512818f073c76d80a5139e396c0638d470a461cd437687110ea5073e0528e5b018e3b6c0e78d470a460bf438587111e621cd43a9c1bd0d5e53e476e41cf9db602940e7884302da055c3a9890f01ce38aa487c0c7014a148c38a8d471086169c831836d1dba1db470f41cf9db602940638d470a46210c38a85ad0cde159c2b58301008a2d2c086826304c218740e782030d72505c300842b22d922ae73392348ea7031c0528300821b369c8cb40a5821a02944874741a6b217fcafc46b98fba3b72052c10d014a3c240bb8eaa81f34884adb9114814b043406380a50d720f4c1e6806d0e823ecc1bc90652b12004c005875305f203e43c791192286430409a86c3164903e68a09117217e04d407c8b248ea73ecc06388ab26f63da4786474181664b442a0803b060d1ae6052810d1e123ecc35c86f19a5e27c235ccfb3072a387c35c91430d870e2493346b98f1e450407cc38924c9029608680c7014a03e47848fb30ad60e6c2d6877512f63b6c1e9806d1c6a3174ad6878f06fa4892246c48d06fa440c0a19220891b498c0a1911081f3031c05281f105f2043407c83d3079a01b47748f9d0f1e44648a190c1026a2c9207cc0c7014a07c417c810d05863e74246927b244a44648a190c10dd204d458f8a0d078e08ac07c806c891b07c417c878f0a4e450488b8ee9026a01b41e38b1e814b043406380a5091a0f4c1e688af1e1215ac7d9448d814a02bc2a0810d018e0b0c24691e51e123ecc6ed856b182a2bb493885ad0a360cc4604448d818e0434052878f015e12342a0c3552a2512361618ef123c63c247d98ddb182a15ac649926e814b043406382c3014a49ec91291430dd24a5444688d7091a0f4c078851b0d720be42a090c08d7303c428d89b900da489493d86e922864a5444688d711020dfc02a80ab04ce4794784980f24e2127c7ec8039157e4304bb988230b7a00ec2058199037e0cea246c2c3244a49ec3749295111a235c24682f906aa4304078851b0a833684938980f1e111236161922524f61ba494a889511a2224c426888d11020dfc02a91e50d723c246669225015616b42d785570a7a0424938822b202609f2052c0c7014a0f4c4c540a5821a031c246878f05f2149c029835501e2146c1ef8367008a03ac05880b5014a01b413682c3205e40c491192590e463c247d98741301e)) (q (ReplayFast.packedGroup 6 0x1240058009011a4bb41ee863f0a7e33fc2228b6504ba08e41d74445888a04a41d7463f815a52d43c48c1d217a3cfc8c044fb8fb606f204fc385014a0c0436b826d164a13ec01f88431dba18fc33883f10fba52e470b86390c96193c598835b123e0bf424e8bc302ba15cc2a697192bb65f1c04f491f8fba247c250c03f09412f0ea5c803f04da0bf404e8ca90ae636b2333c35b015e51fa27dc0a506021b5c1c28edd297218e41f886710c9e2cc43958b2509f617e46b18283000d13ee76e880304da13ec38581bc89f713ec6b145f98cce17e48f94b25870a0c040528edd06ae1b5c33883f1297218e43278b30870b0e145924b7f9bce3fe2573d23b0f0648da55ac78b0f3649f22fcc6670bf119ce7fe81208bf3373c84d459ba1d2444c2df911c89f713ec2fc44ef866a44d220bcdd9214a44140a19234870b029418086d704da0e1420b81630ae63b6c1e881211569105e1c28e8f1db60f4471a43858602029436b826d082e3b6c1e684ef070a19cc09044ef879a2ad220bc417014a0c041ab806d19d61b5c136829512260f741f18009001600440468d85075e04845b7849515ce3a1c3c1878916ba166c56f84ef0ddf49647c6920489df1c749b486ef0b2613bc11d812895bf3f3479182d32029166e18292751bde0b4c92b4417814a0c041ab804526c2029418085191d1e3b6c1e68e3486670ccc79c4301882e0c042cd8f3915be583424d433381ce0cca180cadf0b363ce420b884302a20c02199c33300d92b7e56f8c070b362c961d38b2495f34f946f84adf958a166c79c8417014a0ea405783012a76150c506ca0d0f121e7c91d4a0da46a1e2c93c459b882e02945068adf0b360f4c57c8b25870a38d22cdca0d0b352be6a5c88ab0e561d4256fca0d158b0e1471b4ab5870a38e2506c417079a2834553cc071db5289e3cc878924f9283e7ec92748abb3f9c2ae8f4a941b105c4fec3cd1db927de2a188fa91571b4cbbd4417882e22aa4f6d1e3222e0ce491149c7a3ba487419c9110915736146038d868a472c142c4858f0b2235ec6ba96fd1ad9105e20b85230f160b1220bc8ab082d243e5bf90f491573c3c0b88de4882f3a7c0528f0f1156148c6f284170f123d6a2f3c1bb141d105e36597ab082e13f42f3822919661bbc73048ab9f9a3ed4163901490870db41d48e1e8c7f015c31f836d1c3d0b1616291f28b370e1470f44178d965eac20b4523a412479c163925c882f33bc27e85330e6508a627e944e83bb1b44086c90f1f55029605281dd021a08a420b8d470a46210c17886d12626166c45592cf139d247e1418ab491b72a9c75d4417845204340ee841710851476032851c8eef27b44e54229821a0774052826f1a8e148c421822905e21b4476d8fd10b363b7404094f8845302940ee8d4715523cc405986b9073e2ac43bb410d83ba029408689cf1552236c11444f989f24abcb04891e91b7351c29182f109f30e7c7eb422983ba04344e780a50d72351a086c1dd014a13e446d89f7138e07740528f31073e340c05992cf0eee08a402d80670c52144c4cd85750926289c0868b4a93ef02944e384f903ba1ae479888db85e2148a35cc6f9073e4dea1b7c36f13ed13e646d80a5138e2a440ee84f91f1e3b74485826118b6465a27cc9c703ba02941cf8f3104de148c4218edb0da228247e886b909f23b743fb87bf12a50dee1bd9237245a0bac85249f39ec6272a4f7cda5238d272e6c191c7214a0b8c91b49bd937a3b6a4e3c1dd1a8d26f66038edc936700b4013911291b7077424948ab9cb23ef23c3cc8d0f0e3fe23a9cd55115642922afc6d105e20a540048049287e3e921a9c2f109fa00fcacf41dd814a07741c892f306a60bd417987531a324b3c37c855726f622c419883d507a608a42af91e524f6430446d91192286176c028822b014e04d443f8847020908a672582288abf0d4c05281dd07221d4c37c937b11620f4c1ea8331259e155c68c82f305ea0b0c979878f1e12445c85f914123c6014409a855f1a39239613187a1937a42223a9c0a5138e0d4a225c9b317950d4e05281dd07221d4c05281dd089640d481c83910f4223941eb8e9d06a63ecc487c6f31e6e019c80848e5814a07741c88fb31e6e3eac00994d91db91e862259035207202940ee92f307220f741a58fb30de622646868f371f56019c032960926ba3c0436687a1201239d42f593da91b709848d3444b814a07741c8844b0ea71be4230cfd726f5112e7d98461014a07741c88f371f56004ca6c844b07ae3b72225c0a503ba0e447d58f3700265364032889908c20d2c979877d1f5e3c0481e87a120121f8422545278efa430a230c0a503ba0e441ed83dd092a05dc78043538d2e1a644e582bc83bb02940ee81f105da149c23088db06a60e645488f8f0ea60f5c76d8edd2852242c3bcc25f234d1d4e29380a506a6288486081dd223207c41768a91228604d41cc86f9057a0194033801500123e3c230903916d650a43f0823503722b4c3a9925a8dc300fc02d8e1b22fe0272230c527206a40e405281dd03e20bb437980cd04021864370846107323e3c79b87e100ca2a4a370c1dd03e2029437980cd0402186429386d105da01b43bc8f93052a3fb4860800900923e944fe943f183a079c92d457185d6496a293c0a503ba07c417683530df20e645488f8f057a) (q (ReplayFast.packedGroup 6 0xf2c31c864b088a3744464420d81de0c1476d87dd02c6358c052809f0e5229842fc8de10942006402b836d1c3e1da427f4199860a058c6b180a5013e1ca437697a71a4a37740cc83570796434c68a92b48333027c05281631a4a1ca4bd385a1060a2a1c0e286ed0d9603bc76d85930dda1b2c394876d0612395c040817b09fe3ce20b1c305014a027c3948edb02c606641ac884281471db405141c58e525e9c0738ddc82c703bc1828edb0fba029404f8199041a57ac1cd8e1f02c610c45a581c505fe57e4131848c88630294af5872907aa057c03687510dae243a0b1c39b0e52058c2b587730b5a1bb44bd420d833203bc1828edb0fba029404f8467041a2d2c22582ff0fea57e4c0e834d078e10c470f420d8e520f3c1ea87550ea21a5ca1a90d30bd20832233c09f01de0c1476d8199014a1d9c54384671c3e0f7c1a68ee288cf1d9c3b683c7142e16b4c0e84668ecf1ca41e783d50fe5164e737877286131db43b483a1088a3ce20ccc19901de0c1476d87dd150e029404f81551dd62fba0ccc3051db6029404f87291086066405280ef060a3b6c47d87dd013e1ca43a683091dd613b42d687730c32393a276ca870ece1d8a184c199061203bc1828edb013e1db42764309814a03bc1828edb150e027c36586ed0e2a39bc2d64199861205cc2c9819886130c242c9c305150e029404f87290d961bb4bd38597014512368d18799234910c61318a52860b12340528493060a0d6497c809f0e521d4434e981d0f3e0f7434f873d1c6a1b5c6ee8d19060e2aac77140c59e2256f40628e72860b1e7c249848d013e029448f83dd06ae0c146c2915f1d3d0c1605284930f3e123448f83dd06ae0d34077809f0e52164c21889c71fd23a7c4bd8b051a7e02840e2c1c50609271e04f80a51a4a1bb486992b50a26133430c874d01de1f749ca84950c7219042a6823b09465c5ca7c4593814a124c3cf848d07ba0d5c1a680ef013e23ec2c98e9f12f634fc2d6856b1dc5164e3768d250b26434a48fc493091a03bc052809f0e520f4c03687551bba1d44c0e92f90d2e1a7434f86d721a61cf42898e35123e271c2ba95eb1efa1e6462e49c7814a124c1e98755013e123439487510d2e434c28980ef25f21a74c0e869f0e7a38d448f88c90c722d0a48fc6710ad614fc7718d372b12208e2f894008f3f029404f849307ae1ca43a88ddd0f3e0f6474f88ab1b091fce3aa87510b2e59fa3cfc3d70e524c723b5c9b90439148eaae890089f71ca436b874e89db25ec2d644b18e5210c2246c0ef014a027c3b68769088a124c1e683c91bba60743fa8ac488cf1f743f944458e5209b436b80a281df03bc736443191561d3a077c0ef014a027c39484311fd63b741e98750886327f407741c5891a3a8a0ccd1a50f36465a0aac1550f3e1e6491b4155a46a1e6c93a40ef9dba124c052809f0e52247c07795eb073606640ad815f02aa07141d683d7121e01b20e2cd6707b60d5c2104199813e029439480ef07361dc437a877509a25ecc48f8f0d075a57e40cc84211b0d066605096270c32010428040ef814a027c3948edd01de0f5c1e887750ee21344b5b84ec81df029404f8729123e3b741d68e9f01de0d341e4843081df029404f8f0d123e1ca41d68e9f161203bc03683dd06ce0e542918f7d088a01ac4e383b11156528428d853b0332033c0e280a10b5a57e43b589ab09f5071630c96fd141e1fea0ccd1b521fe43f488b910321b64434889814f00aa1ba421f86bf01564a5424f803910a6223444893cf1102235c41188c304fe12c4256819908ce07144c144459156528428d853b141a111455a813522663f6489e4ab5a1460ce48484a0da1fe445c8358fd9222503be0528f0d123e027c39483ad1d3e2c241ac83dd0a462834bfc80ef19ee5bf4afc8a0f8fbe1dba506c09f014a0d641ee8367141a22aca504a0d8a36151c2a1926d217a283c74843ad8dae0d5c3a840ef81920d6401d80ef0a8e150c1d6491f814a027c39489bb0dda34943b796fd014a027c36595dc8ce7460c2df927e888b42fc09a914082b305642228ab4875b0284a29861900ba1402194c33522290c0e25284a71665056650690da813f029404f872f02b20ca448f92af075a2b7c04f80a50e5e056419492af075a0d441388b970ce60c0c36581208ce70ca4377809f014a056413886cb180e19ca56fd09d25b92ad689b813924690ca60ac80a5013e1cbc1a68d31156a1b5c48f92af06520f346038ac59d3e361255ad5eb172e284e1388120923f2a9c0acc0a5013e378448f81590606056448f8a611b0d2836882813f2229247e04f80a5069a1cbc786884391561d4231fc0131425056676e8159092511160a28137227d0e167da8ff9067e3d2a180c0d515fd056605286cb25fa027e052830104da1b5c1c2809f088a056433883f1297218e4327872b0c7e2cc448f801900ba2be231fd4b90c9618e43ee8ceb0dae0bf424e85192702126caed8e172ba232a42a64159860202942228ceb0dde0c04052844519d600fc04f82fd093618fc02b8159013a13f450646ef956a2b9a222c385180e111437785f90612361a377c09f0dde0f3456246ef888a361c74387830ddd18fe1b683a91c6d111604f8493013e0e140528301088a0f445624445ac3a1b5c1ab87510d420804b73979705f6361c56f8e87052a) (ReplayFast.packedGroup 6 0x3bc05287290df2434c3b882b91c6a2dac76d83d30eaa22c495a80c502b20ab43cc9221227e0e0c93142ada28242fc09e9274818b0664052809f0df2023486982b91db60f4c3aa92b50a261ca43a886d50d3a1dc4458936300da03bc5b582ed05ea0b0c137844b0f423acc1b68ca30ace26cc06282ad0fd24e5432780c118ca54fc21793f307ea112401296f7035e187a062c7550a361d4436a92f9058200540628477100e101423e840b2ad2078423488bf1102235cbb98da123bd031697c936301890ae604680a50e52027c37c81990ee20bd407788ab0fba1d44afc83d306b223945a54199811a029415c8dab03320dbc71a80a503322e5c04f826f057652e439588030c861bba15dc08d014a0ae46d5819906de38da0ccc0a5057203bc394816316d61d4c2a181992f4e0c2a0b1c49302c50ae606380ef09262d2a051c0c707ba0ae46c2408d811a027c051839913790ae61ab8ed4811b027c0518399172e023413780a507920f3415c805b11420aec6238f750c361d5478685470a86250cafc42bb813e028c1cc82b9014a33ac1e4806d072202341f142b981460f341e4809f073202340528755057214642a1833b0576361219dc0a507921d542a183cd0a32027c1cc8fed1b0e0aee5138eee8573028c1e6809f07322e5c046826f014a0ae46c28f0d02421b5c76a42b9814602941e4875500da0f3404f8391073202340778fed16da0f8c22592ed0a661c0ca3e873285571e0c63f40a3814608320ccc6d706b61d5a051c09f01de02340cc80a31cda301c02d839f0c6650a4a298e1b1e71071606385191395028e051808d0ddd028e0528199011a028c28c89cb01de02946c38b0513ee1d4a051c09f073e029439480ef018e3ce436b80a316d9066604f80a5055609bc24981c5172e066476e41c591560ae20b1c0ef014a3b745a5875313ee031a046c163014a027c37980ef26d207147f780a502c6027c3799369038a0e64365871b0c3203bc1e4875525f20aec02d8ceb09fa5eac78f93db092a47b425987d3011a10b4224935d207a1e2481542bb814a07141e48d310e561d540b1809f0de64da47f680ef16da361c1cc86cb0e36186415d844b0a8e152405685fd0bde17d494e94770406307403890c30f1242f215dc0a5038a0f243aa8163013e1bcc9b48fed01de2db46c3806d07221b2c38d861909e6150c29f87a10576244c14a855f1302002419d8fa48577328c1b682df21fa04d489841c5814a058c04f86f326d21b2c137849305762e5c4a08edc82c7071476d809f05ee0bd405280ef0e2a2d2c0b180c685771b2c15cc72908c1071604f82f50925058e3a981598a8616ba077c0a5013e058c15c80ef02de059c0ac81c506b214641ed843105760b1676a8d86838b1bcc3658f370e364d5403380ad0a8e581a0acc2b901de027c1cc816f02d6468c3c491a881df02940b182b90a32027c0778dab02b207141b78d3f1c6a582416289f2838b03bc05281630572146404f826f0e521be43b98f6b057a005400c8bb9038a272c2588d8482b30ae405280ef1b56058c28c809f1b6a05641b78e1f1a7e38e43bb82c58de61b2c79b8fab0e3601943f086190f0d03be0528163057203bc16292af06d50b160528519038a0f5476d8497058a36121eac09f014a1ca445580a281df02940b182b90a32027c1ea8edd1e1a361c3aa85430a6e03bc3bb8d310e5e0eaa077c7290df21dbc3a880ef0ae90f5684e8edc858b05944e542b987aa058c04f80a5058a0ae455382bb87e219c41eb83d12c1225cc15d86390c9e1a5c59842b985723b72175c2eb23cd0ae615c8f0c85d744c41c391c285730b141e883d707aa058c04f80a51156111415c8e371b0e1d445c886a126e60af4754800900ce019416f82eb052a3ed47db935d23c51116397884285730b141eb806d07a20f540b1809f1f560ae41f142c587aa0b121a8c72f06a21b5c50d43d5813e1be4052816307aa0e6486982bd086211142cb8efe888b029404f839907b60d5c51087291ac65e9c76a44318df21ca41cc877121a60f5c7bf85970ea90f5604f816307aa02943948f390dae124c218844508c3028c76e44458df21dcc7b596fa88630f5427d8f3887ab1be41cf84608613289c3c1927882c7058c184816f02d6027c17a848c8613058c1ea806d07b2027c17a82ed014a0c241f1872f10863b6a1f1cc7f0f0627b219cd135067244c2184c16307aa01b41e7809f05ea0bb405287290df21dcc3b888b113da0c242cb87991ef90db655a906a8613058c1ea875501490c1601684ae82c7058c162ce6d09262a9a106c4931db50666455894082c739b404f80a50df21ca42498edb115657743a880e701461dcc2cb851302f615d417b870281471be413780a282b309bc39486f91fd623c435a40ef8bd217eca1a409f81de027c052830502c62a1c76d8d6303322d2c0ac820d07c20f8c1ac83570eda1da49cb839b1d2a02044018ab3148e23ea0acc199060a2a1c0b180ef014a027c39486cb0dda056405183e082b302940cc8163060a358c0ac851918b60b120acc09f014a058c69287290dda1b2c182819916963b6c54380ef02b20c242c9415982b213f4063419982c60c146b180a5033208341b6851902ce10821b6c199041a058c1828d631db603bc04f80a506da0f6c1ab8e7886db1ca43b68769272e)))) (q (q (ReplayFast.packedGroup 6 0x1864b8047c9a76a543c3d24447970e318c61587c908ba12242888877279e22ec223983090c3421c402864b0c8e58243f486712d2a2a4477286f91526019c3b986770ae9210e1588a9d270200823c3c5910f0d174e5848d530ba6350a3f9c29b091247ea3f2c807264a11f23edc80705191f26631829b18f11f1608b808116350ee61dc83c315b91ece0c5891683df197c238417f833a181c10481ef10c23b840bf46fd97122e845d188591751174e42c8d788a534f94a00428d803e004c005801b05191156ab3931f2ac910b66e58db487ff0ffcb2043659a921c14731431f8692594215bc7e10a521152146d6c72bc906d62128c4d0ba506b61f9844d035a0064b2e41ada7860c8418f83f30f660a2c216842f036a06b43e482b685174f0c18f8f2f2d8e0a2c14689390df90d861b28361051a4dba3cfc01522511e1e1e189ae8eef1a74525417f967a05fc594476b84e609b454f47678c22245404795828acf06bc2b3476380ea268a3a9c6a50d561dc42b9473383665572393c1b30f8e1c9c58c90a68e4709cca0a435f86be0d9237dc48315711bbe2048ada8ccf1f7ca2e4633819e087a2b3c287086d0eee1dd85668557279415597ac888b197c22243f58c220fd20eec2f103b918b6058876a89630d2c25846218742232a30fc1570ccd183e1798f748bfb0bbc70d415182a22e4a2fcc7db1c4d17d63508b7c8b4317c45a044eb878613aa2cbc5bb131d081e40582068b271f7ca0944599b722dc205dc5f501750b5e16b845880530b5c014458d8cc23f222b7cab729ad046609280810231159e1e18ba087af04041eb43df8b120f7a088c3cf2aad037e28985972d42044406f41c58fca07122afc7b50f8e3b040a445478f8a540a240c27304e212045314533890a26d227fc4ff142914a62da860f152513feb048a91121513eec1691fa89f353fc55744ed8a1e2ef2258c0b31d4112bebd794fc89434ebc5f9449791c64e92246c8c52c11122eac38eb888d3116c63c44678afa27fc0a44461841231ca222c80108891146481862d0a51112e3a290f0888b082c47544318b4a5a2a1fbcff509e61fd21fac1f92f010fc60e9895908a50f7e07e8209019e18844d843d7947a5204a7443d5973e161a1e9caaf280e26c21dbd3db16161ed4a238148875b082407e8d8f252226c21d1c3bb0ec24ee21c1c209038e0cea1b5c7b91ced0d76a43946c80bb017496940598c164af404d805900ba4b5a1acc873294d07b6303819d03d90d4627a96788677181c4fa819d1a510cce2c4938c8617033c53443099caa116c74142f79806397c22d8e8a85d759f476942c588ba3a2215ec2df1abd0aee303819d1a5223fa15cc16f07bd0ace7a68e8a855b16d464a42ab86f25522118d5a718cd08360e382090cb206746958d34838b0fdc22841998ec224da0acc5890461055612586172955048e5a68ec30b1a3b2a07ac0f500e201d460540f596ae01dc56a40c5adfe2ec2052cc271ae1028e2fe8a6c813f13847aa85da811b027c04680a3014a056c1cb82f30331029606289bd014a031476d809f014622ac0468edd0fba0e5c13787290df21dcc7758762818b031404f808d01460e5c44c80f515223de4b0482c481eb031404f808d01460e5c03080a507b20f4c07a8f0d1b260b04b0487e90e523724c0e87730ade4e5431c88c9015e51dc21b800681eb1d5403695eb072e22643fa8703303a0f8c09182b2818b027c04680a3014a0bb469d86a10759028e04f808d014a031407a80a3261e4dcc34b86a5092605645488edb1dba1d440aa8a1306b9056698786fb00c23cdc2508eda82ab05445c9826f212a00ec799815503a61c8ca14415582a22e4c55d96c481eb027c0468493018a2a4407a96091db903d6046809f092603140308fa506f6358a062c20d0146027c0468061014a03d417b82ef130e05542498edd018a1f744bd94b9103a01bc5808f3882ab027c07a82f7011a05740aa40f58146027c0468061014a22ac0e2849302b203d476e937925ba3ce4aa896492c124ddc40184ec838b029445580a3011a056407a87e11cda4de496e8f3902a60ccc70b41598146027c0468061014a0bc43fa8e6d0fba1fec3078cd102b258ac160415991561a8471782830ea1028e24980a31db503be2ff93588147027c04683a3180e39b2046c0a3013e02340ac82f301de06667ef81631e19056604f80a3011a05647b586f900b63cdc7b180ef014a58240b18e391b0a2dbc1b783b706a227ba0b1cf6b0df6016c79b89871fc9056610680a5013e03bc04680a3018a0bdc02d898709263b7470f87dd297225ec1b7881d0e5618fc19740c585de0bdc39486f91c4a1dc49bc820d1c4a50a46e08de90c7e0cbc79c40a3811a03bc04f80a5018a058c0ac9355014505660b18159018a023404f8e351e1a13e41b7416382c60564062808d01de027c05283dd06b20d341ab8ea71b0e38dc5b68ea905d60b7c2454159818a023407780a502b2457c0cc80a396d60f741ac80a28333457c5b581c51b09056604680c5013e1be415e80191f1e0294394826f21a61dc44558bba818b0aac062809f03320bb417a808d014a38d47868edb07a65824957806d0eaa236c0ac42ab818a301c062809f03320bb417a808d014a38dc76e83d300da1d5422281599d9e0aac2a18308818b027c0cc82f5011a) (ReplayFast.packedGroup 6 0x1c2cb8241ad93d21fea0bfc4a509461402064c08903d5020e59e8af509122ca202fd5a30106017c24a808d04ae0944064817f13a61f8430a87b50ff6427414581ad10ee05245d98cc113a22c220d6c65f176633045848d431a9603ec0cd846082ff032424a808d0106017c6c4825104ae113c843909d0ffe218424681c307ca32fc0bf8d4114863562064c08d00be26ac4d680c9071e3102064c05f187d020e02f8495011a09440d68083019242746608b0903c2350c2e98467255a02920d6c083092a0234128866d0192078402f909d05362c1c6a08cbf1aa2119c42c96ff255a35da041c495011a0944064805f1866308456c909d185e03ec288887911f2215480b8c37255a30e42c795391b6e30ec0358599275a4ae4b3e89ff2a4a020a064c05f092a032412b825116e62b0c5c48ba3213a2e8437e8511255a21e45d388f9147a2eac3db8bb08193017c24a80c910ca361c9cc8d84819309245d7405f892a017c04680c9213a08341288257045a06b41078d2315ea33f44e9820b03de157c676420f841a095c10482cb13a61ed4107807103de27440a48b0b045d083e4e987b50c2a305c3f087fb0cda0edca23972d166e0524086845f0cc22ddc6cf820e835b125402f808d04ae0944064909d041a08b4336849307fe06b4691861513a61f843fd8c170f920c7c3e9972d0cc22ddc086823319d906b60648493011a42741ff849500be095c128820d045a19b40d6861513a61f843fd8c170f920c7c3e9972d0cc22ddc0868233166e01c4117c4671c0906b602f8495011a095c12880c9213a0834116842d035a2dba116d09d183e2b5c5ce8bcf0c2a0eec07d822d17ea5efca5280d110f2304442a92ad18fa303456589ae845b2b5c84e8bcf01f608241dd8c1f0c2a305c3f087fb13a619b424983ff063e1f243e9972d0cc227fc15b8b77021a15f40e1820f045a5e74b52420d84a2095c3f4908726f258244308639091a17b40e1867907ca112445c820d02fe19b41178af300e233ec15d814916ee41dc84d8ce319b508be1a8822f29ca21d4463847916890d463368071095e0aec0a48b7720ee42bc84d82d517aa42fcb36871c845f2c9c2438b4482ff2e6c5f9817f08f25124a72420d8fd20a2c3fd417f88ae2fca0b1cad512a20e3a064d09d092a017c046817f045e094412b81630192348c1068b6e845f427412b8447183d05fe0bf8495011a017c117909d04a2095c336829b04a2095c1dc8071041a33ec679820b0cbe072422e82bb06a108360388363041201c432f845d041a0d460a490af286227fc1a880a0877309441f9422f811a427424a825104ae19b4117829b8c2a1f7482e84ff0ff508be5f58b9b305a0ee45e6417fa13a1254046825100be08bc9cc84470192058e59e8cf500e2119c70640c9892a017c04684470c2a0944336845d02fe032466e820903de08340a488771c0903263368615088e1174038816304a2095c1e480c882c7058c78e964481930a6c24983b12132028406488bf255a345c48e8d1082ff117457a817f029216d4b2287f31651111e30a825104ae19b456b8b9d179e2fb41e4c0fb077212247bc8f732c8908be84e8495011a094412b805f045e307c69182cb96de01c42338e38845f125402f808d04ae0944117909d0fb650049578493305a17ac3f383c907e601c41658cf306c7119c70542cba13a1254046825104ae1174165880f215e496c45f90d28597117484e8495011a094412b805f2842052433083630e32426485b90b3063e0b2c84743f391762c9c59d829b09f61224579436393fe198405088bf09ea4ab486992cd130254ec1b143c997362f345f583b9853612248ff422f845e307c6918b6f041207bc73b422fa13a1f6c4039401255e124cc1687e70fc62e041a492cd117e08bc119887b041d08ce22f820e845f083cae78bea841f3bf4857405f892a1bec12b8447170e083c30a822f0fc21fec3808c17213a094457580711856124c02f80a127ba4c4c22683b908be31b41f98c8518c632642438232877342c484c90b50716318a02fc495041e111c37d822f213a095c5c3825118562bac03883b90c2a305c4e992ad00be321463184870791017e43997af18562e1c5758071085a18543f087fb0cda0ffc3e492cb120a31b43e9828d0c76117c15b8b772cda017c5729074879332146318ca11f2a03ec2c796a4845f125437d825104ae111c24983c9045e2baa37dccaf088f083c24a87dd213a111c12886150ff60a2c10787dd088e18543fd905d092a094412b867109ff2c5c4214447892a083c2238a5109fe0972223c20f273242742238c81305a2e0c62f8c7508ba1bea223d09d041e12546f18fe91ec218743ee82b1272e301c3df8647100a4c4c3768773289a07d4aae81bc841f083c658422f888e31e2107c495118a32b412b8251213a2284843886119062e1431c85ed038619e42be8ae900e231846148487041e3f8411748a1995a42744508494918b4de484e8cad114360b412b8251170a31dc6308c290912228245fc0a12caa4ae2257c07108ce3852145c615182e421c2f19609095e192c98980811b964ac20d6c3ff041207bc73b83f3035a0a2c0a48b0d085d21de3e3937f0fea1f7cadc4467838e03ec6e3887710f24f3c42a81ed08ce36da45dc45d167522c630c86669143117455c48738fbe)) (q (ReplayFast.packedGroup 6 0x4ba23aac33125d91d4e19892ea8ea30cc4981474d86624b9a3a5c3310fd91cf63a5806c86b70d6c036435786ae01b2142c28500d90a661988298869f0d3c036435586aa01b2074c0e900d90d261a4806c869b0d34036434b869601b218ec31d00d90c86190806c85270cc4149429586620a521edc33107b50f7619883dc864f0cc419343cb879601b2079c33101e50cae198832a8e331d3403640e381c601b2386c9ff12923fd49a2825b03625f2a1e3c9cf03e20f1caf04667a55a185433685992cda23d4a6692b9099a18d4092823b2ede3fac4a286672bba1c549bd83e1139d1c2e0e48d331305007e099801f00d90d8663d8a1f00d9039e073806c81eb0d8403640eb931603ac2af80b308f9031607a80c48e0b43ac87190691fb243ba37ec9d5291a166c19a91630b7e487a37dc9231b511ad693b91e1068248d2359d1a723220d048cb43638e6a128a008c01106c50d860088360823b004408e40e18022038208dc011023514a600885288d5f00443b340df8022037a118c01104611aae0088af88a47004429146a5802237fa090c0110241075600881d48d3b00444a045f5802217d2337c011148d168600885a0896b004425a40e580220392332c0111491195600893cc8c87004439e463b8022217230cc0112975104e008841281230044048461180223f722eac01117e1145e00885168ba70044a2d45c380224f7a18dc0110635037600880dc8b67004449c44c78022131a2b9c0110c850e3e008838e8abf0044992452f80221c32288c0111625142e008890089ff004449a44fb80224f9226dc011278d12be00892ca894f00443d644a58022142a251c0110d690096008802489431e0c85f448d98161c145d844798d3e5ad2233c5e50be6081222fc45f05c2280222fd1bb05aa475222bc0110fc911268f18d99246d0d4602f835100d9111e03681f120ca5762216c7fb1db50ffe364803905c2136caa0977287e719944a6956d0ba90f266dc8cbc87774df4a0b81ba86330d541768fba860700446c987510d5a1ca44a042d780be2b1c03642b189be0b5a141c2f50219068602f8754824f0684093826d04e628ec20a86b10d3e0ac43e641bd81da07c20d0c127151d05fe138826d0a5e3cd2093c08d00be1ab4138826d001e007434f849504b203ac3a881f081e31a5cab840ef8c72552a040c01104e2542a011d5bd18aa5e8414a401f8a36034c3a4875501e2446200cc16f03e1004600c805f00da1d14355869d0ea236c4008808109461a9400f859d1fe2096438b899f152d007e6d88c23003e017c03680112eca25dc0699118803f00445514019951a0046008899d1b62004404086ab0d3a167469383030ae61d3c3ee930d2802054c0af89f1139d004600f80ef1326007c4b380111382064c251819d03362a144cc8a3e8023006400880ef024e026400f86ab0d5e1acc352869d13f201c40114127803e03bc04080110032049c04d86190e2a05fc2cc8a88824f007c35586af0d661a9434e8655004706f400f80ef0102128c008802313ce59f40dc8a7920fe164473f85952101007e07784a300221aac00f869d00be03ac14181a106561d4c18c89e714ae1d3c2d789cf07ba1c54a518fa3024d0c6634e805f00220c6414a80ef004606e40a4828303421d4c2be842d0d56007c19580eb00da02043a889cf05f63e841dd87b704a223d43fa8a0b0f6a42344cb899515822f621ddc28315790c66355805f0d3a1d44093c05f024d068602f86ab0d3a06843a881268343017c008869d0341049e008801f01d6049a141c01f00be4e6404087d9064e004407586ab0d3a1d444e781270fba0f7417d87fb0c2a36c20d0d0df052903be1f980ef0342023402f861d01021aac352869d16ce126c3ab88f5024e327410094ad2bf108ce3a29118834303bc1f9861d01021aac34e8967138236c45b38a7d0e9e170a077c44701de095c6d840ef81de0982093c06d0d56007c0f895d904660caa077c3f30c3a02043378b15094e1aac252801f0d4a1a7400c83ff01de049c5ba857b256219d43b890050fba47240fa95f914b606843a7831904020a0c19589ce8633008ca00940a81df0fcc1ff86ab0d3a112433a874f01020fcc22485990c3a0044011801f0d4a006418c823303e208041dd80ef2d461fec3fa85ff0856080a077c0110d3a0f1c3fa95f9053210ac07743bb8022006417c809c86330fcc4e7844907fe1acc1dd877708ae0c640368a0b079244244e689c088af02043378fe2877702043378023003e15ac60383bb063208745ca43bb81021664251801100da0eec50583c9127638b491f444987fe1aac34e83030ae60e841cd874f139d0ffe04084a3094e5f4a1f9c61d0102004400f80eb01da017c1ff83f3088f1abc1258dae87ff004400f861d01da02045b38db087e731f413043c98782259a1ddc2cb00d90ee62a18694876f193431d859f0a990d8e3f593b2817718140e4819d293502de3318cca80c702ec05b8063024d045e08b83aa86a357647e185b2863f02e466487ed0ca10b2eaec936d0b6506d621381b485774bb44c042b78da204ba14dc93d13850a2e33296c284670e541c98b96814b02945844117822e2cb202fd59900bd08be6768bdf13a231b2116c611111e55dcaf0980a841f5c5c6e5893e841b2fac5ee84a1173507be655832e83d7) (q (ReplayFast.packedGroup 6 0xece7fc9029148613647c18dbb1b9a00dc46f883f0766021c0b68f9a810f09b42dd85ef0bca140c28087e5010d0ece2da896d1492011451384d90be6291c19b89b507660ef436b81a10a32243c7b78e1d213e52bc1d485fd1e45291e51f85b500be45ec5234a49944e418a043c08701b9291e1e18d60948728fc5bf8dbb0b6a17942f78a470a06289c51b8a431f3605dc4b680d11809290eb0e8a431eb9291e51f8a4719d62dfa521c5b5148636ec51b4a47944e29162da8dbb146e40d4521cf4b0a4a40a20aec6490c8a16ec043815d0182009251fca3f093a16e42da85f10bca46cc8aa8a3f093a16d42f885e50ff236ec3844a3f8bca17bc28386d12e5a45542f992c30b6a36ec7d68a1e947b097c2d2825a944f289c2cf808c947717c42f984531e8e3d047a28f3d087a0f0459d4a2f9e960cd47fc4a278c8a17bc31a85e50a96153428185010fca0d6a50fc14917f9286e17d87fa942f179431a90a1142b19e40464a0b825a284c19c446f9e0a32c45b78ef908de348a4f3c39526f50ca6910832924691bf679c805f2af2013402486fd029125aebf890fb0f064692282c1b312d50d964f396c128a610dc282836493cf102c20a9337083523264d8872921a6144c464455f8abe1942016c4df1b4200b4bfb49c9831e10224d5c135010522fe46080989147408416a8fda90af496c16a92069087231432847c18be617bc2dd8a0a88bf3c3c05084fd08be3bc23d8d27b0ae24302307c60f2b3e00fc0f843398672436a3b1c6d700920a523aec25927fd0c0688c80cf0601178ebf68745250114ae33685b50cc202f2227d5bd000d105e4d5848b272a272c2f88b8a864f4ffc7a58fad158102f645088bf017a0c9a1a3c9b12cd503fe5af911881f703ec07f8ce684ef031c13b8ce1091238ea063c0c7163a38044b78df6829f4edc9ec852a818f031c02f8df6818f38040638cd51bee094424a40c7878237dc70080c701861ec49568bb71bf22f1c2c88073038e053c3ae88531bfa4f3c63e89830c162722063cc59018e37ec0698df71c020d1c5e3825721e90d1e6fb8e01068e37d40638dfb0cba034c52c90f510d209447708cd5294e53846f985e313cd0d1e70083470ec6113c70240c78a3604cc06383dd082e1f2447188fb05da28340678c58882f38046fb83c1068e07c462c80cf176e4ab45e38df90b2201cc88a8a6f0a76064c6ad89c8818f38041a389cf1e72210c01f8009001604cc20b80c70b2a04aa1a3cc590f620f046fb8e01019e0c341a38bb7255a228c5e38df910ae2cba3d8c01f1bf51d8e7029401100e5a4a02cc66100b11cfe205873e822316143b1410f821e04423d5c2d519b10aee15d829a8ed71dac09347338b0a1f0223ac7b108e90d76138835c8c3f011430f40218042049a391c733024d1b8639181268bef09cc3d584a28beb1ab42fa42af855e1b822d0c5f70b4123ae39188ea94272f545b08af302022c9a507c98705950cde7f38ff9066e40d2162cd65058a300202ec5130cc60172505c0690049280621287fe93fb4a744a049f9814227e40ce8bdc93f3431c83e49f7883610540dd818b2ad519ce7ec867288eb11d465349f59142272cb9e49f3a5661e7c60d49c58cf2271433f4285850a2a92479d07b20e616fc83c45e9ab9619e22bcc5790aee17a4628415b85fe056c1f043638abe11fa1aec6ed06c5017602e835d0135017602b805c8ebb0ccc4278ee111e61d72030c0612abd23a6b418ac88a7f14fc47449ef89f620724f4c1ab0049279e2438e0493cb00ac13c49e38da2238c46589ce93ab1b5c9b249cd8b46198c4e049cb8e6a0caa4e3c6d71379270e8c7879722d127062a7854d0dae14549b248c78caa08d21e3c8c72f590cc60fa859280db0f1c036401f8662007a075c33101d5111e198844685730cc415c40238662008a4dec331264d0c0e198830288f30cc423c431f86620c7a15dc33105750a6e198829a85970cc416549b9aa6e01b2070c0e100d90d7e1af806c851b0a34036405f80be01b24dac33129250aae19882aa93670cc464d448b8662122a4d8c3311b2526be1988af6855b0cc415645ab866216aa4d6c331193926ae1988eb893470cc4ae4498b8662262a4cfc3311f0d26761988fba8c5b0cc4316424d866209324ccc33125f1265e1989702932b0cc45874993866251da4c7c331189d261e1988be692f7592c036497794ce01b24b9ca9500d9259e532806c8cdf19bc036495986622cc24a8ca5d00d91f163e2806c83e70cc40f9494d948a01b2332c66500d9250e198958a92770cc449d49418662544a3afc3310ebd24fe1988aaa927b0cc44dc4939866234c249ac3311f85247e198952c923b28bc036491586623062464c331119122be19888ae92270cc467f490f86625282482c3311f412406198980e91f70cc449e48eb86623db2472c33115d9238e198979691b70cc46c848cb866251c2463c3312ea923161989742917f0cc4b9848bb86625d3a450c3311991223e1988dde90ef5abc0364865ad1e01b2430c9e300d92176b65806c90870cc4afb47ff866259323f9c3312bf51fb619895f486370c6c03640dd81ba01b23f2c3311f250dde19883768fb70cc47de42b5856a01b23ecc3312b110de619883788f9b0cc4a6a47c9866241823d6c331209d1dde198933c8ecf0cc49b847578662) (ReplayFast.packedGroup 6 0x33ac2da85bb0092069c0df802d86ae1d8c17682fb058633ac2da803725ee41540b593ff03c2146c8148f23205e3f34029802c834f02541ab804919d609244e381a6849316d42dd81bf88ce06e20d3c5f1012a0d5c3b182ed05f617bc2f285f30c7a09b46758049026205740b485690ffe109422987ad0ff2191c40a902503060f3475285b50b7609240dc41838c9216ec2f989dd0c320aca0b4c6490c8a05a20aec2ed05f60d5c2f785f10b6e1f6437f413186ae1ffc21286490c8e378423f40958b6a16ec04a813102b905a606087c082bb16d401b92f71b76334404a4131809210940df4095a06a057404a813105da5ec40d34131a5e63f9c09886450c6a16d401b92f70aa6060c0b48f4a83074bcc17680370c1e36f40b894ee82d3017c2da803725ee5e0c8148fad1c2502560ae80950b6a00dc97b86450c6a154c0c1415785f63f4204ac09502ae17c42f984530c8a18d42da803725ee05742a98fcd201640543d6843d1e9640a48218f230a4a10447468e3f09be05a4817409582ae191431a85b5006e4bdc0ae855305f25ec413487e5012909a62da803725ee060a0abc6450c6a16d401b92f702ba154c13482f902ae1b6c4cf818284d305747a5815d0c8a18d42da803725ee154c13481570f6a17c42f9845304d60a047c48f2d03ce406a140c05f0a4a0a048bd830920290a062da8c89186a067474184e71ab909ae31a805f2f0619142da803725ee154c709902884d35e0c2f885f308a63f348059015087a3eb42da803725ee2de45f28c3d01aa3d4a0aec35502ba1eb481a81a7901e410a0aeccd30b6a00dc97b85f10be640546dd9029201640bc36d965906325e0c7918fad08a63f3426f843d17c5055e31a85b5006e4bdc3228553148904c681a833d1e9500de01b85b529624ab404640878b6a3f9c19b8131145d00de0ab8ff9147e00dc2129015010e0b9c17282cd205e3f348dc8f22810f057451f808722f6017c51387431ab9057651f8037084a20ac51f808700be00dc21286490c8e069c7f3847f02ba0d6c810900f0876412a0d3c157147e021c1f6917b00be00dc21280490f52400c810900f034e35347ed41a78b7216ec2f785e5056a3eac7b1850682bb055c51f808722f600dc215804904da0c345df81a704d2057487389e107563eaa0aec5ef0bca141c280815d00b647b47cb426984da289c51f80370856021c8bd8157034e0c345df84d90bde1794134826b0a0e58b47c8426b84da439c4f08f1f20523d2c791903d1ede00cc05482e51e923ea484f426982ae3fe20d3c05f0be217940d387f9202a3fe41b88d64834f0c345df90e7034e13f47fc903d0f1a40aa0d3cff91e963f34791903d01520b3c5114157947e021c1f6917b00be00dc2128049144e09b41aa834906ae055c0d381832069069e2da85bb0bde17943798b03073228841f08fab0a0605dca6781b88307017c2f885f308a640a480a900b1e963f34292843d1d05055e51f80370856021c1ab835522f6289c0c1809502ad060e2f785e50a02141c0ba8a3f006e021c324834906aa45ec02f804904da19142dd805b004a03041cb83e0812b17c42f287f9205240548178f4b1f9a149416a8d76810f28fc01b8425085617bc2f2809502d2141c67580950bca17bc51f8037085610940b4850705f217c43fc8a27010e40d419e9029202a40bc7f3852525e635dc16a8fcc82d31b444754157947e00dc8108425201e3f6c21e85f10be6114c21585ef0bca141c3fc905f05f2228c6a84087810e060a04ac087006e02543b181691e9502562f885e5147e00dc21581570ff217bc2838087145e3f9c2128a27051202541778a3b02d20ef42db4169903e3fe20abca3f010e28bc7f38037084a10ac02485b90b6a16ec2f885f30fca1b441ae8295268624240dc92c102ae095c04641578c8e17c476d8155102a1924323847b05664092043c0370092289c13685ef0bca069c13483372d1202cc043815702d21f0428382f10fb509a651385ef0bca334c283850102d24ffa0d3c0370bde17943b181a705f633ac28341a7806e1d8c51f8425085609b42dc902920863fe4805849f0d8a1e8c0d387e521ce14bc1788f23207a1c847e688312241069e2f785e52319060e3a28f5c806f069c2f98183258617942f78503006e289c7fc832702ee3e6a0d3ca3f0be6060c96185e50bde140c01b826d0c9216ec02f917b05023fe47cd8177147a18641f04183806e060c6758ff8830700dc1d986db030624147fc4183806e28fc1d986db09b245ec02f90291ff240d41aa8ccf1e963f9c30180a911aa225c7cd8f5102e2454a01bca3f0766109c26c826d06de069c7f3826b212a060c13484fd1f0640a47b79035205600dc3608a810a3e312444d42698d26060e136909504d20d6c28c87e505de3e0c814902f20163dbc7e68037093e060c05588a70d0d09ae6f38a3e834f0dbc51f826b07661b6c51385ef0be229241d48f5d0b6e1ea40d3899f05de0ef648786fe875316e42f785e5075214041ae87811ebd0ea627e87931eb10dbe51f83b106de29245bf436f947e0ecc2f992c30bca17bc281850704d60ec436d8a2704da3d2c7d683bd066e26740d090e70c3e0bc41b783a917910ef6791901505ca3eb42f992c300be45ec5d243b3877a0ecc82143bd9486289c2f785e519a60d54283816727fd))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa43f185fb091601bc4ff8679296218e440c805f27fe56b43709051001e2d74106826905f60a24280826a84d30f7402f406f80be25bc1ee84950cea017c010896f27fe122cad682570dc21fa43f185f120a2003c33882ed16ba01bc5fb820d051213ec28892c513920972106c05f04ee1d344c3820d037637ac518406f8242206414480068047588c3e58e490db607c2010c96f001e017c010806f00465f9c9ca90510926206c31c864b000e092436d86dd051209649ff8b5d04650966956860d1366094e062830e84931a6434b805f03e24ffc49e92ad17a65b0421b92df0db23bc42a585950ee60f341cc845f0e3e12345838d7d11ee35ba122cbb727fd075e3c79142818300b4007867127fe150449e866308124a7406080068047008c037c2490925008e01086d303422b3c9568bb70d961b5c36a805f001e008c79c95c7131624f42a1806f06c9008e01086d70d961b4c0d08acf255a198c5db940120a2017c00781d713da008c1e6950101421c7c76a8c3f160e0f7c6be41d78342017c338893d0a6e285c31696c10ca2406400340238342198c01086990d2e017c40d87730b2a2322010c05f0046008423c826d04e2017c4d181f08043094c48680208047008c24940c1ab6a2b6a011c81b00be09144828023255a198c5db824920a2003c15b93951006136c06089530a22125437c88cb04b2083c4a081d70c1627fc29e898083af146c97b87cb029256d450988f31dc644f433991328183003c01192ad048a017c134881b145a198c124940120a2192c327880309b633c43068e0f12a61254ad686f70df2168c5fb92f711f619dc96b80c1036a16cc12e81d72b210916124805f04d209140f84269a6ca26f4a95424580464ab45db805f272a206c24a84131006136c26382590df20f744d983068047092402f81a1004607c43ae84948047092412280228493500402f87d91035091602f899d07b24ffa011c2490c16500402f800f048a2054b0488030f96001c01182fb05da1a92122c00f0492184c0d0805f280241441348b5d048a19dc9ca8413100609ae288820f16a6284c86e426980be0964bf7424983425004828805f001e19c4124825927fe4e5440d8413091607c431c86470c96193c401800709b6131c1ee95ad120a19e4288820f050e1be42d48bb50182133c2d994b104d2304c12e81d715c109a69ff81f1215210045ae825d9426436486a8c4321ad0926a00805f0cfa1a0431c881502de091602f87d903425fba0b7c16f27fd08f6207966283c72ce45f08e851c120e8c3b08e810ac64ab474141bf8e863dea0dec4a12185069e91990a5246e3f648f941838db6104a007c00f071d059e39a87291e61007605081c9038e00740f1830e803b2bbc00cc96321061df4842400f8c2a09b4138800f255a24b40f88f31003a05aca82400f84e209b430a800f02fe3cc41dc892c801f09c4136861502ce003c127886f0d0224b400c400fa0a208f40078017013609c4139848114ee26444b2816980e613220b3c1270fba18540b489bf14ee197c0c189650b22007463e8167034e1c9c541401d84e209b4007801d125a06f20d3ca770c0a25944ef87dd14fe370c47e876a83071854093816914ee09c4136800f0d3e1f74437892d098612dc53d81f115061d0c2c584ab02de4a2a0b4c1270d5a09c4136801d0d4e1a7c3ee805f281e0c0c52d852303e20f644c9416792ca29fc4ef899107aa29da0b1cafd197603f46b4415d95ae253c0b18ad282af015c01241318cb61702092c97112ea252c1c78978812b0964046402d8b6a02540a4802c806f059c590402d806e0d540168745206900de04a80370b6a17c42f287fb0e1104761ca89dc82370bb408cc39907c100de2da803725ee025401685e50c6a046c3228553146e046408e85a902ee19f208ec647023616d401b92f7012a00b436882fb26261c74a5c82010c8a18d42a98a37023209b432485bb0bde17cc2ce857b07c20e4c092811d08fa1fac01f804905665e0c5688f28823716d401b92f7012a00b432286350aa628dc08c863d0bde17c42f985e50b5e169c2b4857b02ae17c42f2842c823310cc7a98f5d0a3e3d5a016c6350bca046408d8131005a069c33d41318be217cc1ab811b0ec60bb43ff842508a60124675826d0c8e18f42f785e5026205740b4856911ca409440a8182823733ac7d68ceb2f0602542da8a1e82333b6c1ab80370be217943fd89b10401025604a8119034e046c0d085e5077202320d3c3570dae00dc32285ef0a8605bc30f890f083d046e08c910f1f36025467581a72f0643b208cc1190c6a179450a411982363e6c0d381bf012a33acbc183570dae16d401b92f704da16e42dd85f10bca05dc12d89dd16420bec176815d0ff636ec3e88287023205a208dcf9b0c6a069c0df80950b6a00dc97b8645034215340bb811b04a216541228dbb19d60d5c36b826d0b7216d42f885e504920bec17687fb0fa20a1c0ae816884931b5c01b85b90b6a17c42f287cb1362296a122c3570dae04b41e694610529046e7cd86350b6a00dc97b8645012a069c32481a10a9a05dc675978306ae1b5c13685b90b7617c42f985e504ba16b4122811b024a0f7414382fb233a36ea0dfc0951bc2069c04a83570dae16d401b92f70c92191c2dc85f10bca11fc6dd84270fa2238c3fd41a7812a) (ReplayFast.packedGroup 6 0x24cc0ea40bf8a4e4302012cedf18061f1c72f846b051e2d3c09387bd0f8627fc01280bf1d8a16a403985150caa128c02c90c10efa1e3c86186ed217d02fe0cd87bd0f8e1ed433086150cda4ab432f8be9017e4fc40f889cf10da09d414d83e9076222d4211892f1b82116c0f140259dbe11ac147894904b61f1c09387bd0f8627fc33085b50cda194410a8213046e101c01288b10946258415a879b0f1e1e0c91c951f13ce4a0215acf9f24961cd4ad040259dbe11ac14787c713fe16a40128291a66a2842012cedf08d60a3c5a78ec5180601cc4ff85a90f8e397c0cd81270cc219b42a98d21097a009414882b5230a41f43c780a105fe460a15acedf0f8e397c235828f139e283c18e87351b46270c0cd88e924750a463e381270f7a1f0c46384d509450a3e3de87c713fe19844a485b50c2a19b4bb4906d10de16740bb816d06c24becabb8e992e5e2cfc4e78ca714310a36956942f0b2a27fca604281805628a4af7427787862d3a139c5432fd909a6212820305de3e420c6d6c7051210944a9818d08ed097e5fd858117f10376b63880713b625fc338805f10ba25444328989137211f41fd8649255e254c1f6826907961f1443b83a501ba05b41548273001e1f7412f861d10bd09ce02f94010bd619e476d426984d25002135cb4d0b123b42134c05f100e2544130825b255e201c4a8805f10ca27142ff800f0eda1d6c42e82690afa2d346478ed11a0a3a246b296eb039603f442788ef0f0e31a2134d6c7100e0a344ed917b10c225dc33286af252e406212ecb4b04ba2d3a064d4f501925aa42ea425d801e2d32129ce5d001e397a107cb47041d0296052824916b201c46064249814a309c03b815c841f2b8c0698c88841b1b4463741d7a28244cc83b980522790636138832513dd060e1c981f082d7106c11e970f22f212cc00a818d2f210336374870709be249449388d7107a3684069829081833abc68284851d1101be010800f019a05ac2d18543057201bc1e388112922070433b893d1346104c34c869b123610240c1800f0ce2001c950898f01823cea0c1c69b127a2f4cb608ada80df0334331816b0a86008415c85a3164214d429e8595255a01bc68c818303ae096cb5d41d79026200c4038769001e19c430b942327d6165c4c5800708123f1c2828adb03ea19020c1c671272a421c2f585ff0be21f8c539929d0ca21cdc12d862d011e2e02037c02102d60ae406685a30a861654590806f0306262cb0883ae83070bd41768f851de105be93d8fd924e105ae066866300421a5433f85eb0bda185c0b5825b10364e54472976c819b05bc06685eb27fe05aca94867e819b1a040b593fe80df02cc40c92af1189008e9ff805e8043414402f800f004217ac3f187e70fd225bc01181a107721a5463e853b00de434c95787f3019a282c36986630ea21eb449d8adb2e750336011806f00be00842f581a118fa1f9c86992af0fe6003c1dc896f20a21b8406686d702410336505805e80df0084011800f03424ab43318bb70bd60ee44b787e90fc617c402f8671092611e41e6841301421b4c36b80c506da34dc957844f1031008e4b780210fd24144007806f00465f9c249818303ae201cb6392af0c220e54be2847d2ac603320ebc06f0046060c007849300421f9c1e6936700be075c0f88a2b04e21d4c1ca841310321b6431c85530f06178a0c1c26d0305075e24983cd12de00842f587e90fce17c4828805f0ce212c49ff898b0c5a198c34a8c7d057e14d4b08865110260eba011c06f12de00842f587e90fce17ec2f885ff20a2017c007867103ae008c4d193ff131618b45db8663255a1a5416089b3254614d425384930db60c1c1ee4023801e017c01087e300de075c106896f0bd61fa43f39051139e07c413686db0ea2136c011866105760bb440c95ad0a22083c12e95932b22382c2438cf2841b24d4295802283af01bc4b780210bf6414402f800f100e4abc24a849303ae12c4450841706f24fb433a8c130aea094a0ebc4932d8e5f9c957880700de25bc01085eb0fd21f8c828805f001e19c4be2847d2ac609a432681f10492263c3e5406f92de00843f487e30be2017c338806f03ae083440392af2fce09ac0f895631702250c21b426b900e105c4e5866127da006cada8437080908360eb806f12de00843f487e30bf6414402f800f2b7a1cfc1a88277041a1d4c45d84b10fb215ec129ca1306890836763805e83af01bc01087e90fc6017c00797e709260f340eb95bd0e7e001c40c87d910f63cea0ebc4932fce1b84209806f12de00843f487e320a2003c40392af072a11f4ab18b81019b1934124406f8dc225bc01085eb0bf601bc5db92ad019a104c24986dd0da20f34050800f04190336037802120a225bc2f58c7d025a1f9c0078493019a284c0eb914080df1b8401087e70bf6017c0378807255e1254249825304d21cd43bb88a1082e19d490b426989264abc403896f00421fa43f185fb0bfe17ac828805f1702558c33c8bf707ba0bb417c828700d2115a129c06f09264abc403802100be25bc9ff86e10fd21f8c0078611072a1b7423b8b811fea2d74212859b029101be01085eb00be25bc37087e90fc617ec007806f2fce124c20983cd0dba1b447fa820d0f920a3c04c80152b661bba106c50704a501be249849504ae00842f5805f12de)) (q (ReplayFast.packedGroup 6 0x3b6476f8615003e2d3c4378ecd0956162c30286591da61d0c49b850f0996138a00fc0251db2007c6018607033a04cc32c8edf0c2a01b412d8d070cfa1a044e88209038e198c2be87b5283e3b340a7832d304245440358ec52b520baa036c0251db2007c6018607033a19642d88edf0c2a01b476692ad18fa3b1476980730cd20e8c2658e2300ea1fdc3da8dd31b3a240c0e488e71d1621f42208d6680eb1f5c3f0870b1d1501b60128ed9003e300c0ce81330cb23b7c2c780d10e8601b47628667043e13b4769401f804a3b6476f861503362a3c03a801f04964fa4af486630121007e76f8615004a3b640cd807503d6151c54786591a0e082404b8ec50b22181400f8193035e05a42628ecd0cc631f476980fd07a603844e994171d161f5c31340e181fa1ed428585c50a2a1cf447e89030aa650cc42a80c30f16052a00fc0251db2341c04b8ec50c0a01d40cd8edf0c2a0384035816b1da631f4766801f02221ed44bd416b8b2203f4274878b0f0629ac19940e19dbe01d4a638d07012e3b142c88615004a3b640cd81eb151e50fc9ac81c3039a4ff43da850b0f7e04447668c7d0a2a3b4c1d6917b0cde03844b383212815044606881be812f01d476f81a30e2a025c3a0407582663b7c30a8d6704ee06943898d0700ea3b14956816b1d9a18dcc108ed32562166426694cd2ede5f24aad4075826609dc0128ed91dbe1854302807509d604420d2c1331ace09dc0128ed91dbe18540c988111a0e068c762860500ea05a4088cecd18fa3b4c088941d0665068e0128ed9033606bc0c98edf0c2a4ab47668a071da623d42cc84cd03f250b20cdce5f034a3b149568ecd0b1e068c3dc87430356341c104819a83574ab476680d10b1e196409980251dbe090c33380f71da6143c9e4852d0bae158447641a5834618140b48ecd0cc64fa4c158d0682d316440a7c0d10cba29349db84ab08a101b606884bf0f2e053a012c6611dbe185401285cd13fe2524036906d10de05dc0b692fb06c101b676f86150cc2009495485cd009627fc0368c7d2f9501b64a48edf004a01b4683824b18062d3c33086150b9a12a4954819313fe15f476981691d8a16a403984e5074614ec4368e23061e18cc47f91fd0142218475841699dbe27fc01283f680db198430a85cd255227fc4a485b50cda08ac12d870d11661c8cbe38253035607d49568c7d185a14ec29e83bb0bf2164c3fa84050caa1c6c20a82fb053625344e78775025a368c57883210566451a012c66102d25da45a793e91dbe009475887c70f6a27fc2be86151a0e197c104819b1d9a2e3463e8ed301fa0f7c0d28223044a064c0618d5b0a7601b43ba812d1b464512036c98900d9069607e886910e250cc31589470349066e32f80d1092d05aeb3692ad1da6608476641699dbe1f1c72f89ff0afa1984601819b0cbe05a4769816b255a41b47668b4f01a2143c3a18db282d705a47698edf0f8e397c601812713fe19844a486151d8a18240b5886f049e05dc0b0816d192e3b3468383610bb21244abb856d05ee388c18d8a0282d73b7c76281691da61f1c72f8c030336009475881270f7a1f0c4a489ff0cc216f430a8b4f04b616a41d188f700e6085c28d8e230b42016485c907d091e172c46690bb11b22afc848829b07d22624220929a82d33b7c3e38c0313fe198430a966d0b3a31f4762816b169d009676f87c70cc21854235828f169e0094b368c7d1d8a05a4601816b959a30c4039906b01a23b320b4cedf0c2a31f4330966d08d61f1c72f87bd12924fa41fa816902d61f847e0820282d711ac72f82b30806491c1f38e8a82d319840e981f50566100c6ad96cd24a601344d340259dbe1f1c72f846b051e049c3de87c313fe19844a485b50c2a19b401293e902d2078c0de8573094608b4439950d0b52074c0fa8b8d02d506f676f846b0f8e397c012866127d205a40f187ef13fe25242da86150cda1a840de845903aa0fc40fa82b322fa297c92341e39dbe50a415992650f1e499a0eac7c7024e198433684ff0b6a18543f78961046a165c5d68fc6837b05a4330802527d23b7c3e3846b0f7a1f0c4ff85b50c2a19b40f187ef037a258411a871b0b2e135c2038b8f056649a43be9266837b3b7c23587c71cbe19849f481e30f7a27fc4a481d303ea0acc2018d5b047a49a427982010f1648c20b4c661004a4fa476f87c71cbe11ac1478b4f0f7a27fc4a485b50cda07540b487290e5a0f240de85a903c613cc7df896083c73b7ca1482b324d21e0c93241bd8e5e1ca43de87c70c2a0ee439e85f5019e442c87e840d221905a63e381270f7a1f0c4ff8661129216d430a866d0e9e128c29d83311d31009676f846b051e1ef43e189ff129216d4336825b004a07540b487292bba1dbc37b86f50a7e08dc96b41699dbe1ef423581d518062d3c3e381270f8627fc4a485b50c2a19b40b486550e9e128c956853f1d8a016411b80732a1a06f20b4cedf0f7a11ac0ea87c70cc225242da866d0e5a4c141e4872f046e05a47d88783249e489c236926882d33b7c6018b4f13fe16d433687ef12c201640b48ec483ab1cac40640259dbe300c3e38e5f08d60a3c5a7820b0f7a0094406873103aa197c2388f851f3e1c546b341d5804a3b7c3de846b101a1cc432787c718060a3c4a4825b169e049c33086151d8a01cc05f863f257a) (q (ReplayFast.packedGroup 6 0x4412b8251255a28b40b493290ab615944db8553088e04a44508345079a0e44787816317662c2403980be82d3017c05a89870cc2032c0f889ff002216d4010866d1ab614c4063847517a24bba063c0b50c1629d4330805f130e032c51692ad03e200844b7804b002216d412b82510cda08f459b8bdf018e535c2b787df07ba22fc3fd83910e023c3c6bf8cb70b0e3512063c05f004225bc05a86610c16261c02582510032069451593dd0e3611341e680c6819702d412b896f00be24f414893fe80970b2caac8aa88023006405a805f12de095cab5893d268a061c0c485651fea012c30586612ace261c2da81270cda0ab416581f102d209344fb8c9f08aa223c10380110b864e8c2c9887a816b095c0dd80cb016a066e0cd801900be0a4cb8487cf0f4e185450d84928337006402f82930532002c47d896f09260f340f9832b03363c540d7419b8cc6066a05ac01900be032c14c88cb11f6095c0dd814904a200844b780b50356198c4e08677037a1bf44e78a4f13a906f646588fb138215f428d8299007e0a4c0dd88e305da06b460f8b6f1962348c0d8c19d019e216c38241ab80be06844f180cd01f73e1493d40b58042006402f8293119623ec0a4896f137a273c1e688f10eea1f4c5168f150169032e12b81bb0292094400c802112de017c24980cb13ee03ec4c593ff255a26cc59b8c6d17be06740de81ab137a2a84773877500e601c40d841aba55a198c010896f00be3844b0891870f121e0c0d5827328720d1c8c541bda55a34640588e112c22461c0d5c77d210644ac03985e081f72cdc6368bdf019e067487440cb8f6a095c0dd814904a20064010896f2e1e08f41178b36818f031c0968ebd068a03ec04140b18e5e4d9200cc05f0032261c05880cb04ae06ea065c05f0032261c0588049122e126c0c387c90376185c10240b18162006436d805f11f6261c4b780cb035506be02f81aba7fe02d40a440cb804202c400c86db0dae1b4402f88fb130e1a6434b942f0ede43341b58148816b2d742cd40b1841a006600c88ab00321b4c0d08acf176e06ec78d801d804239da00cc69b0d321a5c010896f00be02c436786cd1fea052424a825104ae06ec05a80c3127a4ffc33192ad285e26cc3b781ab13a61c44a1c84050afa032c6368bdf033a2cdc00c801d13ae0eb46bf845d1c8106ae0a4802112de348c60f8b6f035632c205ac0b10d9a1b3c7fa849504ae09440a4802112de27dc05a8d23183e31ac5b781ab86d6274205ac0b10d9a125412b8aa913ee017c0f8802112de1c4438783dd01420e447878d4a81631a64010805f12de06bc9ff869703560a343b780b504ae4ab44d9893d266a3e14778844918960f341c880b1212645e411e8d4a83630f346a241af8d2e06ba0d5c69700be1b7c0d5896f00be011c9ff82cb25a214f473d87991de102d634b896f00be02d436f81af27fe151429e867e835f06ac02f40b58d2e017c05a81ab945606960f88aa90042279c7c240b5929225bc02f93ff293e1f3a058d0df037a02c412b869b004225bc330860b26a6476c2ad91ed1daa3622058c1bd0f9e12540a48257037625bc4fb90df0162184c0d240b1816206c401081bd0f9e125412b81bb13ee05244b7805f21be02d40d78c1f18d62dbc0ce80cf089502d64b7805f008e4ffc95683b90e3a1b7a058c1bd0f9e125412b869b12de017c33690df092606ac2f685f30bfe06fc0e180b127fe02d433183b90d2a194429e8258837f0e441919618835712540de87cf04ae27dc0dd814912de017c86f8493037e070c0d593fe838706bc0f841bf80360e441919652836306c40dec615182d06c6010896f00be125439b814904ae06ec12887cf13ee437c0d7844718d627e495694cd0e8a11ba0d7c2570f9e27dc0dd814912de06840d5d2ad034b27e463541a38d361a8c38d40cd8f1e1df4066419b8a2a383a0b5c00f011905a63a9884282bf48f41a1911c82a71094b68414b8f221e7491c4111a50647a41a0923c804b1af401240e1805a27f2066d125067a48aa056c37f0561028e029888b3001025e85581db09490246497936680eb06c44f4406d81c60a12012c4df0199007e76e8edf0c2a009476c801f169e21bc766806d08621694bb58c031a0e08240e38075012203dc502886303da01ac08880c301aa0f2c0bd4091804a007c5a7806d2ed6341c76c84311806067432c846080eb009400f8b4f1dbe1854437806d00ea10c4601976b1a0e071c76c819d20da18d42d28ecd0cda1dd46d18091070601ac08880c301aa05ec5cc8097095252c46078a1d11fa3b846e380a30ffa357c16f915c814718542d28111018603540bd8b9910de1fd44e9870f1f56038204bc0ad0146025a088c2090c0e0674be7892910da12a49cf80ad1ba617eca1e40e1838e06740bd83db012e12a4a589517143a44b48ae82bd2109025e0e380971abe04440708a1d241a0b4c864411193ae4404169907081c31494290928f241e432c1ab82c923d5025e8a591490a424382048c19d0cb203dc2304075a0da18dca8294cd25724f5c0a9815f128a26ec72889ce80db3b7c30a801f169e21bc76680251db23b1430284ab00da2c442ce93bd180619e4683819d181e18dc10481c711fa241c4948ee11066030c06a8dc703da03dc035857502f615dc26887030796080448e406d804a) (ReplayFast.packedGroup 6 0x49dc364890124e1034e9568e110f6e3fac09740c99f0a1e643ba859524ed02ce046802100be0f0491c9119019e02cc06490c1135a32c2064c05f019e0234010896f234e095c65c92ad1cc902ce02f911901a6033c04683c1247200244b781f1016643040a18135234e49dc8a18251123e0e4c6b5812d24ce496c3d292070b2a12e2059c1f100be4464067808d078248e405983cd072a4a047c287891f3e49dc27e91a704ae513a059c08d004225bc02f83dd05fe32c493d861503d60692047c00f07822d32044c0630cd601d405983b1001e50042f5886f2fda418c07987670e8a011c6ad870901121ad4b45825f033a4612044d7ed02da1aca043c67902da19f203ac3b102fe003c03a89cf15520324043823307622aa44e780d5076205fc1df83b51aba386414483250a51021e03186630b4627342a886dd0e7214a203ac3b1001e018c403867100ea035419f8335010e022479c97ed0b46271c910878d244d02263978de1070a1d7c3318eca810f201cbf680870b461cbc6f0893902ba478a03ac3b100c6201c03a97ed0b464454043872f1bc224e43ce95c4810f5fb40bf8f3908fa271c4e68219009a045a03ac3b100c601d479c97ed0b46271c194878d223501d67a588070ce21cbc3af86632fd9018e403867102c60f1c558808700ea018c044808f15520e14397875f0cc6083c0709104811f02240b183c71562021c03a80631bc20444047823282231d1491c40e1801e381a047c0cf02d1022603a80871562003c0448aa9011e03264c38d8b0f9e057c941408f80ea021c0448aa902c60f1c5588063064a05fc00785290512366c88280cf169902260b183c71562021c03a80630c2e003c40386711bc25fb400880b1070a0a2c4fd808908e614fc24c4089885e362a031c17f0c2e201c4e78f390dae018c4bf8999138e11f423b88150ba60e9c10c84050bfe09a2031cf39139e018c0968af121b613bc89b4063afda271c3318a9b00c65e2a03ac1631562185c590808900ea2774a7a8807072a0e4c40e85ff0bf6023c31785d480eb2ac4064808904e22c84007816313ba0c8c1ca8393103a17ec3f1862f00ea362c3e78745250501d630b80750cc24d4a064c089010e2ac40078de101925fb400880b1159e0382064c163156202240888617001e4064590872f100e277449c83912b860322088c0112fd50226590808702c62ac430b88070ce20224330811103e25b0c4ee847913320ab4a118b7b0432086c5c085ff0d5d044633089950366054a044cb21010e058c5588617001e02240f8802d0222055c6c5922925060cf488e41579642021c04481f11562003c0b18617005a04448268153031a27720a9cb2105f2185c4d28202822309b440386712c461f3c36d8c130f5a0a1c27d815706c50226558800f11b6021c558800f011203866c5911d019e0972044cb2102c62ac430b856701125b6429d869481132c840b186e10ace021c55889dd0c2e003c403897f2fda115c23e847703a20aa404483b7040659ac5008306810f2ac403788230ce2201c0b18ab1001e03840598737008e264c4d78617131e4ffc3318709010e262c0a9818702222634b1187cf0ebe4fec5b49401057e366c3f183670a36003c3e586cd034d061e6c58b691b3645942df923282a702cc4c98671100e2ac400781630c2e263c9ff86630e12021c99c88db08e6105421a8e5c81c3185c4c793ff0cc61c2404383b91e61021e4d1898b01c2073c4a0804506c64a740a98c13010e36ea0b4c3b5163d058e0b4822b04b6058c0c48663041e061a0c4c16902c6003c403867103121794305870904562d34067825b21ea250c8a8819d180106260b4822b04b619f40b141878e8a4ffcbf690f882d305a41e3825a82d3058c00782ab1a09058e0b58eda82bb565c3ce91c6818b06e456d40a580be4ffc0628021255a0292062c24500bd008e03582c306f62c84b1087f5011a008c5db92ad0189055e0e888c1040504ae01d80af02ad04a63f085548197007c648409f8056027a05ad23514e248ea00ec5eb29a5006629e80470fd9004636980b0801325bc0088009293e006402f93ff03420b5a00cc0110012527c0d086151292006402f89970336278c0d64009803a00444a48019004225bc02f8127016a032c094899705320a4c47189050012002c00683cd0292066c31d819f02ba3b243d097b3025638444b54129802225243e7801102520684331867f0a762edc4a485e68253004402f8ac70197032c02f80191196004420a841b00861eca065c01112921f3a063c6630cfd02d624d801180be02d44c3825704a20064010896f13fe032c00881a1133226f405892ad1c2214ec63f8f3907e61e0c2ad856513da04a452a83af017f0ce405ecee32c2d004605a866100be261c06589ff0c16095c0f88163017e0034008864b0a621d4c65285ce8023058c05f805f016a261c33080cb03e200442da80210cda154c2e580c708ea063c328401b8036228405e874b043219420b1c05f016a261c010896f0cc2182c02580190196327c0f88ebd13fe00442da825704a2049c3368163079a15bc45080bd034a12bc515865105ea11cc22680830e8a28e46368469170d058e02f81f10042095c4b783dd072a0e442f1877d0f0628ac1148f0f0602310205fc05f016a261c33080cb03e200844b7860b0096)))) (q (q (ReplayFast.packedGroup 6 0xa9444888c324b6321c163846480fb00041f0406d8f0649ea033cd21230900763ad877f003a43040009143223249dc09c81250ab209c401880a704ca1d6c17f8d0d240e01541c681071096212446c88251082019c938854f0a422d6c55f80d913e6065c01e918480cf03ccaed401da28649dc2ac91190272029c3ad878524f600748a1911924ee04e400092710a9e2d4429092b316b5007693b86cf0092450c81a9039003a481c17a839102190006000927b00da469c0bb879924ed00a6340808c800300048f28067218200a4024c2df24b500a6024802900da045c0ab800100ce430436792710d6e44648f280312286057426e85212bc65d22033c07d00ce4a0203ec11700da01240ba802905fe05c4078808d25724c3438e406780da05d4032c78924ed01260368163022e450c0ab800103e201b41c89207072a4a048f29119014e04cc16480488053055c00081f100da40d481c8283240e00a41618b9900ca4a0472886ed088e4b34ad3816b0e2d019608b914302ae4464053806d02660122014c06d02c6045c8a19039206a01b41419207000247940ab9119014e04cc16480292502012600e815c805300040ab81f11ca205ac9884001a06a40e405180010da2077404a92068003028c032802900ce055c88c80d32182009c08b914300a200048c2804902c209b4036813324f602b404a920705da4bcc7728f8f2f620a5414b9225002a10e4941840b084a496c35d924d0f46035493880c500fa136407082270a72037a062c7a3014e20d441b883b108e219c4208911118604146c680d7018a1eea06ac02700a2029c26f9749106a20dc41d884710ce210446b88c3020a363406b8305018b5c7c23240ad822e450c06990c102c2055c88c806d0dba49c426f9749106e235cbf9815c8147019c0ab911901a64304013811722860144000918500920584053806d02660d9c1e583cf020e0a543aa884b0da249c441c927b09be01f2033c06d022e450c2ab8029250215640ae4065a502034c86081572232045c8a1813300ca481c04a838d0dba1b4493882b124f5019603682ed01c603ea014c001230a01240369035207200a4078877511c2025490382ed01c63b9490997b1052e005403280671526109404687f525ae185c062409580da05940ab911901a643040138117228601440009185009205840368133052a1eb414c82fb2506102c212925b24f6493401286e90d7610f43d192710546028c44684d912225fd497b402981a6430400091850092055c88c806d022e450c09983cb079e0e541cc8755052a489490392710da202b493d401d80aa0e34813400180da00a417680e3000205d4510877e800301b401482ed01c649ec0ab9119005e058408b9143014e04cc81c90c10002469c04a817707b649dc3c284e125025d24772883700ca019c42088d701b65fcc28d801d24e10006860806d00520bb4071927b032605840ab911902660f2c1e8875502ce49c492d927703ce05dc00081fd01aa2dca014c06d02ba481c0ab811700da15f40698179012a059c014816597320592014d20701a64304036811702ae15f40bc809502ce450c09983db05f649ec361802882cf15f40b08157223201b41e583cf0eaa49c42a785211ab9034e069806c82cb02940b0806d022e450c1ed8d3906923c5a0b0c06d02c2058e06990c082c315c493d82c301c6057e638920681c71b44136806d206a40e408683d101c50576512927682af22140364153801e032a097c7db069d01b6036928101cf1e2c91c40b385ce496a04fc69d019501b672d9035207201b4903809f0166077417886d1073e273c3ed805f01c7104c06540b3813e01b49039239022e49ec8d380b302ae05ec4e792cf0b3a0232059c6f902ca22741cf89ce813f01b4903923923ca3cc45548757016649ec16e91a7022e450c099816502da430493b8051013d02ce03692071e622aa43ab80e301ce4b3c35c839f02ce479491c8e5b022e450c099903520721a2c860805105b6469c0b692771aae5d6c93886cf262e605c27d810d2bae08c428e406da34e045c8a1923906e60154097817321820b3c036883512460a749338079887e496a036c06d016604bc0b68aa90da244640b990c1004e48e4167811722860154099807924b6079c8c28153132d01b6097816d223205cc860802724720b3c08b9143014e2aa4059837300aa04cc0ae909f00f213640f08fd122f601b492d81e7230a0f144528311030206da0aec83d11520f120a9c40b059e045c8a1837300aa1094926843d10420a72059d1a724f602cc860923902e6054a059d239022e450c3438893109a20f4168837300aa04cc03591a702ae44640bd8aa9014e5d241588cb50206136493881e104564bec2d180b282af05b40a9c79d24ed045e08b8b35025f391491c411782c2469a088c2e524b5007697d94b1003a407a07fc7e500be49dc290925b059a3572079c9ff0119038626c84df098649c2069c171234d032616782e9240e2d5493d40b38ef2029602f808d004225bc0528aeb01664ffc07f40b3811a00844b780a5255a2edc5ac80b321be028412490c0816702340648b2924f6034c3ba8bd716c502960468009081600844b7805f078248e405993ff255a2edc4d990c1014a0b0c1e680c924f60bec17a91e5240e00ac0698775115e4a048a187891052) (q (ReplayFast.packedGroup 6 0x40528b21069248949a7889f109a0e1c0538037045604242ab803904961e0c114927a8073029401f826d0002098c2d681f70116129201bc023003a450c00182c3004e00cc88c8035027249dc8d38001014a09840a9964f00d900d68d382c30002008c01380a5164200748a18003069248949a7889f109a0e1c0199119014e09b43ad9035207200d4081822b04c2096c30b81f71f0a49ec36896e12a1a027a01ac01d2286000c1618001004e02948d3803f0eb640d481c804f00aa026490381f703f62374b2f40278046000c01b802706924892013c00300460b0c00e9143006a00dc02f90c12232009c09a8051000202ac1c3934f0bbe226c44f85570ab220e4422884d24ee5cdc081851b045616a426c807b03c2028a01bc2c30002035201ac00101aa0d52011d25b0006008c91c801d05861d6c17382e5059a49ec8609207025e1bcc1d58f6a804748e4161800304da000401190c124b60b9c166927b240e12743f285fd1e3e1bcc7b581d3038a03d2011c111247100761618003003a43040118035247203244e74035803a430401a889902bd00d600e87b080470004088923919a6008c1aa401d8586000c0008057007e027400e8033247202cc93d84fd00060b0c00e8033247202cc93d812f0006000401f962704da04ac0e68057013a186c3ad903520721b4450484f109ee54340d486012ede118c07781910e761ebc2514033814a00dc1aa401d8586000c00090352072007401c80352232000c00e8039058600040528b21069248940549277007e589c02b809d0c36136481a9039240e0e04189889b11b2215c93d84f724e2153c0198521095a1b1470c91a7250607dca8687f1012100e688c8001058600fcb138057013a186c81a90392472273c04081cd0072481c168927b09ee49c42a780fe80730e744ab401d80020b0c001803f00ae027427e927b003a02cc91c401d8586000c00090352072007401ac3971a760abc7bc401d80060b0c0008057007e027427e885724f5000e8f2801d000600e416180352182015c01e8aa903e202941c9807c807b0b0c085896924f500d617182db059200d201cc0e70092025401e9119000600748f2803924f62264903925b0086223444095fd04fa3ffc20c927112be4612021d25b018a479201ec049007a4304001801d23ca1d6c04a8043069621fc91286fb240e226407d4095814a012e00089dc8093479401e90c10056000c00e800106ce0e5c1c9920703e23d3c057888d1102010c024853d008e26d201ec0a5003a015c001803924f60bfc085818302b500e63ad8f84800700748f2925b00060b6417082c7006b48e493d8899240d000e00e80392182496c03f805723ca000401e9185006a000c3bd80952eee019c13f92830d9249c427b95db008202742e485c705fe012a04ac0392182007468580ad240d000e8f2803d230a00d401c90c10eb61dfc79880a50002000c17f887f1642019a01ed25b003a00e4860805723ca000401e80d324f6035c43f80951e62029417f809d164213dc69e40958072430401e801d00fe015c6858081240e06040c5924d087a036491c8375111a025445683ee81b302941c9815a81af034c93d80392182007492d91e51246000c68580c5240d000e44b8923003a00049128f31014a226417f92071642000a069c78524ed02568f2827b04fe00c449f911880ff015c8f2840b190e10640939185007a062c040812b03e1019e92d91e504fa4b9413c927124f63ffc20c84f700cd00e600e91e500d600ac01c923900fe1dec44c920724b63c3c37580950d921b1c9389283015a09e42058c8708324cac8c240ada3ca034c43f4095984a10fc933407f807248e493b801d0ef602b41c9807f2232050c04a40d5814a2c8204ac899240e000493380a507162c7a03fd277007248e43bd80ad207200741c99035123e1d6c00080b91142606c10b831f1132481c02991e5059200ac120927109ba496c04a807f106a034e49180c5a682499a056d1e5003a226490382c9005648940f880af015a0e047a78893107a014cc094049a4e2496c364827f0832012200ec01d01cd02b692d80958002079c024c9932309010e2ed827d24f62ffc93840398f1a49da00ec01d228647940008043218200ec024834b244a4d3c44d8883104e1e2493b8095240e3404ad2927b09ea496c35f927105c200e494c40959eca3d0a024c75b00864304052801d006e012417f877e8093010c860801d2286479400080a527fe240401b851b24e20b0c179925b00721b249038f43105222342058419190e235c8c286250b7a2afa021c01d22864794000802b014a0124590893d27fe0b0c28d80ad0086240493d92710d7e1b8c26f933b1b41010e16182f5240e3d0c446888111ae2ffc04a9271230a1b2455f804304fe16f42ee40ada2861d6c00092772de204f42ac8b4880930d2c91280ab070e4d3c44d889f110621342ed927b009209f49388bff24ee1564689409585860bd45ff925b240e49c420c89d8803b450c8f29119155207c400e806d012a43040528135000202b4b869207071a2c7a056c051026a029c00083670722481c1648f43112620f44268cb50206078411580a384b6469a04acaa900da07c48f2800109fa0bfc68680a10f3e593c0d180a5240e07841bb83e100aa0e343758989146a499c204924d0886) (ReplayFast.packedGroup 6 0x1fcc00c40078046023424a82510926009409693ad004e068400340278cc631f42ca85130c1652f2003c021014a009c3ca878f000e49d2012c023011a008402f8025004e1dd49d68a2d098602947718fcb0e8e075c59181351419009e02f80cd01490096046849504a2017c0d089c71c2200948a287832281009604680210179008e249802d011a1254128805f0c5a008c9ff401d942645043c1801c80470234331866d00be256400c401da2821e3c8a7401980be1d1405240058dae02c2001c9ef065d0006046800300020294002800f169d001600080a5169a000e0468019014a001491c80032502000400e90c1027605048a191190ad6376c32992070046146c2cf80250f9a009c1a7922506d205bc0a982b6804f001491c801d2182050488c80010276450c0019281003215ac01180250f9a146c3299207059e376c93891e51e622a6431084df24f5009602280e906f23cc2011c0af01da331c02283a11e61007600c80052472000c9408001003a00ec011859527fe0d7c6848e308047007401d8019000a396c00080232286015c09591732c22084c2cf823f1265008e00e8019000a48e40019281004614f493883c107861e6c93d8d091a024794903827d10fe499c4918cdf24b5008e00c8005247200042d484fd1c61007600c80052472000c9409119139e04dc32b9142803302340019281000a48e493b8145223204fc8a181472182469c72d812b0076000449e91730a360f0c0a5859124f6006411c823f1266054427b82fd24e22a648f24019815e3754b0283a1285e3cc427b8ce4800b0294002400787365eca002c003250200ac8a1800721820074002927a800f000c940802b22860e6c01380252232001c000814324ee15ac5fb83e12f662384bb086f124ce481c91281f12f5a45ec4f5840718864932002c02b228600940019281000a195c4ae82f903e10016015914300ae001c903801900064a041cd8027004a446493b9267005e47940f8803125ca27c443f846b1246219c92d843f00fe1eac011800524e20fac020924d01020fe41fe8e3c805f0d2417c922506fa34e200cc003250200ac8a1839b003100ae01380252232001c9038003250204e402a813524ee4304015834905f2342493d885724ce000c9408d0924f61ba4912837f007e029c02a826712323f5415088bd12621a14348868f111a224c97f972908d6547c45b8631230a4a0c017882d24b610fc20e87bb032a1192015c0032502446400091e503e200c41ca801907c20bfc93d925b00ce21fc49187ab24cd009e012800325020004590802721820be408e81f0804f009488c80032502000409a88e5228500960008025218200cc590802b05f6009a015c001004a43040198b21000e481c92d82d300a6000c9408d19244a099c81a903923ca0c1c01586ed11ca499c8a1843f015604f484b9277111a224c5ff888124e2330c24f86c9250620b4bb886cd0302102c20c8c8725de049c8c29563095e250a019c007240e496c169805300064a0468c922506aa4794933837d087e0a74446888113ca09f42058fff0832321c93891850b961892013d3ff004a4304003920700064a04000851b13ba23941b3914302de04f429e9276804b001c9038001011a009c590806f05fe499c92d843f004a3a2a013c00325023464912835523ca000c940925b24ce009c21f9143003a01fc495927a804f479492d82c7087e1a0c4678fff0832321c2358429230900960948ede8047163c1ff401d8736056a00cc00105860f82003c0032502000451090c1014a006400e811b0046450c09a9119234e0d2c912800325022884860800102360e64b86927b02320b0c04680032502008c8a1805123ca1afc00090390cea19dc012825b03c20a0426c84df24e2011c29e84c129324e2c5f48feb0ba2001a012c0032502008c8a1826f0002092c01284df24e2011c29e8629012d0096055805123ca176c44488d1110e20f443f889700561afc92d9033206e315cc08870703ca07a48c2868d0d121b9c372980d062a20bc0c08211030a5b0499a83e50b7a57c47e2927080471be43298cd703e1007600192811442430493b813d228622647814019814a000c94083990095000e03280e70006000401183490032430417c80d48033000c0118349000200749388019223202940258393228604d412e401d8006008c1a48001014a2c8417d927b25e6481c00e851b1fb20d9c4ee401d8006008c1a48001014a2c8417d927b25e6481c00e9689004a4462011c01d0006489401382f905f60bb492d90c124f6481c6c080530702008c7a78893112a20f44688033006a49c435e84df0e0d00d600e8003009a1b7447d80e13022461421592c7250500ce0019225004e0be486082ed240e0e0400e8f4f111a4bfc01182fb0e4a146c0b788fb0a7a44640548317081648941c0801d1e9e2244461925b0006499ca8f843f084a46140f38464804f029400e8001006643040138afa8067000c052800116420d5488c80a9003a00cc90386eb07020c4c44d882724ce01e414f403380061d6c000835301f5009e00180a500022c841aa9119004604d49039143072e01f2011c01d00060d5451180a92231007600182c30002009c01f801d04da469c01b8023009e02640fb84a4804700748a180030586008c0138033223200d409c9277234e))) (q (ReplayFast.packedGroup 6 0x9ac00588f71802006c42788690f0e311400380c328463a249d785331cba0c344b9401b800a05646e187e90181005e0028c8f00022d340048eaf0416004c04680030c464ab400a80190b06143c5568954802300140008b4d00123abc647820b002602340088d050006188c95680150032160c287874912a900460028001169a323c00980091d5e13e45578e8910d25c6c3f4801504d6370a000c0050012323c545808d00263abc00882551802104c00b8001101e3b0476b8bdb1559005e002808d022634140048c8f0d961b5436986d71fea3b5cb8f8383018201ac76a9675000d004604680170016006c2d1859d003200540028c8f0cbe002475788010416023400889491dad006e00980170016006c00c96f3002a16148d1401b8b16468a00bd505011900560028ed0801b001476d4009811a00140068c8f000a3b7c00480632b5601d40449563010d004e0028ede801b001476f8009000a00345458063011a14243358d051da208243a280012fda266433185a32afa30040e380130b0a002c30980151ff2005c25a80b500d626f419d96c31dad005ebf6897f0ce2244c49c936901ca1cbc0874015a88a25fc0b883cf26d212d2009c5a312fe48d48d18171079e42f4003936900ee12d40054009900e262423e82192ac626e4a00808d0bd600249e0400d800a323a001c005011a003c6478005011a003c0098709002e3004001865f0416002c006825d198a01cc2c880bb1d963a243318015121658240e08fcf0bd10036002800c802f0014046800f00261c24001865f1002082c0058617049600a49f482430cc607fc00c84ab00222ab476880010ad658bc939878324dd004e046866127d2004a00ac59500ba42f2009c005011a003c0058949049e097400980731801004e002808d0c16006c63e89ff1292093c12e857d0cc2000c32f800f003a0c2c60080211e4a3c8485280170046004c00a839913410056002851b13fe16f41f0970d05860bb485f9091002a05f429d90ba804700142da865f041619c407b823b047205344278851088a21ac2868223124219440c98e5d100a021427d8413176a048200bc0051515004e002808d001e182c63e8013002e2524127825d0016008c34b84131c420e8c76840238c1619845e0866f002a42fa00bc69b0d461ac435487170826135c3b986aa802702343058c7d13fe07044a486610b6a003c001801703b2004c96b84d5178242fc00a87190cde136c20988e1296d00563c780008027076400a801308d619c42fd87e300d2102408f823903de1322010c08d1292093c330860b001e016495e87e31266026c00b805b00422f4c8fe858c8043001427d841313421cd47718e20803b006c04680051292093c047800f003a1e5c54580010e32104a00ec0051c0d006e002808d1292093c12e89ff0afa000c105800f001616a43118c0100e6006470387d48033001476540118afe143c2d8860509562cac098400da77a25f44694003800a0034008808d2802003cbd68003000a323c71080631311000e00285ff2f5a51cc05c80f70fd217c42f5825d2706003cb63895b0ce2002c1b38061191e300474480630c1201cc0e483210032405c42993cf1306515c0f681931cba000c3844019800a001c16280a128a100460088005102e091c15397ad133604545194011800a0036756800f1d5d000e30581b50cc24d1404285f7000613ec3768059060d002e002808d0196003c7614007811a00140038d668013037433e4007801e3592002c08d12de0064002805f0342002c0468009176e124c003800d0e5e0044058832b086e2b3cada400d8342017c4d88021255a19b4002855d001a1a643948e1107c60a0cb35949f04a204b405f400d936224e43b883e2800f0014005808d0342124c02f89b100424ab45db83cd1966001c4f683e30f321ca43b785951ef9001e95689b1196602843978391000e10846c4400b811a068400285430a92017c0048bb7287227fc80c893d2d81001e4559364800b00146f08018800b023400c8007000a017c36b8295001a002c4d889d50342125433682510c2a198c9568cb314b61fd42f893052ca20872003c495011a017c002875512760524128825700422dbc6588d23183e19640678209033a071c110886d279e07b40388d88800b437c046800704da017c336800900420a241438517092a124c128802d05f6001448a81cf12824ffc07584772ac6086c956880b101210943a889590c862844550877500390016004849305f20bec24a8251050e017c002812d275a009c0d0801b004a02e44fa401b801212541288005050e04b424982fb05f24eb401381a111723eca002c00909260bb417c82fb092a094412b80070a2e008402f801b0342146c33192ad000a11dc21287511e2a4d140a492f71382522c2be80831962348c0d88c1e8037002424982ed05f20bec016849504a2095c0038517050e0a24010866d04da017c011857d0cee19d400d84772b5a1d440418f151962348c60f80cf10b638e200dc05f1142006c0158bc526f6272c39a86f500261d7c0ef8640805700ac2bd84d109a612bc2af402b80be1d140158783224e453c94489ab21a100ae8a69211250e0e24b0b40238042017c01285ab0af2008a012cf0701f1008e01087750efd001e02f808d0012124c144828721be0bec17c82ed000e) (q (ReplayFast.packedGroup 4 0x3a240038b4d0eb255f476b80190026024c00b81551a09005e0028011002a00047108c8f0412072c2449664802700140088015000238840cc800a802300140038b4d001a16740098c8f00223414104968b1802005c5028874802f001464780011c42518cae9801a8027001476b800d000a001c5a6859d13fd00460028007169a4ef476d4007811a0014647801f000a323c0008e21000e00543b280190022341495680028023001464780011c42001c00a876500321d840088209255a002c99983d7002d001e00280011c42323c0098d05000e0064872885900373b7c00bceaf26f23a22003c0050266001c4c28013800a323c00f8005002204cc0038c8f00064ab400c80d1257200140008e0700064ab426685990c263884bb7823b1eae447c883944d13ba1fa474484831d5e5eb4556834d224500462c7859100320026956800a800f001409980011c42323c4a48ed7000e005405b88f50032002c091814f0326067476f8c010006185c9c78d0510b23a22003c0050266000471080070032198ca228e0727d6002c3b093b91801001e0028c8f00021d947104001800a00045a680091d5e323c1058013011a005c6828007002a1db4b8d8e111d120d6400c4007800a323c0008b4d002e341400880091d5e2004009808d0aae608407e8019255a) (ReplayFast.packedGroup 3 0x202340078005019500060028007169a00240008d051db616940018ede800300140088015000238843b08005002200540008e21191e0824004857d000e2d3400685a500160f5c999801a801300140038b4d00125a2c76d4009800a0024600800d13fe3b5c76f8005001a001c5a680011c42323c52093791a0a12ec7574009800a001c5a68017001a0024682824f0eb23b5c06380190026005c002800d000e2d34004976b1a0900260028c01002200540008e21191e00242488018801300140008e21191e30040088015135221e447c8101001a1ccc0044017800a001c5a6801704aa023200bc08d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37709 : (runProg 6 (evenMask 217) (s37709,get4 s37709 0) p37709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h56 h62 h64 h78 h92 h94 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s37709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 (R u45 Z3115 45) 62),Z6476,(R u1 Z3 1)⟩,⟨(R Z614 u92 92),(R Z4330 u32 32),(R (R Z7532 u30 30) u94 94),(R Z614 u92 92)⟩,⟨Z1301,(R (R Z5018 u32 32) u60 60),Z1301,Z1301⟩,⟨(R u107 Z2241 107),(R Z5516 u48 48),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z166,Z3489,Z6758,Z166⟩,⟨Z908,(R Z4564 u32 32),(R (R Z7791 u30 30) u94 94),Z908⟩,⟨(R Z1518 u95 95),(R (R Z5143 u48 48) u78 78),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R Z2486 u128 128),(R Z5663 u32 32),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z320,Z3710,Z6956,Z320⟩,⟨(R Z1036 u92 92),Z4792,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1884,(R Z5270 u32 32),Z1884,Z1884⟩,⟨Z2628,(R (R Z5844 u48 48) u60 60),Z2628,Z2628⟩⟩,⟨⟨Z406,Z4056,(R (R Z7259 u30 30) u94 94),Z406⟩,⟨Z1161,(R Z4915 u78 78),Z1161,Z1161⟩,⟨(R u56 Z2052 56),(R Z5403 u48 48),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2844 56),(R Z6194 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R Z6554 u92 92),(R u65 Z31 65)⟩,⟨(R Z693 u16 16),Z4380,(R (R Z7599 u30 30) u94 94),(R Z693 u16 16)⟩,⟨(R Z1330 u30 30),(R Z5057 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2299 45),(R (R Z5548 u32 32) u60 60),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z192,Z3525,Z6803,Z192⟩,⟨Z959,(R Z4632 u48 48),Z959,Z959⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5171 u63 63) u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z5699 u48 48) u60 60),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z344,Z3773,Z7018,Z344⟩,⟨Z1077,Z4817,Z1077,Z1077⟩,⟨Z1956,(R (R Z5306 u48 48) u63 63),Z1956,Z1956⟩,⟨Z2681,(R (R Z5993 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z477,(R Z4104 u48 48),(R (R (R Z7363 u16 16) u30 30) u94 94),Z477⟩,⟨Z1190,Z4938,Z1190,Z1190⟩,⟨Z2088,(R Z5438 u48 48),Z2088,Z2088⟩,⟨(R u56 Z2863 56),(R (R Z6264 u16 16) u95 95),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R (R Z6593 u30 30) u94 94),(R u65 Z65 65)⟩,⟨(R Z774 u95 95),Z4434,(R (R (R Z7688 u30 30) u92 92) u94 94),(R Z774 u95 95)⟩,⟨Z1367,(R (R Z5087 u63 63) u78 78),Z1367,Z1367⟩,⟨(R u109 Z2320 109),Z5591,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z244,Z3583,(R (R Z6852 u30 30) u94 94),Z244⟩,⟨Z988,(R Z4733 u78 78),Z988,Z988⟩,⟨Z1779,(R Z5207 u63 63),Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R (R Z5746 u48 48) u63 63),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z365,Z3874,(R (R Z7140 u30 30) u94 94),Z365⟩,⟨Z1108,Z4851,Z1108,Z1108⟩,⟨Z1984,(R Z5337 u60 60),Z1984,Z1984⟩,⟨(R u56 Z2747 56),Z6054,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4152 u32 32) u78 78),Z7408,(R Z511 u78 78)⟩,⟨(R u56 Z1217 56),(R Z4961 u48 48),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2176,(R Z5464 u32 32),Z2176,Z2176⟩,⟨Z2982,Z6338,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z6676,(R u65 Z126 65)⟩,⟨(R Z827 u78 78),(R Z4512 u63 63),(R (R (R Z7769 u30 30) u94 94) u95 95),(R Z827 u78 78)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R Z5112 u60 60) u78 78),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u109 Z2356 109),Z5617,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z283,Z3652,Z6898,Z283⟩,⟨Z1004,(R Z4757 u78 78),Z1004,Z1004⟩,⟨Z1856,Z5236,Z1856,Z1856⟩,⟨Z2575,Z5789,Z2575,Z2575⟩⟩,⟨⟨Z388,Z4006,(R (R Z7206 u30 30) u94 94),Z388⟩,⟨(R Z1145 u94 94),(R Z4886 u60 60),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2018,(R Z5376 u32 32),Z2018,Z2018⟩,⟨(R u56 Z2797 56),Z6092,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z565,(R Z4216 u32 32),(R (R Z7455 u30 30) u94 94),Z565⟩,⟨(R Z1252 u120 120),(R Z4992 u32 32),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u43 Z2223 43),(R Z5489 u48 48),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3035 107),Z6392,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3150 109),(R (R Z6497 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u45 Z622 45),Z4336,(R (R Z7536 u30 30) u94 94),(R u45 Z622 45)⟩,⟨Z1306,(R Z5024 u48 48),Z1306,Z1306⟩,⟨(R u43 Z2251 43),(R Z5522 u32 32),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z175,Z3496,(R (R (R Z6770 u16 16) u30 30) u94 94),Z175⟩,⟨Z924,(R (R Z4572 u32 32) u48 48),(R Z7812 u95 95),Z924⟩,⟨Z1589,(R (R Z5149 u32 32) u78 78),Z1589,Z1589⟩,⟨(R u49 Z2495 49),(R (R Z5669 u32 32) u60 60),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z326,Z3716,Z6978,Z326⟩,⟨(R Z1040 u92 92),(R Z4798 u63 63),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1888,Z5279,Z1888,Z1888⟩,⟨Z2662,(R (R Z5856 u48 48) u63 63),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z437 65),Z4070,(R (R Z7263 u30 30) u94 94),(R u65 Z437 65)⟩,⟨Z1165,Z4921,Z1165,Z1165⟩,⟨(R u56 Z2059 56),(R (R Z5416 u60 60) u63 63),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6206,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,(R (R Z6574 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4400,(R (R Z7603 u30 30) u94 94),(R (R Z697 u16 16) u30 30)⟩,⟨Z1343,(R (R Z5070 u60 60) u78 78),Z1343,Z1343⟩,⟨(R u45 Z2308 45),(R Z5565 u63 63),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3550,Z6825,(R u1 Z200 1)⟩,⟨Z968,Z4652,Z968,Z968⟩,⟨Z1731,(R (R Z5180 u60 60) u78 78),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z5710 u32 32),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z348,Z3800,(R (R Z7044 u30 30) u94 94),Z348⟩,⟨Z1090,(R Z4825 u63 63),Z1090,Z1090⟩,⟨Z1965,Z5316,Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z5998 u95 95),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,(R Z4124 u78 78),(R (R (R Z7367 u16 16) u30 30) u94 94),Z488⟩,⟨Z1197,Z4944,Z1197,Z1197⟩,⟨(R Z2098 u120 120),Z5445,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u113 Z2924 113),Z6296,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R Z6612 u95 95),(R u65 Z69 65)⟩,⟨Z809,(R Z4452 u48 48),(R (R Z7699 u30 30) u94 94),Z809⟩,⟨Z1400,(R (R Z5092 u32 32) u78 78),Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z5600,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z256,Z3595,Z6866,Z256⟩,⟨Z992,(R Z4741 u32 32),Z992,Z992⟩,⟨Z1784,(R Z5212 u32 32),Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R (R Z5763 u32 32) u48 48),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3881,Z7155,(R Z375 u16 16)⟩,⟨Z1122,(R Z4861 u32 32),Z1122,Z1122⟩,⟨Z1989,(R Z5349 u60 60),Z1989,Z1989⟩,⟨(R u62 Z2754 62),(R Z6064 u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4170 u48 48) u78 78),Z7429,(R u43 Z522 43)⟩,⟨Z1229,(R Z4969 u32 32),Z1229,Z1229⟩,⟨Z2198,(R (R Z5468 u32 32) u48 48),Z2198,Z2198⟩,⟨Z2992,(R Z6362 u92 92),Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z139,Z3451,Z6714,Z139⟩,⟨(R u49 (R u1 Z849 1) 49),Z4528,(R (R (R Z7773 u30 30) u94 94) u95 95),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R Z5122 u48 48) u78 78),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5629 u60 60),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z292,Z3660,(R (R Z6908 u30 30) u94 94),Z292⟩,⟨Z1008,(R (R Z4765 u60 60) u78 78),Z1008,Z1008⟩,⟨Z1862,(R Z5242 u48 48),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R Z5802 u48 48),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z392,Z4020,Z7235,Z392⟩,⟨Z1149,(R Z4893 u63 63),Z1149,Z1149⟩,⟨Z2029,Z5383,Z2029,Z2029⟩,⟨Z2831,Z6120,Z2831,Z2831⟩⟩,⟨⟨Z585,Z4230,(R (R Z7459 u30 30) u94 94),Z585⟩,⟨Z1267,(R Z4997 u48 48),Z1267,Z1267⟩,⟨(R u107 Z2228 107),(R Z5496 u60 60),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3044 107),(R (R Z6416 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R Z3183 u30 30) 62),Z6522,(R u65 Z23 65)⟩,⟨(R u45 Z637 45),Z4346,Z7557,(R u45 Z637 45)⟩,⟨Z1311,(R Z5035 u63 63),Z1311,Z1311⟩,⟨(R u107 Z2272 107),Z5536,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z184,Z3503,(R (R Z6784 u30 30) u94 94),Z184⟩,⟨Z930,(R (R Z4588 u32 32) u63 63),Z7844,Z930⟩,⟨(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z5156 u32 32) u63 63) u78 78),(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z1672 u92 92) u94 94) u95 95)⟩,⟨(R u49 Z2500 49),(R Z5682 u48 48),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z333,Z3735,(R (R (R Z7001 u30 30) u94 94) u95 95),Z333⟩,⟨Z1063,Z4802,Z1063,Z1063⟩,⟨Z1913,(R Z5291 u63 63),Z1913,Z1913⟩,⟨Z2669,Z5962,Z2669,Z2669⟩⟩,⟨⟨Z455,(R Z4082 u32 32),(R (R (R Z7298 u16 16) u30 30) u94 94),Z455⟩,⟨Z1175,Z4925,Z1175,Z1175⟩,⟨(R u56 Z2068 56),Z5422,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2852 56),(R Z6240 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R (R Z6584 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R Z748 u16 16),(R Z4420 u63 63),(R (R (R Z7652 u30 30) u94 94) u95 95),(R Z748 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5075 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2312 45),(R Z5574 u60 60),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3559,(R (R Z6840 u92 92) u95 95),(R u65 Z225 65)⟩,⟨Z979,(R Z4674 u48 48),Z979,Z979⟩,⟨Z1756,(R (R (R Z5191 u60 60) u63 63) u78 78),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R (R Z5716 u32 32) u63 63),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z352,Z3842,(R (R Z7073 u30 30) u94 94),Z352⟩,⟨Z1095,Z4830,Z1095,Z1095⟩,⟨Z1970,Z5321,Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z6014,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z500,(R Z4132 u78 78),(R Z7388 u16 16),Z500⟩,⟨Z1201,(R Z4949 u60 60),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5453 u63 63),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z6312 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3393,(R Z6624 u95 95),(R u1 Z89 1)⟩,⟨Z813,Z4470,(R (R Z7703 u30 30) u94 94),Z813⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5096 u78 78),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 Z2328 109),(R Z5605 u60 60),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z262,Z3613,Z6878,Z262⟩,⟨Z996,Z4745,Z996,Z996⟩,⟨(R u107 Z1827 107),(R Z5219 u60 60),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R (R Z5771 u32 32) u60 60),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,Z3976,(R (R (R Z7179 u16 16) u30 30) u94 94),Z380⟩,⟨Z1128,Z4868,Z1128,Z1128⟩,⟨Z1993,(R Z5360 u60 60),Z1993,Z1993⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6072 u95 95),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4194,Z7438,(R u107 Z547 107)⟩,⟨Z1235,Z4980,Z1235,Z1235⟩,⟨Z2204,(R Z5476 u48 48),Z2204,Z2204⟩,⟨Z2996,(R Z6372 u95 95),Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z158,Z3458,Z6728,Z158⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4536 u48 48),(R (R Z7778 u30 30) u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1490 u30 30),(R Z5130 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5640 u60 60),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3675,Z6913,(R Z297 u78 78)⟩,⟨Z1019,(R Z4774 u32 32),Z1019,Z1019⟩,⟨Z1873,(R Z5253 u48 48),Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z5817,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z396,(R Z4031 u48 48),(R Z7240 u95 95),Z396⟩,⟨Z1153,(R Z4904 u78 78),Z1153,Z1153⟩,⟨Z2041,(R Z5389 u63 63),Z2041,Z2041⟩,⟨(R Z2835 u120 120),(R (R Z6136 u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4244 u60 60),(R Z7502 u92 92),(R Z590 u16 16)⟩,⟨Z1279,(R Z5007 u48 48),Z1279,Z1279⟩,⟨(R u107 Z2233 107),(R (R Z5507 u60 60) u63 63),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3092,Z6436,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3261 u95 95) u128 128),(R (R Z6540 u92 92) u95 95),(R u65 Z27 65)⟩,⟨(R u109 Z663 109),Z4370,(R Z7580 u95 95),(R u109 Z663 109)⟩,⟨Z1321,(R Z5046 u63 63),Z1321,Z1321⟩,⟨(R u107 Z2276 107),(R Z5543 u32 32),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z188,Z3519,(R Z6796 u92 92),Z188⟩,⟨Z934,(R Z4620 u63 63),Z934,Z934⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R Z5164 u63 63) u78 78),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2507 113),(R Z5692 u63 63),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z340,Z3756,(R (R Z7005 u30 30) u94 94),Z340⟩,⟨Z1070,(R Z4810 u60 60),Z1070,Z1070⟩,⟨Z1939,(R Z5298 u48 48),Z1939,Z1939⟩,⟨(R Z2676 u120 120),Z5984,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z469,Z4096,(R (R (R Z7344 u16 16) u30 30) u94 94),Z469⟩,⟨Z1181,(R Z4932 u48 48),Z1181,Z1181⟩,⟨Z2080,(R Z5428 u60 60),Z2080,Z2080⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,(R (R Z6588 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z752,(R Z4429 u32 32),(R (R Z7656 u30 30) u94 94),Z752⟩,⟨Z1360,(R Z5080 u78 78),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R (R Z5585 u60 60) u63 63),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3574,(R (R (R Z6848 u30 30) u94 94) u95 95),(R u65 Z232 65)⟩,⟨Z983,(R (R Z4698 u48 48) u60 60),Z983,Z983⟩,⟨Z1771,Z5196,Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z5738 u48 48),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z357,Z3861,(R (R (R Z7128 u30 30) u92 92) u94 94),Z357⟩,⟨Z1101,(R Z4839 u32 32),Z1101,Z1101⟩,⟨Z1980,(R Z5330 u32 32),Z1980,Z1980⟩,⟨(R u113 Z2726 113),Z6032,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4142 u78 78),(R Z7401 u92 92),(R Z507 u78 78)⟩,⟨(R u56 Z1208 56),Z4954,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5458,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u62 Z2965 62),(R Z6318 u95 95),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,Z6658,(R u65 Z116 65)⟩,⟨Z823,Z4490,(R (R (R Z7736 u30 30) u92 92) u94 94),Z823⟩,⟨Z1415,(R Z5102 u78 78),Z1415,Z1415⟩,⟨(R u45 Z2336 45),(R Z5611 u32 32),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z269,Z3635,Z6890,Z269⟩,⟨Z1000,(R Z4752 u78 78),Z1000,Z1000⟩,⟨Z1837,(R Z5230 u48 48),Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R (R Z5778 u32 32) u63 63),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z384,Z3992,(R Z7194 u95 95),Z384⟩,⟨Z1137,(R Z4875 u63 63),Z1137,Z1137⟩,⟨Z2006,(R Z5370 u60 60),Z2006,Z2006⟩,⟨(R (R Z2786 u120 120) u126 126),Z6082,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4206,(R Z7448 u92 92),(R u107 Z556 107)⟩,⟨Z1244,Z4984,Z1244,Z1244⟩,⟨(R u43 Z2213 43),(R Z5483 u48 48),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3021 u60 60) u63 63),Z6384,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨Z162,Z3464,Z6741,Z162⟩,⟨Z904,(R Z4556 u32 32),(R (R Z7784 u30 30) u94 94),Z904⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z5137 u63 63) u78 78),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R Z2482 u128 128),(R Z5653 u32 32),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z305,Z3684,(R Z6928 u16 16),Z305⟩,⟨Z1027,Z4785,Z1027,Z1027⟩,⟨Z1880,(R Z5263 u48 48),Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R (R Z5836 u60 60) u63 63),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z401,(R Z4047 u63 63),(R Z7251 u92 92),Z401⟩,⟨Z1157,(R Z4909 u78 78),Z1157,Z1157⟩,⟨Z2047,(R Z5396 u63 63),Z2047,Z2047⟩,⟨Z2839,Z6152,Z2839,Z2839⟩⟩,⟨⟨Z602,(R Z4276 u32 32),(R (R (R Z7522 u30 30) u92 92) u94 94),Z602⟩,⟨Z1286,(R Z5013 u32 32),Z1286,Z1286⟩,⟨(R u107 Z2237 107),Z5512,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3102 u92 92),(R (R Z6458 u30 30) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3143 109),Z6478,(R u1 Z8 1)⟩,⟨(R Z615 u92 92),(R Z4331 u32 32),(R (R Z7533 u30 30) u94 94),(R Z615 u92 92)⟩,⟨Z1302,(R (R Z5020 u32 32) u63 63),Z1302,Z1302⟩,⟨Z2242,(R Z5518 u60 60),Z2242,Z2242⟩⟩,⟨⟨Z167,Z3491,Z6760,Z167⟩,⟨Z920,(R Z4566 u32 32),(R (R Z7792 u30 30) u94 94),Z920⟩,⟨Z1583,(R (R Z5145 u60 60) u78 78),Z1583,Z1583⟩,⟨(R u49 Z2490 49),(R Z5664 u32 32),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z321,Z3712,(R (R Z6962 u30 30) u94 94),Z321⟩,⟨(R Z1037 u92 92),Z4793,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1885,(R (R Z5272 u32 32) u48 48),Z1885,Z1885⟩,⟨(R u56 Z2640 56),(R (R Z5846 u48 48) u63 63),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4062,(R (R Z7260 u30 30) u94 94),(R u1 Z414 1)⟩,⟨Z1162,(R (R Z4916 u48 48) u78 78),Z1162,Z1162⟩,⟨Z2053,(R Z5405 u60 60),Z2053,Z2053⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R Z6198 u30 30) u94 94),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R Z6558 u92 92),(R u65 Z32 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4384 u32 32),(R (R Z7600 u30 30) u94 94),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1333 u30 30),(R Z5058 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z5550 u32 32) u63 63),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z193,Z3533,(R (R Z6809 u30 30) u94 94),Z193⟩,⟨Z960,(R Z4640 u60 60),Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z5701 u48 48) u63 63),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z345,Z3774,Z7023,Z345⟩,⟨Z1082,Z4818,Z1082,Z1082⟩,⟨Z1959,(R (R Z5311 u60 60) u63 63),Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R (R Z5994 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,(R Z4112 u60 60),(R (R (R Z7364 u16 16) u30 30) u94 94),Z478⟩,⟨Z1193,Z4940,Z1193,Z1193⟩,⟨Z2090,(R Z5442 u63 63),Z2090,Z2090⟩,⟨(R u49 Z2902 49),(R Z6272 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R (R Z6594 u30 30) u94 94),(R u65 Z66 65)⟩,⟨(R Z775 u95 95),Z4444,(R Z7691 u92 92),(R Z775 u95 95)⟩,⟨Z1371,(R Z5088 u78 78),Z1371,Z1371⟩,⟨(R u109 Z2321 109),(R Z5595 u60 60),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z247,Z3585,(R (R Z6853 u30 30) u94 94),Z247⟩,⟨Z989,Z4735,Z989,Z989⟩,⟨Z1780,Z5208,Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R (R Z5758 u32 32) u60 60),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3875,(R (R Z7141 u30 30) u94 94),Z366⟩,⟨Z1111,(R Z4854 u48 48),Z1111,Z1111⟩,⟨Z1985,(R Z5339 u63 63),Z1985,Z1985⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6056,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z512,(R Z4160 u78 78),(R (R Z7414 u30 30) u94 94),Z512⟩,⟨(R u56 Z1220 56),(R Z4963 u60 60),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2177,(R Z5465 u32 32),Z2177,Z2177⟩,⟨Z2986,Z6352,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z6680,(R u65 Z127 65)⟩,⟨(R Z829 u78 78),(R Z4514 u32 32),(R (R (R Z7770 u30 30) u94 94) u95 95),(R Z829 u78 78)⟩,⟨(R (R Z1436 u32 32) u60 60),(R (R Z5114 u63 63) u78 78),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R u109 Z2357 109),(R Z5622 u60 60),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z285,Z3653,Z6903,Z285⟩,⟨Z1005,(R (R Z4758 u32 32) u78 78),Z1005,Z1005⟩,⟨Z1858,(R Z5237 u32 32),Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z5790,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z389,Z4008,(R (R Z7218 u30 30) u94 94),Z389⟩,⟨(R Z1146 u94 94),(R Z4888 u63 63),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2020,(R (R Z5377 u32 32) u48 48),Z2020,Z2020⟩,⟨Z2827,Z6096,Z2827,Z2827⟩⟩,⟨⟨Z567,Z4220,(R (R Z7456 u30 30) u94 94),Z567⟩,⟨(R Z1253 u120 120),Z4993,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2225 43),(R Z5491 u60 60),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),Z6404,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3151 109),(R (R Z6498 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u45 Z628 45),Z4340,(R (R Z7537 u30 30) u94 94),(R u45 Z628 45)⟩,⟨Z1307,(R Z5026 u60 60),Z1307,Z1307⟩,⟨(R u107 Z2269 107),(R Z5529 u60 60),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z176,Z3498,(R Z6773 u16 16),Z176⟩,⟨Z926,(R (R Z4578 u32 32) u60 60),Z7819,Z926⟩,⟨(R (R Z1594 u32 32) u63 63),(R (R Z5151 u32 32) u78 78),(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨(R u49 Z2496 49),(R (R Z5671 u32 32) u63 63),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z329,Z3718,(R (R Z6983 u30 30) u94 94),Z329⟩,⟨(R Z1041 u92 92),Z4799,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1889,(R Z5282 u60 60),Z1889,Z1889⟩,⟨Z2663,(R (R Z5861 u60 60) u63 63),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z440 65),Z4074,Z7278,(R u65 Z440 65)⟩,⟨Z1166,Z4922,Z1166,Z1166⟩,⟨(R u56 Z2061 56),Z5418,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6210,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,(R (R Z6578 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z724,(R Z4402 u48 48),Z7624,Z724⟩,⟨Z1353,(R (R Z5072 u63 63) u78 78),Z1353,Z1353⟩,⟨(R u45 Z2309 45),(R Z5569 u60 60),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,Z6826,(R u1 Z206 1)⟩,⟨Z969,(R Z4656 u48 48),Z969,Z969⟩,⟨Z1742,(R (R Z5182 u63 63) u78 78),Z1742,Z1742⟩,⟨(R u113 Z2516 113),(R Z5711 u32 32),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z349,Z3823,Z7049,Z349⟩,⟨Z1091,Z4827,Z1091,Z1091⟩,⟨Z1966,(R Z5317 u32 32),Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R Z6000 u95 95),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z489,(R Z4126 u78 78),(R (R (R Z7368 u16 16) u30 30) u94 94),Z489⟩,⟨(R Z1198 u95 95),Z4945,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R Z2099 u120 120),Z5448,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2928 113),Z6304,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R Z6614 u95 95),(R u65 Z70 65)⟩,⟨Z810,(R Z4458 u60 60),(R (R Z7700 u30 30) u94 94),Z810⟩,⟨Z1401,(R Z5093 u78 78),Z1401,Z1401⟩,⟨(R u109 Z2325 109),Z5601,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z257,Z3606,Z6871,Z257⟩,⟨Z993,Z4742,Z993,Z993⟩,⟨(R u43 Z1789 43),Z5213,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R (R Z5765 u32 32) u60 60),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3895,Z7160,(R Z377 u16 16)⟩,⟨Z1124,(R (R Z4863 u32 32) u48 48),Z1124,Z1124⟩,⟨Z1990,(R Z5351 u63 63),Z1990,Z1990⟩,⟨Z2770,(R (R Z6066 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4172 u48 48) u78 78),(R Z7434 u92 92),(R u43 Z531 43)⟩,⟨Z1230,Z4970,Z1230,Z1230⟩,⟨Z2201,(R (R Z5470 u32 32) u60 60),Z2201,Z2201⟩,⟨(R Z2993 u126 126),(R Z6364 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3452,(R (R Z6722 u30 30) u94 94),Z141⟩,⟨(R u49 (R u1 Z850 1) 49),Z4530,(R (R (R Z7774 u30 30) u94 94) u95 95),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,(R (R Z5124 u60 60) u78 78),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5633 u48 48),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3665,Z6910,(R Z294 u78 78)⟩,⟨Z1009,(R (R Z4767 u63 63) u78 78),Z1009,Z1009⟩,⟨Z1863,(R Z5244 u60 60),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R Z5804 u60 60),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z393,Z4024,Z7236,Z393⟩,⟨Z1150,(R (R Z4895 u48 48) u60 60),Z1150,Z1150⟩,⟨Z2032,Z5384,Z2032,Z2032⟩,⟨Z2832,Z6124,Z2832,Z2832⟩⟩,⟨⟨(R Z586 u16 16),Z4232,Z7476,(R Z586 u16 16)⟩,⟨Z1275,(R Z4999 u60 60),Z1275,Z1275⟩,⟨(R u107 Z2229 107),(R Z5498 u63 63),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R Z6420 u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3248,(R (R (R Z6533 u30 30) u92 92) u94 94),(R u65 Z24 65)⟩,⟨(R u109 Z657 109),Z4348,Z7558,(R u109 Z657 109)⟩,⟨Z1315,(R Z5039 u60 60),Z1315,Z1315⟩,⟨(R u107 Z2273 107),(R Z5537 u48 48),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z185,Z3505,Z6788,Z185⟩,⟨Z931,Z4598,Z7846,Z931⟩,⟨(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R Z5159 u78 78),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u49 Z2502 49),(R Z5684 u60 60),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z334,Z3737,(R (R Z7002 u30 30) u94 94),Z334⟩,⟨Z1065,(R Z4803 u32 32),Z1065,Z1065⟩,⟨(R u109 Z1918 109),Z5292,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R Z5966 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z459,(R Z4084 u32 32),(R (R (R Z7311 u16 16) u30 30) u94 94),Z459⟩,⟨Z1177,Z4928,Z1177,Z1177⟩,⟨Z2076,Z5423,Z2076,Z2076⟩,⟨(R u56 Z2853 56),(R Z6244 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R (R Z6585 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R Z749 u16 16),Z4422,(R (R Z7653 u30 30) u94 94),(R Z749 u16 16)⟩,⟨(R Z1357 u92 92),(R Z5076 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5576 u63 63),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3560,(R Z6843 u92 92),(R u65 Z226 65)⟩,⟨Z980,(R Z4676 u48 48),Z980,Z980⟩,⟨Z1768,Z5193,Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R Z5720 u48 48),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z353,Z3843,(R (R Z7086 u30 30) u94 94),Z353⟩,⟨Z1096,(R Z4833 u48 48),Z1096,Z1096⟩,⟨Z1972,(R Z5322 u48 48),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6016,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z501,(R Z4136 u78 78),(R Z7393 u16 16),Z501⟩,⟨Z1204,(R Z4951 u63 63),Z1204,Z1204⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5454 u32 32),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2942,(R (R Z6313 u30 30) u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3394,Z6630,(R u1 Z91 1)⟩,⟨Z820,(R Z4474 u32 32),(R (R (R (R Z7733 u30 30) u92 92) u94 94) u95 95),Z820⟩,⟨(R Z1410 u92 92),(R (R Z5097 u48 48) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(R Z5608 u32 32),Z2329,Z2329⟩⟩,⟨⟨Z263,Z3620,(R Z6885 u16 16),Z263⟩,⟨Z997,(R Z4746 u48 48),Z997,Z997⟩,⟨(R u107 Z1828 107),(R Z5221 u63 63),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R (R Z5773 u32 32) u63 63),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z381,(R Z3980 u78 78),(R Z7184 u16 16),Z381⟩,⟨Z1131,Z4869,Z1131,Z1131⟩,⟨Z1994,(R Z5362 u63 63),Z1994,Z1994⟩,⟨(R Z2783 u120 120),Z6074,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4196,Z7442,(R u107 Z548 107)⟩,⟨Z1238,(R Z4981 u32 32),Z1238,Z1238⟩,⟨Z2205,(R Z5478 u60 60),Z2205,Z2205⟩,⟨(R Z2997 u126 126),Z6378,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z3460,Z6731,Z159⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4544 u60 60),(R (R Z7779 u30 30) u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1509,(R Z5132 u78 78),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5644 u48 48) u60 60),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3680,Z6915,(R Z298 u78 78)⟩,⟨Z1021,(R Z4781 u60 60),Z1021,Z1021⟩,⟨Z1875,(R Z5255 u60 60),Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z5823 u48 48),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z397,(R Z4032 u48 48),Z7242,Z397⟩,⟨Z1154,(R Z4905 u78 78),Z1154,Z1154⟩,⟨Z2043,Z5391,Z2043,Z2043⟩,⟨(R Z2836 u120 120),(R Z6138 u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4252 u63 63),(R (R Z7503 u30 30) u94 94),(R Z591 u16 16)⟩,⟨Z1281,(R Z5009 u60 60),Z1281,Z1281⟩,⟨(R u107 Z2234 107),Z5509,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3099 u128 128),Z6440,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3262 u95 95) u128 128),(R Z6542 u92 92),(R u65 Z28 65)⟩,⟨(R u109 Z664 109),Z4372,(R (R (R Z7588 u30 30) u92 92) u94 94),(R u109 Z664 109)⟩,⟨Z1322,(R (R Z5048 u48 48) u60 60),Z1322,Z1322⟩,⟨(R u107 Z2277 107),(R Z5544 u32 32),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z189,Z3521,(R (R Z6797 u30 30) u94 94),Z189⟩,⟨Z941,Z4624,Z941,Z941⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5166 u78 78),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R Z5693 u48 48),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z341,Z3763,(R (R Z7006 u30 30) u94 94),Z341⟩,⟨Z1071,(R Z4812 u63 63),Z1071,Z1071⟩,⟨Z1943,(R Z5300 u60 60),Z1943,Z1943⟩,⟨(R Z2677 u120 120),Z5986,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z471,Z4098,(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),Z471⟩,⟨Z1184,(R Z4934 u60 60),Z1184,Z1184⟩,⟨Z2082,(R Z5430 u63 63),Z2082,Z2082⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,(R (R Z6589 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z755,(R Z4430 u32 32),(R (R Z7657 u30 30) u94 94),Z755⟩,⟨Z1361,(R Z5081 u78 78),Z1361,Z1361⟩,⟨(R u109 Z2317 109),Z5587,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3575,(R (R Z6849 u30 30) u94 94),(R u65 Z233 65)⟩,⟨Z984,(R (R Z4700 u48 48) u60 60),Z984,Z984⟩,⟨Z1774,Z5199,Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z5740 u60 60),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z359,Z3866,(R (R (R Z7137 u30 30) u94 94) u95 95),Z359⟩,⟨Z1102,(R Z4846 u60 60),Z1102,Z1102⟩,⟨Z1981,Z5331,Z1981,Z1981⟩,⟨Z2731,Z6036,Z2731,Z2731⟩⟩,⟨⟨(R Z508 u78 78),(R Z4146 u78 78),(R (R Z7402 u30 30) u94 94),(R Z508 u78 78)⟩,⟨(R u56 Z1211 56),Z4955,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5459 u48 48),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2970 u60 60),(R Z6320 u95 95),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3403,Z6662,(R u65 Z117 65)⟩,⟨(R Z824 u78 78),(R Z4494 u48 48),(R (R (R Z7737 u30 30) u92 92) u94 94),(R Z824 u78 78)⟩,⟨Z1416,(R Z5108 u78 78),Z1416,Z1416⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5612 u32 32) u48 48),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z270,Z3637,(R (R Z6892 u30 30) u94 94),Z270⟩,⟨Z1001,(R Z4753 u78 78),Z1001,Z1001⟩,⟨Z1849,(R Z5232 u60 60),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R (R Z5780 u32 32) u48 48) u60 60),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z385,Z3996,Z7196,Z385⟩,⟨Z1140,Z4876,Z1140,Z1140⟩,⟨Z2008,(R Z5372 u63 63),Z2008,Z2008⟩,⟨Z2787,Z6084,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),Z4210,(R Z7451 u92 92),(R u107 Z557 107)⟩,⟨(R Z1249 u120 120),(R Z4986 u48 48),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u43 Z2214 43),(R Z5485 u60 60),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3028 107),Z6386,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z163,Z3465,Z6746,Z163⟩,⟨Z905,(R Z4558 u32 32),(R (R Z7787 u30 30) u94 94),Z905⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5138 u32 32) u78 78),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨Z2483,Z5657,Z2483,Z2483⟩⟩,⟨⟨Z308,Z3688,(R Z6929 u16 16),Z308⟩,⟨Z1028,(R Z4789 u32 32),Z1028,Z1028⟩,⟨Z1881,(R Z5265 u60 60),Z1881,Z1881⟩,⟨(R u113 Z2616 113),(R Z5838 u48 48),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z402,(R Z4048 u63 63),(R Z7255 u92 92),Z402⟩,⟨Z1158,(R Z4910 u78 78),Z1158,Z1158⟩,⟨Z2048,(R Z5398 u48 48),Z2048,Z2048⟩,⟨(R u56 Z2841 56),Z6156,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z609,(R Z4294 u48 48),(R (R Z7523 u92 92) u95 95),Z609⟩,⟨Z1287,(R Z5014 u32 32),Z1287,Z1287⟩,⟨(R u107 Z2238 107),Z5513,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z6460 u30 30) u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3145 109),Z6484,(R u1 Z9 1)⟩,⟨(R Z616 u92 92),(R Z4332 u32 32),(R (R Z7534 u30 30) u94 94),(R Z616 u92 92)⟩,⟨Z1304,Z5022,Z1304,Z1304⟩,⟨(R u43 Z2244 43),(R Z5520 u63 63),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z172,Z3493,Z6761,Z172⟩,⟨Z921,(R Z4568 u32 32),(R (R Z7794 u30 30) u94 94),Z921⟩,⟨Z1584,(R (R Z5147 u63 63) u78 78),Z1584,Z1584⟩,⟨(R u49 Z2491 49),(R Z5665 u32 32),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z322,Z3713,(R (R Z6973 u30 30) u94 94),Z322⟩,⟨Z1038,(R Z4794 u48 48),Z1038,Z1038⟩,⟨Z1886,(R (R Z5274 u32 32) u60 60),Z1886,Z1886⟩,⟨(R u56 Z2647 56),(R (R Z5851 u60 60) u63 63),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z429,Z4064,(R (R Z7261 u30 30) u94 94),Z429⟩,⟨Z1163,(R (R Z4918 u60 60) u78 78),Z1163,Z1163⟩,⟨(R u56 Z2055 56),(R (R Z5409 u48 48) u60 60),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2846 56),(R (R Z6199 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R (R (R Z6570 u30 30) u94 94) u95 95),(R u65 Z34 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4388,(R (R Z7601 u30 30) u94 94),(R (R Z695 u16 16) u30 30)⟩,⟨Z1341,(R Z5067 u78 78),Z1341,Z1341⟩,⟨(R u45 Z2301 45),Z5560,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z194,Z3545,(R (R Z6820 u30 30) u94 94),Z194⟩,⟨Z962,(R Z4648 u63 63),Z962,Z962⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5175 u60 60) u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z5706 u60 60) u63 63),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z346,Z3794,Z7028,Z346⟩,⟨Z1083,(R Z4821 u48 48),Z1083,Z1083⟩,⟨Z1962,Z5314,Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R Z5995 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z483,(R Z4120 u63 63),(R (R (R Z7365 u16 16) u30 30) u94 94),Z483⟩,⟨(R Z1195 u95 95),(R Z4942 u32 32),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2093,Z5443,Z2093,Z2093⟩,⟨(R u49 Z2904 49),(R Z6284 u16 16),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R (R Z6596 u30 30) u94 94),(R u65 Z67 65)⟩,⟨(R Z776 u95 95),Z4446,(R Z7695 u92 92),(R Z776 u95 95)⟩,⟨Z1383,(R Z5090 u78 78),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z5598 u32 32),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z249,Z3589,(R (R Z6854 u30 30) u94 94),Z249⟩,⟨Z990,Z4737,Z990,Z990⟩,⟨Z1781,Z5209,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R (R Z5760 u32 32) u63 63),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z369,Z3876,(R (R Z7142 u30 30) u94 94),Z369⟩,⟨Z1114,(R Z4856 u60 60),Z1114,Z1114⟩,⟨Z1987,Z5343,Z1987,Z1987⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6058,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4164 u78 78),(R Z7424 u92 92),(R u43 Z516 43)⟩,⟨(R Z1222 u32 32),(R Z4965 u63 63),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2178,(R Z5466 u32 32),Z2178,Z2178⟩,⟨Z2987,Z6356,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,Z6692,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4516 u32 32),(R (R (R Z7771 u30 30) u94 94) u95 95),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1437 u60 60),(R (R Z5117 u32 32) u78 78),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2360 109),Z5626,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z286,Z3654,Z6906,Z286⟩,⟨Z1006,(R Z4761 u78 78),Z1006,Z1006⟩,⟨Z1859,Z5239,Z1859,Z1859⟩,⟨(R u49 Z2577 49),(R Z5791 u48 48),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z390,(R Z4010 u32 32),(R (R Z7229 u30 30) u94 94),Z390⟩,⟨(R Z1147 u94 94),(R Z4889 u48 48),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2021,(R (R Z5379 u32 32) u60 60),Z2021,Z2021⟩,⟨Z2828,Z6102,Z2828,Z2828⟩⟩,⟨⟨Z573,Z4224,(R (R Z7457 u30 30) u94 94),Z573⟩,⟨Z1254,Z4994,Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R Z5493 u63 63),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),(R Z6412 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3153 u126 126),Z6510,(R u65 Z21 65)⟩,⟨(R u45 Z631 45),Z4342,Z7549,(R u45 Z631 45)⟩,⟨Z1309,(R Z5028 u63 63),Z1309,Z1309⟩,⟨(R u107 Z2270 107),(R Z5531 u63 63),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z178,Z3500,(R Z6775 u16 16),Z178⟩,⟨Z927,(R (R Z4580 u32 32) u60 60),Z7827,Z927⟩,⟨(R (R Z1595 u32 32) u63 63),(R (R (R Z5152 u32 32) u48 48) u78 78),(R (R Z1595 u32 32) u63 63),(R (R Z1595 u32 32) u63 63)⟩,⟨(R u49 Z2497 49),Z5672,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z330,Z3719,(R (R (R Z6992 u30 30) u92 92) u94 94),Z330⟩,⟨Z1042,Z4800,Z1042,Z1042⟩,⟨Z1890,(R Z5284 u63 63),Z1890,Z1890⟩,⟨Z2664,(R (R (R Z5867 u48 48) u60 60) u63 63),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z446 65),Z4078,Z7279,(R u65 Z446 65)⟩,⟨Z1167,Z4923,Z1167,Z1167⟩,⟨Z2062,Z5420,Z2062,Z2062⟩,⟨(R u56 Z2850 56),Z6214,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R (R Z6580 u30 30) u94 94),(R u1 Z39 1)⟩,⟨(R Z746 u16 16),(R Z4404 u48 48),(R (R (R Z7643 u30 30) u92 92) u94 94),(R Z746 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5073 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2310 45),(R Z5571 u63 63),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3555,(R (R Z6830 u30 30) u94 94),(R u1 Z213 1)⟩,⟨Z970,(R Z4664 u60 60),Z970,Z970⟩,⟨Z1754,(R (R (R Z5184 u48 48) u60 60) u78 78),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R (R Z5712 u32 32) u48 48),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z350,Z3828,Z7050,Z350⟩,⟨Z1093,(R Z4828 u32 32),Z1093,Z1093⟩,⟨Z1967,Z5318,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6002,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,(R Z4128 u78 78),(R Z7379 u16 16),Z495⟩,⟨(R Z1199 u95 95),Z4946,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R Z2100 u120 120),(R Z5449 u48 48),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u113 Z2930 113),Z6306,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,(R Z6616 u95 95),(R u65 Z71 65)⟩,⟨Z811,(R Z4460 u60 60),(R (R Z7701 u30 30) u94 94),Z811⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5094 u78 78),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 Z2326 109),Z5602,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z258,Z3609,Z6874,Z258⟩,⟨Z994,Z4743,Z994,Z994⟩,⟨(R u107 Z1815 107),Z5216,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),(R (R Z5767 u32 32) u63 63),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3946,Z7163,(R Z378 u16 16)⟩,⟨Z1125,(R (R Z4865 u32 32) u60 60),Z1125,Z1125⟩,⟨Z1991,(R Z5353 u32 32),Z1991,Z1991⟩,⟨Z2779,(R (R Z6068 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4180 u60 60) u78 78),(R (R Z7435 u30 30) u94 94),(R u107 Z542 107)⟩,⟨Z1232,(R Z4976 u60 60),Z1232,Z1232⟩,⟨Z2202,(R (R Z5472 u32 32) u63 63),Z2202,Z2202⟩,⟨(R Z2994 u126 126),(R (R Z6366 u30 30) u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨Z150,Z3454,Z6726,Z150⟩,⟨(R u113 (R u65 Z866 65) 113),Z4532,(R (R Z7776 u30 30) u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1477,(R (R Z5126 u63 63) u78 78),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5635 u60 60),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3671,Z6911,(R Z295 u78 78)⟩,⟨Z1016,Z4769,Z1016,Z1016⟩,⟨Z1864,(R Z5246 u63 63),Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z5806 u63 63),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z394,Z4026,(R Z7238 u92 92),Z394⟩,⟨Z1151,(R (R Z4897 u48 48) u63 63),Z1151,Z1151⟩,⟨Z2035,(R Z5385 u48 48),Z2035,Z2035⟩,⟨Z2833,(R Z6132 u92 92),Z2833,Z2833⟩⟩,⟨⟨(R Z587 u16 16),(R Z4234 u48 48),Z7480,(R Z587 u16 16)⟩,⟨Z1276,(R Z5001 u63 63),Z1276,Z1276⟩,⟨(R u107 Z2230 107),(R (R Z5500 u48 48) u60 60),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3047,Z6428,Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3258 u128 128),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u65 Z25 65)⟩,⟨(R u109 Z659 109),(R Z4350 u48 48),(R (R Z7569 u30 30) u94 94),(R u109 Z659 109)⟩,⟨Z1316,(R Z5042 u48 48),Z1316,Z1316⟩,⟨(R u107 Z2274 107),(R Z5539 u60 60),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z186,Z3506,Z6789,Z186⟩,⟨Z932,(R Z4604 u48 48),Z7849,Z932⟩,⟨(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R Z5160 u48 48) u78 78),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u49 Z2505 49),Z5687,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z335,Z3738,(R (R Z7003 u30 30) u94 94),Z335⟩,⟨Z1067,Z4807,Z1067,Z1067⟩,⟨(R u109 Z1924 109),(R Z5295 u60 60),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,Z5972,Z2674,Z2674⟩⟩,⟨⟨Z463,Z4088,(R (R (R Z7323 u16 16) u30 30) u94 94),Z463⟩,⟨Z1178,Z4930,Z1178,Z1178⟩,⟨Z2077,Z5424,Z2077,Z2077⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6248 u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R (R Z6586 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z750,Z4426,(R (R Z7654 u30 30) u94 94),Z750⟩,⟨(R Z1358 u94 94),(R (R Z5078 u32 32) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z5578 u48 48) u60 60),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,(R Z6845 u92 92),(R u65 Z227 65)⟩,⟨Z981,(R Z4684 u60 60),Z981,Z981⟩,⟨Z1769,Z5194,Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R Z5722 u60 60),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z354,Z3854,(R (R Z7098 u30 30) u94 94),Z354⟩,⟨Z1098,(R Z4835 u60 60),Z1098,Z1098⟩,⟨Z1973,(R Z5324 u60 60),Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z6018,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,(R Z4138 u78 78),Z7398,Z505⟩,⟨(R u56 Z1205 56),Z4952,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5455,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,(R (R Z6314 u30 30) u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,Z6638,(R u1 Z100 1)⟩,⟨Z821,(R Z4476 u32 32),(R (R (R Z7734 u30 30) u92 92) u94 94),Z821⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5099 u60 60) u78 78),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u45 Z2334 45),(R Z5609 u32 32),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,Z3632,Z6887,Z267⟩,⟨Z998,(R Z4748 u60 60),Z998,Z998⟩,⟨(R u107 Z1830 107),Z5222,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),(R (R Z5774 u32 32) u48 48),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,Z3984,Z7191,Z382⟩,⟨Z1133,Z4870,Z1133,Z1133⟩,⟨Z1995,(R Z5363 u32 32),Z1995,Z1995⟩,⟨(R (R Z2784 u120 120) u126 126),Z6076,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4198,(R (R (R Z7444 u30 30) u92 92) u94 94),(R u107 Z551 107)⟩,⟨Z1239,Z4982,Z1239,Z1239⟩,⟨Z2206,(R Z5480 u63 63),Z2206,Z2206⟩,⟨(R Z2998 u126 126),Z6380,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨Z160,Z3462,(R Z6738 u92 92),Z160⟩,⟨Z883,(R Z4552 u63 63),(R (R Z7782 u30 30) u94 94),Z883⟩,⟨Z1510,(R (R Z5133 u48 48) u78 78),Z1510,Z1510⟩,⟨Z2476,(R (R Z5646 u48 48) u63 63),Z2476,Z2476⟩⟩,⟨⟨(R Z299 u78 78),Z3682,(R (R (R Z6923 u16 16) u30 30) u94 94),(R Z299 u78 78)⟩,⟨Z1022,(R Z4783 u63 63),Z1022,Z1022⟩,⟨Z1876,(R Z5257 u63 63),Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R Z5825 u60 60),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z398,(R Z4039 u60 60),Z7246,Z398⟩,⟨Z1155,(R Z4906 u78 78),Z1155,Z1155⟩,⟨Z2044,(R Z5392 u48 48),Z2044,Z2044⟩,⟨(R Z2837 u120 120),(R Z6140 u95 95),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z592,Z4254,Z7507,Z592⟩,⟨Z1283,(R Z5011 u63 63),Z1283,Z1283⟩,⟨(R u107 Z2235 107),Z5510,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6456 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3263 u95 95),(R Z6550 u92 92),(R u65 Z29 65)⟩,⟨(R Z665 u78 78),Z4374,(R (R (R Z7597 u30 30) u94 94) u95 95),(R Z665 u78 78)⟩,⟨Z1323,(R (R Z5050 u48 48) u63 63),Z1323,Z1323⟩,⟨(R u107 Z2278 107),(R Z5545 u32 32),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z190,Z3522,Z6801,Z190⟩,⟨Z957,Z4626,Z957,Z957⟩,⟨Z1678,(R (R Z5167 u48 48) u78 78),Z1678,Z1678⟩,⟨(R u113 Z2509 113),(R Z5695 u60 60),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z342,Z3769,(R (R Z7007 u30 30) u94 94),Z342⟩,⟨Z1072,Z4813,Z1072,Z1072⟩,⟨Z1950,(R Z5302 u63 63),Z1950,Z1950⟩,⟨(R Z2679 u120 120),(R Z5990 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z472,Z4100,(R (R Z7358 u16 16) u92 92),Z472⟩,⟨Z1186,(R Z4936 u63 63),Z1186,Z1186⟩,⟨Z2084,(R Z5433 u32 32),Z2084,Z2084⟩,⟨(R u56 Z2859 56),(R (R (R Z6259 u16 16) u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R (R Z6590 u30 30) u94 94),(R u65 Z63 65)⟩,⟨Z772,(R Z4431 u32 32),(R (R Z7658 u30 30) u94 94),Z772⟩,⟨Z1362,(R (R Z5083 u48 48) u78 78),Z1362,Z1362⟩,⟨(R u109 Z2318 109),(R Z5588 u32 32),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3581,(R (R Z6850 u30 30) u94 94),(R u65 Z237 65)⟩,⟨Z985,(R (R Z4708 u48 48) u63 63),Z985,Z985⟩,⟨Z1775,(R Z5203 u48 48),Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z5742 u63 63),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3868,(R (R Z7138 u30 30) u94 94),Z360⟩,⟨Z1105,(R Z4848 u63 63),Z1105,Z1105⟩,⟨Z1982,Z5333,Z1982,Z1982⟩,⟨Z2734,Z6046,Z2734,Z2734⟩⟩,⟨⟨Z509,(R Z4148 u78 78),Z7406,Z509⟩,⟨Z1213,(R Z4956 u32 32),Z1213,Z1213⟩,⟨Z2155,(R Z5461 u60 60),Z2155,Z2155⟩,⟨Z2975,Z6332,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3415,Z6664,(R u65 Z118 65)⟩,⟨(R Z825 u78 78),(R Z4496 u48 48),(R (R (R Z7738 u30 30) u92 92) u94 94),(R Z825 u78 78)⟩,⟨Z1421,(R Z5109 u78 78),Z1421,Z1421⟩,⟨(R u45 Z2338 45),(R (R Z5614 u32 32) u60 60),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z276,Z3639,Z6895,Z276⟩,⟨Z1002,(R Z4754 u78 78),Z1002,Z1002⟩,⟨Z1850,(R Z5234 u63 63),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R (R Z5782 u32 32) u48 48) u63 63),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z386,Z3998,Z7199,Z386⟩,⟨(R Z1142 u94 94),(R Z4880 u60 60),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2012,(R Z5374 u32 32),Z2012,Z2012⟩,⟨(R u56 Z2790 56),Z6086,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4212,(R (R (R Z7453 u30 30) u94 94) u95 95),(R u107 Z558 107)⟩,⟨(R Z1250 u120 120),(R Z4988 u60 60),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u43 Z2216 43),(R Z5487 u63 63),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3031 107),Z6388,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z164,Z3467,(R (R Z6755 u30 30) u94 94),Z164⟩,⟨Z906,(R Z4560 u32 32),(R (R Z7788 u30 30) u94 94),Z906⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5140 u78 78),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R Z2484 u128 128),(R Z5658 u48 48),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z309,Z3707,(R (R Z6937 u30 30) u94 94),Z309⟩,⟨Z1031,Z4790,Z1031,Z1031⟩,⟨Z1882,(R Z5267 u63 63),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z5840 u60 60),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z404,(R Z4052 u78 78),(R (R (R Z7257 u30 30) u94 94) u95 95),Z404⟩,⟨Z1159,(R (R Z4911 u32 32) u78 78),Z1159,Z1159⟩,⟨Z2049,(R Z5400 u60 60),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6160,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4296 u48 48),(R Z7526 u92 92),(R Z612 u92 92)⟩,⟨Z1292,(R Z5015 u32 32),Z1292,Z1292⟩,⟨(R u107 Z2239 107),Z5514,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6464 u95 95),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3147 109),(R Z6494 u92 92),(R u1 Z18 1)⟩,⟨(R Z617 u92 92),Z4334,(R (R Z7535 u30 30) u94 94),(R Z617 u92 92)⟩,⟨Z1305,Z5023,Z1305,Z1305⟩,⟨(R u43 Z2246 43),Z5521,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z174,Z3495,(R Z6767 u16 16),Z174⟩,⟨Z923,(R (R Z4570 u32 32) u48 48),(R Z7808 u95 95),Z923⟩,⟨Z1586,(R (R Z5148 u32 32) u78 78),Z1586,Z1586⟩,⟨(R u49 Z2492 49),(R (R Z5667 u32 32) u48 48),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z323,Z3715,Z6976,Z323⟩,⟨(R Z1039 u92 92),(R Z4796 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1887,(R (R Z5276 u32 32) u63 63),Z1887,Z1887⟩,⟨(R Z2652 u60 60),(R (R Z5854 u48 48) u60 60),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4068,(R (R Z7262 u30 30) u94 94),(R u65 Z434 65)⟩,⟨Z1164,(R (R Z4920 u63 63) u78 78),Z1164,Z1164⟩,⟨Z2056,(R (R Z5411 u48 48) u63 63),Z2056,Z2056⟩,⟨(R u56 Z2847 56),(R Z6204 u95 95),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3322,(R (R (R Z6572 u30 30) u94 94) u95 95),(R u1 Z36 1)⟩,⟨(R Z696 u30 30),Z4392,(R (R Z7602 u30 30) u94 94),(R Z696 u30 30)⟩,⟨Z1342,(R (R Z5068 u48 48) u78 78),Z1342,Z1342⟩,⟨(R u45 Z2306 45),(R Z5561 u48 48),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3546,Z6824,(R u1 Z195 1)⟩,⟨Z967,Z4650,Z967,Z967⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5178 u48 48) u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5708 u32 32),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z347,Z3799,Z7031,Z347⟩,⟨Z1089,(R Z4823 u60 60),Z1089,Z1089⟩,⟨Z1964,Z5315,Z1964,Z1964⟩,⟨(R u49 Z2700 49),(R (R Z5996 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z484,(R Z4122 u78 78),(R (R (R Z7366 u16 16) u30 30) u94 94),Z484⟩,⟨(R Z1196 u95 95),Z4943,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2096 u120 120),(R Z5444 u32 32),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2921 113),Z6294,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R Z6604 u95 95),(R u65 Z68 65)⟩,⟨Z808,(R Z4450 u48 48),(R (R (R Z7697 u30 30) u94 94) u95 95),Z808⟩,⟨Z1385,(R Z5091 u78 78),Z1385,Z1385⟩,⟨(R u109 Z2323 109),Z5599,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z255,Z3591,Z6864,Z255⟩,⟨Z991,Z4738,Z991,Z991⟩,⟨Z1782,Z5211,Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z5762 u32 32),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3879,(R Z7149 u95 95),Z372⟩,⟨(R Z1119 u30 30),(R Z4860 u32 32),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1988,(R Z5347 u48 48),Z1988,Z1988⟩,⟨(R u56 Z2750 56),(R Z6062 u92 92),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4168 u78 78),(R (R Z7425 u30 30) u94 94),(R u43 Z519 43)⟩,⟨Z1228,Z4966,Z1228,Z1228⟩,⟨Z2195,(R Z5467 u32 32),Z2195,Z2195⟩,⟨Z2988,Z6358,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,Z6696,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4526,(R (R (R Z7772 u30 30) u94 94) u95 95),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5118 u78 78),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5627 u48 48),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z289,Z3656,(R Z6907 u92 92),Z289⟩,⟨Z1007,(R (R Z4763 u48 48) u78 78),Z1007,Z1007⟩,⟨Z1861,Z5240,Z1861,Z1861⟩,⟨(R u49 Z2578 49),(R Z5801 u63 63),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z391,(R Z4012 u32 32),Z7233,Z391⟩,⟨Z1148,(R Z4891 u60 60),Z1148,Z1148⟩,⟨Z2028,(R (R Z5381 u32 32) u63 63),Z2028,Z2028⟩,⟨Z2830,Z6116,Z2830,Z2830⟩⟩,⟨⟨Z579,Z4228,(R (R Z7458 u30 30) u94 94),Z579⟩,⟨Z1255,Z4996,Z1255,Z1255⟩,⟨(R u107 Z2227 107),(R Z5494 u48 48),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3042 107),(R (R Z6414 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u62 Z3169 62) 64),Z6518,(R u65 Z22 65)⟩,⟨(R u45 Z634 45),Z4344,Z7554,(R u45 Z634 45)⟩,⟨Z1310,Z5030,Z1310,Z1310⟩,⟨(R u107 Z2271 107),(R Z5532 u32 32),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z181,Z3501,(R Z6783 u92 92),Z181⟩,⟨Z929,(R (R Z4586 u32 32) u63 63),Z7837,Z929⟩,⟨(R (R Z1596 u32 32) u63 63),(R (R (R Z5154 u32 32) u60 60) u78 78),(R (R Z1596 u32 32) u63 63),(R (R Z1596 u32 32) u63 63)⟩,⟨(R u49 Z2499 49),(R Z5677 u60 60),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z332,Z3733,(R Z6997 u92 92),Z332⟩,⟨Z1044,Z4801,Z1044,Z1044⟩,⟨(R u45 Z1892 45),Z5286,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,Z5956,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z449 65),Z4080,Z7287,(R u65 Z449 65)⟩,⟨Z1168,Z4924,Z1168,Z1168⟩,⟨(R u56 Z2065 56),(R Z5421 u32 32),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6220,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,(R (R Z6582 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),(R Z4412 u60 60),(R Z7647 u92 92),(R Z747 u16 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5074 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2311 45),(R Z5572 u48 48),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3557,(R (R (R Z6839 u30 30) u92 92) u94 94),(R u65 Z221 65)⟩,⟨Z971,(R Z4672 u63 63),Z971,Z971⟩,⟨Z1755,(R (R (R Z5186 u48 48) u63 63) u78 78),Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R (R Z5714 u32 32) u60 60),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z351,Z3830,(R (R (R Z7059 u16 16) u30 30) u94 94),Z351⟩,⟨Z1094,Z4829,Z1094,Z1094⟩,⟨Z1969,Z5319,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z6012,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z499,(R Z4130 u78 78),(R Z7384 u16 16),Z499⟩,⟨(R Z1200 u95 95),(R Z4947 u48 48),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R Z2101 u120 120),(R Z5451 u60 60),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u113 Z2934 113),(R Z6310 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3392,(R Z6620 u95 95),Z88⟩,⟨Z812,(R Z4468 u63 63),(R (R Z7702 u30 30) u94 94),Z812⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5095 u78 78),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2327 109),(R Z5603 u48 48),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z261,Z3610,Z6875,Z261⟩,⟨Z995,Z4744,Z995,Z995⟩,⟨(R u107 Z1818 107),(R Z5217 u48 48),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),(R (R Z5769 u32 32) u48 48),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3974,Z7167,(R Z379 u16 16)⟩,⟨Z1127,(R (R Z4867 u32 32) u63 63),Z1127,Z1127⟩,⟨Z1992,(R Z5358 u48 48),Z1992,Z1992⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6070 u95 95),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4188 u63 63) u78 78),(R Z7436 u95 95),(R u107 Z545 107)⟩,⟨Z1233,(R Z4978 u63 63),Z1233,Z1233⟩,⟨Z2203,Z5475,Z2203,Z2203⟩,⟨(R Z2995 u126 126),(R (R Z6368 u30 30) u94 94),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨Z156,Z3455,Z6727,Z156⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4534 u48 48),(R (R Z7777 u30 30) u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1489 u30 30),(R (R Z5128 u32 32) u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5638 u48 48),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z296,Z3672,Z6912,Z296⟩,⟨Z1018,Z4772,Z1018,Z1018⟩,⟨Z1869,Z5252,Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R (R Z5808 u48 48) u60 60),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z395,Z4028,(R (R Z7239 u30 30) u94 94),Z395⟩,⟨Z1152,(R (R Z4902 u60 60) u63 63),Z1152,Z1152⟩,⟨Z2038,(R Z5387 u60 60),Z2038,Z2038⟩,⟨(R Z2834 u120 120),(R (R Z6134 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4236 u48 48),(R (R Z7492 u30 30) u94 94),(R Z588 u16 16)⟩,⟨Z1278,(R Z5002 u32 32),Z1278,Z1278⟩,⟨(R u107 Z2232 107),(R (R Z5502 u48 48) u63 63),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3080,Z6432,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3260 u95 95) u128 128),(R (R (R Z6536 u30 30) u92 92) u94 94),(R u65 Z26 65)⟩,⟨(R u109 Z660 109),(R Z4352 u48 48),(R (R Z7579 u30 30) u94 94),(R u109 Z660 109)⟩,⟨Z1317,(R Z5044 u60 60),Z1317,Z1317⟩,⟨(R u107 Z2275 107),(R Z5541 u63 63),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z187,Z3517,Z6790,Z187⟩,⟨Z933,(R Z4612 u60 60),Z933,Z933⟩,⟨(R (R (R Z1675 u94 94) u95 95) u128 128),(R (R Z5162 u60 60) u78 78),(R (R (R Z1675 u94 94) u95 95) u128 128),(R (R (R Z1675 u94 94) u95 95) u128 128)⟩,⟨(R u113 Z2506 113),(R Z5690 u60 60),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z336,Z3741,(R (R Z7004 u30 30) u94 94),Z336⟩,⟨Z1068,(R Z4808 u48 48),Z1068,Z1068⟩,⟨(R u109 Z1931 109),(R Z5297 u63 63),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u120 120),Z5974,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z466,Z4092,(R (R (R Z7334 u16 16) u30 30) u94 94),Z466⟩,⟨Z1180,Z4931,Z1180,Z1180⟩,⟨Z2079,(R Z5426 u48 48),Z2079,Z2079⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z6254 u16 16) u92 92),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R (R Z6587 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z751,Z4428,(R (R Z7655 u30 30) u94 94),Z751⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5079 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2315 109),(R (R Z5580 u48 48) u63 63),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3569,(R Z6846 u92 92),(R u65 Z231 65)⟩,⟨Z982,(R Z4692 u63 63),Z982,Z982⟩,⟨Z1770,Z5195,Z1770,Z1770⟩,⟨Z2522,(R Z5735 u60 60),Z2522,Z2522⟩⟩,⟨⟨Z356,Z3855,(R (R Z7109 u30 30) u94 94),Z356⟩,⟨Z1099,(R Z4837 u63 63),Z1099,Z1099⟩,⟨Z1979,(R Z5326 u63 63),Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z6020,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4140 u78 78),Z7399,(R Z506 u78 78)⟩,⟨Z1207,Z4953,Z1207,Z1207⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5457,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u62 Z2963 62),(R (R Z6316 u30 30) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,Z6640,(R u65 Z115 65)⟩,⟨Z822,Z4488,(R (R (R Z7735 u30 30) u92 92) u94 94),Z822⟩,⟨(R Z1412 u95 95),(R (R Z5101 u63 63) u78 78),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5610 u32 32),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z268,Z3633,Z6888,Z268⟩,⟨Z999,(R Z4750 u63 63),Z999,Z999⟩,⟨Z1833,(R Z5225 u32 32),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R Z5776 u32 32) u60 60),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z3990,(R (R Z7193 u30 30) u94 94),Z383⟩,⟨Z1134,(R Z4873 u60 60),Z1134,Z1134⟩,⟨Z1996,(R Z5368 u48 48),Z1996,Z1996⟩,⟨(R Z2785 u126 126),Z6078,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4202,(R Z7447 u92 92),(R u107 Z554 107)⟩,⟨Z1241,Z4983,Z1241,Z1241⟩,⟨(R u43 Z2212 43),Z5482,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z6382,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z161,Z3463,(R (R Z6739 u30 30) u94 94),Z161⟩,⟨Z894,(R Z4554 u32 32),(R (R Z7783 u30 30) u94 94),Z894⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5135 u60 60) u78 78),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨Z2479,(R (R Z5651 u60 60) u63 63),Z2479,Z2479⟩⟩,⟨⟨Z300,Z3683,(R Z6926 u16 16),Z300⟩,⟨Z1025,Z4784,Z1025,Z1025⟩,⟨Z1879,Z5262,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z5827 u63 63),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z399,(R Z4040 u60 60),(R (R (R Z7248 u30 30) u92 92) u94 94),Z399⟩,⟨Z1156,(R Z4908 u78 78),Z1156,Z1156⟩,⟨Z2046,(R Z5394 u60 60),Z2046,Z2046⟩,⟨(R Z2838 u120 120),Z6148,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z596,Z4256,(R Z7512 u92 92),Z596⟩,⟨Z1284,(R Z5012 u32 32),Z1284,Z1284⟩,⟨(R u107 Z2236 107),(R Z5511 u32 32),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6457 u30 30) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3317,(R Z6552 u92 92),(R u65 Z30 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4378,(R (R Z7598 u30 30) u94 94),(R (R Z692 u16 16) u30 30)⟩,⟨Z1327,(R (R Z5055 u60 60) u63 63),Z1327,Z1327⟩,⟨Z2294,(R (R Z5546 u32 32) u48 48),Z2294,Z2294⟩⟩,⟨⟨Z191,Z3524,Z6802,Z191⟩,⟨Z958,Z4628,Z958,Z958⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5169 u60 60) u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5697 u63 63),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z343,Z3771,(R Z7010 u95 95),Z343⟩,⟨Z1076,(R Z4816 u32 32),Z1076,Z1076⟩,⟨Z1955,(R (R Z5304 u48 48) u60 60),Z1955,Z1955⟩,⟨(R Z2680 u120 120),(R Z5992 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z475,(R Z4102 u48 48),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),Z475⟩,⟨Z1187,Z4937,Z1187,Z1187⟩,⟨Z2086,Z5434,Z2086,Z2086⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R (R Z6592 u30 30) u94 94),(R u65 Z64 65)⟩,⟨(R Z773 u95 95),(R Z4432 u32 32),Z7669,(R Z773 u95 95)⟩,⟨Z1365,(R (R Z5085 u60 60) u78 78),Z1365,Z1365⟩,⟨(R u109 Z2319 109),Z5590,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3582,(R (R Z6851 u30 30) u94 94),(R u65 Z239 65)⟩,⟨Z986,(R (R Z4728 u60 60) u63 63),Z986,Z986⟩,⟨Z1778,(R Z5205 u60 60),Z1778,Z1778⟩,⟨(R u49 Z2526 49),(R (R Z5744 u48 48) u60 60),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z363,Z3873,(R (R Z7139 u30 30) u94 94),Z363⟩,⟨Z1107,(R Z4849 u32 32),Z1107,Z1107⟩,⟨Z1983,(R Z5335 u48 48),Z1983,Z1983⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6048,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4150 u32 32) u78 78),Z7407,(R Z510 u78 78)⟩,⟨(R u56 Z1214 56),Z4960,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2175,(R Z5463 u63 63),Z2175,Z2175⟩,⟨Z2976,Z6334,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,Z6674,(R u65 Z125 65)⟩,⟨(R Z826 u78 78),(R Z4504 u60 60),(R (R (R Z7739 u30 30) u92 92) u94 94),(R Z826 u78 78)⟩,⟨Z1427,(R (R Z5110 u48 48) u78 78),Z1427,Z1427⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5616 u32 32) u63 63),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z277,Z3641,Z6897,Z277⟩,⟨Z1003,(R Z4755 u78 78),Z1003,Z1003⟩,⟨Z1853,Z5235,Z1853,Z1853⟩,⟨Z2574,(R (R (R Z5787 u32 32) u60 60) u63 63),Z2574,Z2574⟩⟩,⟨⟨Z387,Z4002,Z7200,Z387⟩,⟨(R Z1143 u94 94),(R Z4882 u63 63),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2017,(R Z5375 u32 32),Z2017,Z2017⟩,⟨(R u56 Z2793 56),Z6090,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z559,(R Z4214 u32 32),(R (R Z7454 u30 30) u94 94),Z559⟩,⟨(R Z1251 u120 120),(R Z4990 u63 63),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u43 Z2219 43),Z5488,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 Z3033 107),Z6390,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z165,Z3488,Z6757,Z165⟩,⟨Z907,(R Z4562 u32 32),(R (R Z7789 u30 30) u94 94),Z907⟩,⟨(R Z1517 u94 94),(R Z5142 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2485 u128 128),(R Z5662 u63 63),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z310,Z3708,(R (R Z6950 u30 30) u94 94),Z310⟩,⟨Z1034,Z4791,Z1034,Z1034⟩,⟨Z1883,(R Z5268 u32 32),Z1883,Z1883⟩,⟨Z2626,(R Z5842 u63 63),Z2626,Z2626⟩⟩,⟨⟨Z405,Z4054,(R (R Z7258 u30 30) u94 94),Z405⟩,⟨Z1160,(R Z4913 u78 78),Z1160,Z1160⟩,⟨Z2050,(R Z5402 u63 63),Z2050,Z2050⟩,⟨(R u56 Z2843 56),Z6178,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z613,(R Z4329 u32 32),(R (R (R Z7531 u30 30) u94 94) u95 95),Z613⟩,⟨Z1293,(R (R Z5016 u32 32) u48 48),Z1293,Z1293⟩,⟨(R u107 Z2240 107),Z5515,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3105,Z6472,Z3105,Z3105⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37709 ok37709)
