import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s22062 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080971125838446656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 819754092120686644) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192721) (lf 1153051260133146692) (lf 62128917192721) (lf 62128917192721)) (lf 16577880243)) (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544503480342) (lf 950349690858405902) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 8120901705) (lf 16980484317)) (node (node (lf 10182836929063844724740) (lf 12080070708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1581121) (lf 8707718961494147710984) (lf 1581121) (lf 1581121)) (lf 8929278100447367282850) (lf 3375433)) (node (node (lf 1400995) (lf 983136) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 6567788577942053109796) (lf 13893197963) (lf 13893197963)) (lf 8389501029) (lf 10939924496))) (node (node (node (lf 872488965) (lf 109960827043856) (lf 872488965) (lf 872488965)) (node (lf 385065) (lf 1080963973643714614) (lf 385065) (lf 385065)) (lf 1080978823225868432) (lf 1135041812513980628)) (node (node (lf 112159649513604) (lf 954846691940007960) (lf 112159649513604) (lf 112159649513604)) (node (lf 12148088985) (lf 1044951123033391140) (lf 12148088985) (lf 12148088985)) (lf 1827037) (lf 141304358904001)) (node (node (lf 10268893319) (lf 12214599734) (lf 10268893319) (lf 10268893319)) (node (lf 125908377215173) (lf 6272640659568023879692) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3359063)) (node (node (lf 6715398561535624495238) (lf 783713200473751582) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306960662733) (lf 1153019372147982372) (lf 130306960662733) (lf 130306960662733)) (lf 69826572574799) (lf 13087653934))) (node (node (node (lf 2617319431) (lf 6715398548333900709904) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161132302352) (lf 7822347334334842257472) (lf 11216124835161132302352) (lf 11216124835161132302352)) (lf 8117540287063797563540) (lf 16577781943)) (node (node (lf 113810124955787) (lf 131951999451166) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564735) (lf 1098994318964588586) (lf 1564735) (lf 1564735)) (lf 6510321741) (lf 3408159)) (node (node (lf 972861642219094152) (lf 112163071557696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503843527) (lf 8707745985290935238668) (lf 15503843527) (lf 15503843527)) (lf 66528037642281) (lf 3178857)) (node (node (lf 15637749927) (lf 6715398561528040243240) (lf 15637749927) (lf 15637749927)) (node (lf 100948774286038799349235726) (lf 9002866883166711824422) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773485231) (lf 14228414548))) (node (node (node (lf 84122371432581) (lf 918813495263854608) (lf 84122371432581) (lf 84122371432581)) (node (lf 1387172460461588500) (lf 1135019264605683788) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 2023635) (lf 16980599019)) (node (node (lf 936828446616682632) (lf 138549740404776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 69823216672815) (lf 6051198663690790535176) (lf 69823216672815) (lf 69823216672815)) (lf 12986944728738600517712) (lf 3359031)) (node (node (lf 2080579601) (lf 116561923440716) (lf 2080579601) (lf 2080579601)) (node (lf 128106595131529) (lf 8560027921910960783380) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3539321)) (node (node (lf 352269) (lf 8855301938875533361192) (lf 352269) (lf 352269)) (node (lf 44535523155985) (lf 9003083058147849257002) (lf 44535523155985) (lf 44535523155985)) (lf 7584194641) (lf 918841536971112478)))) (node (node (node (node (lf 1335429) (lf 1135023667417153620) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 7379562419573154644020) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858316945) (lf 1153049061915164752) (lf 114912858316945) (lf 114912858316945)) (lf 68727597867093)) (node (node (lf 11476885643) (lf 819738698957897752) (lf 11476885643) (lf 11476885643)) (node (lf 16577454263) (lf 1071979316391034894) (lf 16577454263) (lf 16577454263)) (lf 14564270233) (lf 14093884496544902398014)) (node (node (lf 117110136316053) (lf 113261777895476) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 1152999579327774732) (lf 565315) (lf 565315)) (lf 7852630117) (lf 3457357)) (node (node (lf 88255274414891845003001860) (lf 138554572243056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551710789) (lf 9002758795676143108132) (lf 59928551710789) (lf 59928551710789)) (lf 139104127639757) (lf 918841536031588368))) (node (node (node (lf 4630814725) (lf 9664462864) (lf 4630814725) (lf 4630814725)) (node (lf 4362461225) (lf 864791192066850870) (lf 4362461225) (lf 4362461225)) (lf 1990867) (lf 9298262528114529304756)) (node (node (lf 25840603750407) (lf 1143997876692516888) (lf 25840603750407) (lf 25840603750407)) (node (lf 100067639099544) (lf 140748494888996) (lf 100067639099544) (lf 100067639099544)) (lf 1810587) (lf 141304291885248)) (node (node (lf 10671546503) (lf 139650191573046) (lf 10671546503) (lf 10671546503)) (node (lf 125908377182341) (lf 6567806579146423091212) (lf 125908377182341) (lf 125908377182341)) (lf 7449927719) (lf 3490135)) (node (node (lf 8486322024707295297670) (lf 819741997492781086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 9002893903664964468772) (lf 121509793800333) (lf 121509793800333)) (lf 69826438291503) (lf 13087719478))) (node (node (node (lf 9597689991) (lf 7527091316375616405520) (lf 9597689991) (lf 9597689991)) (node (lf 819754100241744018) (lf 954868680561950784) (lf 819754100241744018) (lf 819754100241744018)) (lf 778329) (lf 1693419988264583256)) (node (node (lf 7600842263877932630150) (lf 95668786282536) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 69823350956091) (lf 1071972722542493758) (lf 69823350956091) (lf 69823350956091)) (lf 8389369933) (lf 3244321)) (node (node (lf 10671579275) (lf 131954281152576) (lf 10671579275) (lf 10671579275)) (node (lf 44535120453701) (lf 1153049057351761932) (lf 44535120453701) (lf 44535120453701)) (lf 132506789404873) (lf 3244397)) (node (node (lf 128104447385737) (lf 7527082322370501181480) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967695) (lf 7010564482205951082538) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762366017710) (lf 786499))) (node (node (node (lf 92919001391241) (lf 86871619387416) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482917) (lf 9298239993616737894484) (lf 1482917) (lf 1482917)) (lf 1826967) (lf 14020088513050675347548)) (node (node (lf 3422724115) (lf 11677417518) (lf 3422724115) (lf 3422724115)) (node (lf 106115691372703) (lf 6125057697579801018376) (lf 106115691372703) (lf 106115691372703)) (lf 1990885) (lf 3522871)) (node (node (lf 6509813777) (lf 138552156323916) (lf 6509813777) (lf 6509813777)) (node (lf 8560262142083443769540) (lf 8707628896098669903892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726059) (lf 3391869)) (node (node (lf 892965) (lf 1134999473396383784) (lf 892965) (lf 892965)) (node (lf 62128917192783) (lf 8707718984583891894322) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074449) (lf 864783498371137576)))) (node (node (node (node (lf 1597575) (lf 6715299469142098378768) (lf 1597575) (lf 1597575)) (node (lf 131403384971407) (lf 7822338320538517733428) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178579145) (lf 8781713156148537688168) (lf 132505178579145) (lf 132505178579145)) (lf 68727329169461)) (node (node (lf 5167521805) (lf 7527136356769936703512) (lf 5167521805) (lf 5167521805)) (node (lf 12953510069) (lf 140751649538068) (lf 12953510069) (lf 12953510069)) (lf 1007709) (lf 141304358887615)) (node (node (lf 7822230218758660702340) (lf 12080578612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1613893) (lf 1153002877862707212) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3539279)) (node (node (lf 1026919682362613922) (lf 139654889193596) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 100344237589254090412032012) (lf 8707628904894762926116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590605) (lf 10939990040))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (node (lf 335889) (lf 139646433230906) (lf 335889) (lf 335889)) (lf 102762974726248130400632900) (lf 8523817079)) (node (node (lf 113809185431691) (lf 100066161770526) (lf 113809185431691) (lf 113809185431691)) (node (lf 11585104751532957909034) (lf 1004396186532397094) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 2056403) (lf 3547567)) (node (node (lf 1677910037) (lf 13825065018) (lf 1677910037) (lf 1677910037)) (node (lf 8412670170696942895236) (lf 8707628891700623392780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 3375457)) (node (node (lf 7046766631) (lf 819742000042917918) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 1153049058962374692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192090831) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 8855301925681393827856) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177395601554) (lf 918844281589432392) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 974871) (lf 8523849851)) (node (node (lf 1140957193) (lf 105564391079976) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956063) (lf 140753462091886) (lf 69823350956063) (lf 69823350956063)) (lf 138553297895628) (lf 3211559)) (node (node (lf 4228112399) (lf 112163608428616) (lf 4228112399) (lf 4228112399)) (node (lf 57729259986953) (lf 1153055654421626892) (lf 57729259986953) (lf 57729259986953)) (lf 128108474212521) (lf 3178869)) (node (node (lf 3959808043) (lf 819747495050919976) (lf 3959808043) (lf 3959808043)) (node (lf 8191291231262545068174) (lf 8707718980185845383210) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372022478413690945710) (lf 1335416))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16443154597) (lf 1004392885984198664) (lf 16443154597) (lf 16443154597)) (lf 9076798002143725928598) (lf 1711436585663037532)) (node (node (lf 12013723795) (lf 113261375242286) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117023) (lf 8707601867903835865096) (lf 140200686117023) (lf 140200686117023)) (lf 1990887) (lf 3522875)) (node (node (lf 6510092313) (lf 13825409102) (lf 6510092313) (lf 6510092313)) (node (lf 8560262142083443769480) (lf 1153019371074240532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846250155) (lf 3539325)) (node (node (lf 3154468903) (lf 7527091332868290822190) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 1153055656971763762) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367919587536) (lf 954870335466537012)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260774) (lf 1080962874669400116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1080978823360118984) (lf 1153052362329145452) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 139104664461525)) (node (node (lf 79174300680324) (lf 9371810764144247308312) (lf 79174300680324) (lf 79174300680324)) (node (lf 12953510041) (lf 950357388916310052) (lf 12953510041) (lf 12953510041)) (lf 679963) (lf 9445881518900173848766)) (node (node (lf 3691192343) (lf 105565330604086) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 7010501415318493364236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3424597)) (node (node (lf 1368103) (lf 756691602709479454) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 7010564478907416199204) (lf 112713566560397) (lf 112713566560397)) (lf 1135039063399416012) (lf 13087522846))) (node (node (node (lf 11074183301) (lf 711647909854298128) (lf 11074183301) (lf 11074183301)) (node (lf 925713) (lf 8855337980866691924032) (lf 925713) (lf 925713)) (lf 134704738771141) (lf 17114783987)) (node (node (lf 96217938927759) (lf 112160789856286) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980123829) (lf 950373881993625642) (lf 16980123829) (lf 16980123829)) (lf 2056347) (lf 3375385)) (node (node (lf 10268893321) (lf 983098) (lf 10268893321) (lf 10268893321)) (node (lf 98531217785703672605851654) (lf 8707664920497642422284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908841) (lf 3490145)) (node (node (lf 7046766601) (lf 8855355976573503766558) (lf 7046766601) (lf 7046766601)) (node (lf 8707854109071898083468) (lf 7010528451209908797478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192058031) (lf 13423370312))) (node (node (node (lf 79791760605864921497911300) (lf 7600959357463881646096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412501) (lf 8855392028460266979400) (lf 64324987412501) (lf 64324987412501)) (lf 1777863) (lf 8523833451)) (node (node (lf 114908697059469) (lf 116559507521576) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638576082975) (lf 6272523563778688778248) (lf 34638576082975) (lf 34638576082975)) (lf 778271) (lf 3375413)) (node (node (lf 999903581552459926) (lf 131954818023496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99135754527527676485877828) (lf 1153051256509267982) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1049465172316979368) (lf 3408249)) (node (node (lf 1053937981793255562) (lf 92365419659304) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 1153029268155433002) (lf 1712209) (lf 1712209)) (lf 62129856913489) (lf 16913031292))) (node (node (node (lf 7379454317793767399556) (lf 112160387203096) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 134702322458773) (lf 1044957718224109576) (lf 134702322458773) (lf 134702322458773)) (lf 5973385241) (lf 17249050869)) (node (node (lf 46732801122323) (lf 11677925422) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200551768223) (lf 1153012773199069192) (lf 140200551768223) (lf 140200551768223)) (lf 1925283) (lf 3195205)) (node (node (lf 319523) (lf 14228062292) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 1153049057888632852) (lf 13893214411) (lf 13893214411)) (lf 68726792478797) (lf 3441023)) (node (node (lf 4228243495) (lf 1144009971319914542) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418129) (lf 1153051259730493502) (lf 62127843418129) (lf 62127843418129)) (lf 7852679219) (lf 116561319460922))))) (node (node (node (node (node (lf 1106053) (lf 1135014321366990912) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 7527091336166825705524) (lf 7449468943) (lf 7449468943)) (node (lf 101553901283135817486237712) (lf 1153055658179723332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16846315699)) (node (node (lf 10403045515) (lf 10201530392) (lf 10403045515) (lf 10403045515)) (node (lf 12819292339) (lf 1004392886386851854) (lf 12819292339) (lf 12819292339)) (lf 8120901657) (lf 9445872513900345131228)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581247) (lf 1153051256106614792) (lf 1581247) (lf 1581247)) (lf 1876069) (lf 3408201)) (node (node (lf 1466531) (lf 16912449632) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 7010510435711887654948) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8389501005) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 112159850332176) (lf 4630585349) (lf 4630585349)) (node (lf 532527) (lf 1144014369366425654) (lf 532527) (lf 532527)) (lf 696403) (lf 1135041812513980596)) (node (node (lf 112159850864772) (lf 83570937561112) (lf 112159850864772) (lf 112159850864772)) (node (lf 12953395353) (lf 1044957720103157796) (lf 12953395353) (lf 12953395353)) (lf 1810643) (lf 141304224686273)) (node (node (lf 12282175639) (lf 131953610063926) (lf 12282175639) (lf 12282175639)) (node (lf 117111478853765) (lf 8560036924712169029644) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3408215)) (node (node (lf 8486322024707362447522) (lf 9371729702649489375262) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121510062301325) (lf 8707718976887310499876) (lf 121510062301325) (lf 121510062301325)) (lf 69826572574767) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 9371729694952907980816) (lf 4764803079) (lf 4764803079)) (node (lf 32439284441139) (lf 927847082797678656) (lf 32439284441139) (lf 32439284441139)) (lf 9003002018649834406036) (lf 1144050111280365750)) (node (node (lf 96217938911367) (lf 10604183582) (lf 96217938911367) (lf 96217938911367)) (node (lf 35738356244535) (lf 140751649718314) (lf 35738356244535) (lf 35738356244535)) (lf 8389402717) (lf 3440927)) (node (node (lf 1269787) (lf 113262583201856) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 1153029266142167052) (lf 13893165191) (lf 13893165191)) (lf 66527500509225) (lf 3211625)) (node (node (lf 128104447402121) (lf 783718698031890472) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 1153025969352065062) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773452463) (lf 14228676692))) (node (node (node (lf 92918464454789) (lf 8855355968876922372112) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482931) (lf 8855392031758801862734) (lf 1482931) (lf 1482931)) (lf 1728663) (lf 17114816755)) (node (node (lf 114358941237388) (lf 139649252048936) (lf 114358941237388) (lf 114358941237388)) (node (lf 69823216672799) (lf 7231790284410349322248) (lf 69823216672799) (lf 69823216672799)) (lf 106994141370981130044981282) (lf 3408183)) (node (node (lf 4362330137) (lf 13690994764) (lf 4362330137) (lf 4362330137)) (node (lf 128107668971721) (lf 8707601874500905631764) (lf 128107668971721) (lf 128107668971721)) (lf 16040960235) (lf 3187075)) (node (node (lf 892971) (lf 9371810772940340330536) (lf 892971) (lf 892971)) (node (lf 53331750412361) (lf 1153052357899960362) (lf 53331750412361) (lf 53331750412361)) (lf 7584161873) (lf 107212987891742)))) (node (node (node (node (lf 1597573) (lf 131954482544752) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 7527172400960118521908) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595529) (lf 8781713142954398154832) (lf 132505178595529) (lf 132505178595529)) (lf 68727597867061)) (node (node (lf 13624500363) (lf 9371765728147973521432) (lf 13624500363) (lf 13624500363)) (node (lf 12282290327) (lf 950349691261059092) (lf 12282290327) (lf 12282290327)) (lf 778333) (lf 14093884496544365527102)) (node (node (lf 117110136283269) (lf 116560312827956) (lf 117110136283269) (lf 117110136283269)) (node (lf 1614019) (lf 6051198665889813790732) (lf 1614019) (lf 1614019)) (lf 7315693637) (lf 3359055)) (node (node (lf 99517145063557) (lf 139654083887216) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162629) (lf 1153012775078117412) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091621) (lf 107212048367632))) (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (node (lf 7583686697) (lf 9371810780636921724982) (lf 7583686697) (lf 7583686697)) (lf 1728659) (lf 1135041811574325428)) (node (node (lf 43433863667727) (lf 92369580261406) (lf 43433863667727) (lf 43433863667727)) (node (lf 105565331456152) (lf 140751649669156) (lf 105565331456152) (lf 105565331456152)) (lf 2056415) (lf 141304291786944)) (node (node (lf 12282224791) (lf 12885426234) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172896167502018) (lf 7010528436916257636364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463) (lf 3359067)) (node (node (lf 1384489) (lf 7379517371482252951582) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1153029267752779812) (lf 130305886822541) (lf 130305886822541)) (lf 69826438094895) (lf 1335354))) (node (node (node (lf 11208302727) (lf 9371765723749927010320) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177462849698) (lf 1080969471202164800) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 729159) (lf 13872496543863466164312)) (node (node (lf 7600842271574514024582) (lf 98967321215016) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35738356211759) (lf 140750642372676) (lf 35738356211759) (lf 35738356211759)) (lf 14832804045) (lf 3260709)) (node (node (lf 86871821664394) (lf 12885884992) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729259987013) (lf 9003074034455920082956) (lf 57729259987013) (lf 57729259987013)) (lf 128108608430249) (lf 3211631)) (node (node (lf 15637749897) (lf 810740298346299432) (lf 15637749897) (lf 15637749897)) (node (lf 113813078204559) (lf 8707664936990316838954) (lf 113813078204559) (lf 113813078204559)) (lf 8855513644349823500462) (lf 1597536))) (node (node (node (lf 110511187435657) (lf 92369177608216) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482901) (lf 1135039055815114848) (lf 1482901) (lf 1482901)) (lf 2023623) (lf 1711436586065756268)) (node (node (lf 10134659219) (lf 105564793733166) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117047) (lf 6567779555349635563528) (lf 140200686117047) (lf 140200686117047)) (lf 1876163) (lf 3359035)) (node (node (lf 6510092319) (lf 139651667968076) (lf 6510092319) (lf 6510092319)) (node (lf 7969930299079227113608) (lf 1153014973027663892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846282987) (lf 3416479)) (node (node (lf 892941) (lf 810743594331045934) (lf 892941) (lf 892941)) (node (lf 53331750412305) (lf 1153025970157371442) (lf 53331750412305) (lf 53331750412305)) (lf 132507057856721) (lf 954858789453594670)))) (node (node (node (node (lf 1204363) (lf 86871082516496) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 9298077846437966217268) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724066449) (lf 1153051262549065832) (lf 114912724066449) (lf 114912724066449)) (lf 112434676543674628493180980)) (node (node (lf 5167489029) (lf 7822284261949826400280) (lf 5167489029) (lf 5167489029)) (node (lf 12282405033) (lf 950350791846445092) (lf 12282405033) (lf 12282405033)) (lf 761883) (lf 9445881521099734106334)) (node (node (lf 954862087049461892) (lf 138550545711156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 46734412161093) (lf 6125057699778824273932) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3211601)) (node (node (lf 1026913085091496068) (lf 6420223629252828135454) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947084) (lf 8781415881189735350308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298240007368016167116) (lf 10201096216))) (node (node (node (lf 10000375941) (lf 6198817656675055681552) (lf 10000375941) (lf 10000375941)) (node (lf 925737) (lf 7527172407557188288576) (lf 925737) (lf 925737)) (lf 102762089264516544363790356) (lf 8121147495)) (node (node (lf 87420906365063) (lf 10603675678) (lf 87420906365063) (lf 87420906365063)) (node (lf 11585104751532957909018) (lf 1044957720237375526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1728667) (lf 3178761)) (node (node (lf 1677893641) (lf 14227767354) (lf 1677893641) (lf 1677893641)) (node (lf 8412670172895966150788) (lf 9002776796880513089548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911015) (lf 3408225)) (node (node (lf 57727112241161) (lf 9371765731446508404766) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 9003074047650059616292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192090799) (lf 12885450816))) (node (node (node (lf 7305658333200028598407) (lf 864770301345923088) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 8855355999663247949896) (lf 1482805) (lf 1482805)) (lf 103367511432038938879508502) (lf 8389615723)) (node (node (lf 139277) (lf 109962437656616) (lf 139277) (lf 139277)) (node (lf 34638576148527) (lf 140753864646772) (lf 34638576148527) (lf 34638576148527)) (lf 794719) (lf 3326247)) (node (node (lf 86441664369572064459407374) (lf 113263120072776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874309) (lf 6272631653468280750094) (lf 57729796874309) (lf 57729796874309)) (lf 132506789159081) (lf 3277173)) (node (node (lf 7181131819) (lf 819747497601056808) (lf 7181131819) (lf 7181131819)) (node (lf 8781650092566125297806) (lf 9002866885365735079978) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1974385) (lf 983107))) (node (node (node (lf 7379454313395251101828) (lf 10201022488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443154581) (lf 1004393985495842824) (lf 16443154581) (lf 16443154581)) (lf 6510288981) (lf 139105067245805)) (node (node (lf 12013756563) (lf 116559910174766) (lf 12013756563) (lf 12013756563)) (node (lf 105015642808479) (lf 9002749773083725561864) (lf 105015642808479) (lf 105015642808479)) (lf 1892547) (lf 3350935)) (node (node (lf 6510092305) (lf 139651802185806) (lf 6510092305) (lf 6510092305)) (node (lf 8560262142083443753096) (lf 8560145015501272629268) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15772246187) (lf 3359103)) (node (node (lf 4228243499) (lf 7600878309163263246382) (lf 4228243499) (lf 4228243499)) (node (lf 44535388905489) (lf 9003056047545201262654) (lf 44535388905489) (lf 44535388905489)) (lf 1153054011731837136) (lf 107214464286772)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (node (lf 1071952929991475342) (lf 9298239976024551850036) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 941365585509941392) (lf 1153055660864077932) (lf 941365585509941392) (lf 941365585509941392)) (lf 139104664461493)) (node (node (lf 918813498284261508) (lf 8855355973274968883224) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282306713) (lf 1004400584444756004) (lf 12282306713) (lf 12282306713)) (lf 1007691) (lf 9408965512754617893054)) (node (node (lf 3691241495) (lf 109963377180726) (lf 3691241495) (lf 3691241495)) (node (lf 117111747322053) (lf 8707601870102859120652) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3473749)) (node (node (lf 30239724216359) (lf 756691605259616286) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871693) (lf 7231925407792333471780) (lf 130305886871693) (lf 130305886871693)) (lf 1135037413930598604) (lf 11275624488))) (node (node (node (lf 13221666949) (lf 9371657637358869921808) (lf 13221666949) (lf 13221666949)) (node (lf 7583834153) (lf 900825486644019264) (lf 7583834153) (lf 7583834153)) (lf 121510330671253) (lf 16577880247)) (node (node (lf 113810124972175) (lf 113260301500446) (lf 113810124972175) (lf 113810124972175)) (node (lf 1573044) (lf 1044951123436044330) (lf 1573044) (lf 1573044)) (lf 9224371956932425629850) (lf 3490073)) (node (node (lf 10268876937) (lf 16912449594) (lf 10268876937) (lf 10268876937)) (node (lf 13893181639) (lf 1153019370537369612) (lf 13893181639) (lf 13893181639)) (lf 66527500755017) (lf 3514795)) (node (node (lf 11342766245) (lf 927828391100006430) (lf 11342766245) (lf 11342766245)) (node (lf 61028331806791) (lf 8707628905994274553894) (lf 61028331806791) (lf 61028331806791)) (lf 140203907735759) (lf 13691805772))) (node (node (node (lf 84122371432583) (lf 900799096754339856) (lf 84122371432583) (lf 84122371432583)) (node (lf 64324987297813) (lf 1080973869248675912) (lf 64324987297813) (lf 64324987297813)) (lf 2023641) (lf 8523833403)) (node (node (lf 114908697059465) (lf 11275075624) (lf 114908697059465) (lf 114908697059465)) (node (lf 69823216705583) (lf 8559919828922833928200) (lf 69823216705583) (lf 69823216705583)) (lf 1827023) (lf 3391797)) (node (node (lf 999903581552459918) (lf 13422755912) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 99135164195684672269221896) (lf 6125057704176870785044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1080992019110232232) (lf 3424633)) (node (node (lf 128654337392778) (lf 1144006672785031208) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523156041) (lf 8707908131370195288106) (lf 44535523156041) (lf 44535523156041)) (lf 7584211049) (lf 17046986878))) (node (node (node (lf 9597722763) (lf 113259898847256) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 950352989259120652) (lf 1499191) (lf 1499191)) (lf 6510288969) (lf 17249050861)) (node (node (lf 46730922074117) (lf 138550143057966) (lf 46730922074117) (lf 46730922074117)) (node (lf 864796144030826654) (lf 8707628889501600137224) (lf 864796144030826654) (lf 864796144030826654)) (lf 1990851) (lf 3227973)) (node (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 1153051256911921172) (lf 15772262603) (lf 15772262603)) (lf 68727060930637) (lf 3473791)) (node (node (lf 3154436111) (lf 7379562416274619760686) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 9003083069142965534782) (lf 62128917192777) (lf 62128917192777)) (lf 16577896691) (lf 13087211578))))) (node (node (node (node (node (lf 1138821) (lf 112163273244748) (lf 1138821) (lf 1138821)) (node (lf 34637770743847) (lf 8855256909476329340980) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858317001) (lf 8707908152260916215888) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056519836713138)) (node (node (lf 11476787339) (lf 138548666662936) (lf 11476787339) (lf 11476787339)) (node (lf 12282388647) (lf 1004396184921784334) (lf 12282388647) (lf 12282388647)) (lf 14564368585) (lf 2089087)) (node (node (lf 117108257235091) (lf 109963242962996) (lf 117108257235091) (lf 117108257235091)) (node (lf 17248559295) (lf 1153055654153191432) (lf 17248559295) (lf 17248559295)) (lf 7852597349) (lf 3424585)) (node (node (lf 3557105701) (lf 17046683744) (lf 3557105701) (lf 3557105701)) (node (lf 1679437) (lf 8560036937906308562980) (lf 1679437) (lf 1679437)) (lf 110016824881924623630630988) (lf 878288798419763216))) (node (node (node (lf 2483134469) (lf 113259361976336) (lf 2483134469) (lf 2483134469)) (node (lf 385041) (lf 7822284278442500816950) (lf 385041) (lf 385041)) (lf 1745107) (lf 1135041812513849524)) (node (node (lf 1171471) (lf 9298239960631389061144) (lf 1171471) (lf 1171471)) (node (lf 105565331554472) (lf 1098994318561935396) (lf 105565331554472) (lf 105565331554472)) (lf 1810635) (lf 141304291885296)) (node (node (lf 10671546515) (lf 12214796342) (lf 10671546515) (lf 10671546515)) (node (lf 125908377247941) (lf 8707610877302113878028) (lf 125908377247941) (lf 125908377247941)) (lf 7047274567) (lf 3424599)) (node (node (lf 8486285992611741450374) (lf 7527082316872943042590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 9002866882067200196644) (lf 130306155323533) (lf 130306155323533)) (lf 62129856700463) (lf 13087703092))) (node (node (node (lf 2617368583) (lf 6715425569931664982032) (lf 2617368583) (lf 2617368583)) (node (lf 63225878470707) (lf 8855365002464456196160) (lf 63225878470707) (lf 63225878470707)) (lf 9002984002601856041108) (lf 13872496543863466164312)) (node (node (lf 113810124955783) (lf 138549069316126) (lf 113810124955783) (lf 113810124955783)) (node (lf 35738356244527) (lf 140752455024682) (lf 35738356244527) (lf 35738356244527)) (lf 6241820749) (lf 3490079)) (node (node (lf 3959676955) (lf 116561118134336) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 1153035863212032012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 108807751488355205487820840) (lf 3309929)) (node (node (lf 11342749833) (lf 9371729708147047514152) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929432590) (lf 1153051258119880742) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773255855) (lf 786467))) (node (node (node (lf 110510650499205) (lf 8855364976076177129488) (lf 110510650499205) (lf 110510650499205)) (node (lf 12148170917) (lf 116556286394452) (lf 12148170917) (lf 12148170917)) (lf 1827015) (lf 17114816747)) (node (node (lf 114358941237384) (lf 98967723868206) (lf 114358941237384) (lf 114358941237384)) (node (lf 69823216607263) (lf 8707529810309797806088) (lf 69823216607263) (lf 69823216607263)) (lf 1892581) (lf 3424567)) (node (node (lf 6509813785) (lf 131955086458956) (lf 6509813785) (lf 6509813785)) (node (lf 128107132035209) (lf 1153011674492731412) (lf 128107132035209) (lf 128107132035209)) (lf 16846266603) (lf 3219847)) (node (node (lf 7315218469) (lf 7822320299542938452008) (lf 7315218469) (lf 7315218469)) (node (lf 62127843434569) (lf 1153055656434892842) (lf 62127843434569) (lf 62127843434569)) (lf 132507192107241) (lf 1134996726899245086)))) (node (node (node (node (lf 1138823) (lf 138551552344184) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 8855337974269622157364) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858284177) (lf 1153051260938453072) (lf 114912858284177) (lf 114912858284177)) (lf 66528306044981)) (node (node (lf 7453250302387237781643) (lf 1143997876692008984) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577388711) (lf 1004392886789505044) (lf 16577388711) (lf 16577388711)) (lf 761939) (lf 14093884494345342271550)) (node (node (lf 810731505810817156) (lf 12080382004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630403) (lf 6272559594774731063308) (lf 1630403) (lf 1630403)) (lf 7852564517) (lf 3440975)) (node (node (lf 125906229469349) (lf 16912449656) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551661581) (lf 6567806592340562624548) (lf 59928551661581) (lf 59928551661581)) (lf 132507057823949) (lf 1135014318145765392))) (node (node (node (lf 10000343173) (lf 9664659472) (lf 10000343173) (lf 10000343173)) (node (lf 7583834159) (lf 1144014369366736950) (lf 7583834159) (lf 7583834159)) (lf 1744981) (lf 2023543)) (node (node (lf 87420906365067) (lf 95668115193886) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638576115755) (lf 140752454975524) (lf 34638576115755) (lf 34638576115755)) (lf 1826971) (lf 141304157569216)) (node (node (lf 12282159239) (lf 13422362682) (lf 12282159239) (lf 12282159239)) (node (lf 7822338331541218279556) (lf 7231889365801174908940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375) (lf 3391835)) (node (node (lf 2751782949) (lf 7527091324072197799966) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 1153035864822644772) (lf 130306960629901) (lf 130306960629901)) (lf 110620845065368920025317422) (lf 1597498))) (node (node (node (lf 11208351879) (lf 7379562399781945344016) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 1144019866925072448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 974937) (lf 1693419988264484952)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (node (lf 69823350956087) (lf 140751649931332) (lf 69823350956087) (lf 69823350956087)) (lf 16980353237) (lf 3326245)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1153051256375050252) (lf 40136939708425) (lf 40136939708425)) (lf 132506789388489) (lf 3285391)) (node (node (lf 1044928033423917192) (lf 8855247895680004816936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532717199) (lf 9002812842170206535722) (lf 131405532717199) (lf 131405532717199)) (lf 9372026984762365821102) (lf 16107462768))) (node (node (node (lf 110512261177481) (lf 95667712540696) (lf 110512261177481) (lf 110512261177481)) (node (lf 2007221) (lf 1135039055815180400) (lf 2007221) (lf 2007221)) (lf 1630359) (lf 1711436586065756252)) (node (node (lf 10403094675) (lf 109962840309806) (lf 10403094675) (lf 10403094675)) (node (lf 106115691307167) (lf 7231862342004387381256) (lf 106115691307167) (lf 106115691307167)) (lf 1876131) (lf 3391803)) (node (node (lf 4362280977) (lf 116562057658446) (lf 4362280977) (lf 4362280977)) (node (lf 8560226109437932765320) (lf 7010564470111323176980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943819) (lf 3441021)) (node (node (lf 7315169293) (lf 7084360467899201519662) (lf 7315169293) (lf 7315169293)) (node (lf 62127843434513) (lf 1153049059901898802) (lf 62127843434513) (lf 62127843434513)) (lf 141303419347153) (lf 819754091852234787)))) (node (node (node (node (lf 1335435) (lf 92368640737296) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 8855392017465150701620) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579089) (lf 1153052362060709992) (lf 132505178579089) (lf 132505178579089)) (lf 139104664576213)) (node (node (lf 112709673787531) (lf 864774699392434200) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282405017) (lf 1004393987374891044) (lf 12282405017) (lf 12282405017)) (lf 680011) (lf 9445881521099733975230)) (node (node (lf 954862087250813060) (lf 139650057355316) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97926681079912863791333380) (lf 6272631652368769122316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3375445)) (node (node (lf 8412526037914533249156) (lf 6641584558137745408030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323595) (lf 9002776810074652622884) (lf 130306155323595) (lf 130306155323595)) (lf 1135039063399416036) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 6420178585559972954128) (lf 11074117765) (lf 11074117765)) (node (lf 532497) (lf 7600959383852160712768) (lf 532497) (lf 532497)) (lf 102762974726248130400632852) (lf 8121147447)) (node (node (lf 96216999387271) (lf 105563719991326) (lf 96216999387271) (lf 96216999387271)) (node (lf 11585104751532957843482) (lf 950357389318963242) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2056395) (lf 3293449)) (node (node (lf 10330573011789929414664) (lf 786490) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 1153014972490792972) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 3440993)) (node (node (lf 2751766537) (lf 86867861520414) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132620) (lf 1153051257985663012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203907735783) (lf 13087801408))) (node (node (node (lf 1122313) (lf 9298023783451228373008) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 7822347338732888768584) (lf 29140480991253) (lf 29140480991253)) (lf 1777875) (lf 8389615675)) (node (node (lf 139273) (lf 112161460944936) (lf 139273) (lf 139273)) (node (lf 34638576148511) (lf 5239505895649074839560) (lf 34638576148511) (lf 34638576148511)) (lf 778319) (lf 3178801)) (node (node (lf 87421577519247) (lf 116561655005256) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259970569) (lf 1153011674090078222) (lf 57729259970569) (lf 57729259970569)) (lf 1080992019110461640) (lf 3252619)) (node (node (lf 95668988559498) (lf 9371765736944066543656) (lf 95668988559498) (lf 95668988559498)) (node (lf 8781650092566125265038) (lf 1153025969620500522) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946281) (lf 1597560))) (node (node (node (lf 7379454317793297612932) (lf 105563317338136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12148056213) (lf 950352988990685192) (lf 12148056213) (lf 12148056213)) (lf 5973385289) (lf 16980599029)) (node (node (lf 7748434236364146507923) (lf 11677728814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833775) (lf 1153011673687425032) (lf 140200551833775) (lf 140200551833775)) (lf 1990891) (lf 3547567)) (node (node (lf 1297071879068254224) (lf 14227865684) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1663051) (lf 1153025968144105492) (lf 1663051) (lf 1663051)) (lf 9224444023324234301610) (lf 3383707)) (node (node (lf 3154468879) (lf 9371765740242601426990) (lf 3154468879) (lf 3154468879)) (node (lf 62128917192781) (lf 1153049060707205182) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011731804368) (lf 1135014320561684532)))) (node (node (node (node (lf 7158066364012550996100) (lf 9664151568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 864791188308705334) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1080978823360118928) (lf 139104664330421)) (node (node (lf 918813498284261508) (lf 9298077831044803428376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953493673) (lf 950363985986175012) (lf 12953493673) (lf 12953493673)) (lf 1007643) (lf 141304359002353)) (node (node (lf 10268893331) (lf 112162400469046) (lf 10268893331) (lf 10268893331)) (node (lf 125907840344261) (lf 9002749775282748817420) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3490133)) (node (node (lf 88859811084653856798556166) (lf 9371702681051725103134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 8560090981101837107236) (lf 130306155323589) (lf 130306155323589)) (lf 1135039063399366860) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 6641584550441164013584) (lf 13221798021) (lf 13221798021)) (node (lf 7583637521) (lf 9298059838636526469184) (lf 7583637521) (lf 7583637521)) (lf 134704470204565) (lf 17114783975)) (node (node (lf 113811198713999) (lf 116558836432926) (lf 113811198713999) (lf 113811198713999)) (node (lf 2064576) (lf 1062965521945559082) (lf 2064576) (lf 2064576)) (lf 1810525) (lf 3522841)) (node (node (lf 14563877013) (lf 17046683706) (lf 14563877013) (lf 14563877013)) (node (lf 15503794375) (lf 8707718963693170966540) (lf 15503794375) (lf 15503794375)) (lf 66527500738633) (lf 3162467)) (node (node (lf 92919941079177) (lf 1144001175227203614) (lf 92919941079177) (lf 92919941079177)) (node (lf 43435743043599) (lf 1153014974235623462) (lf 43435743043599) (lf 43435743043599)) (lf 140203907735727) (lf 13825761358))) (node (node (node (lf 92918464454791) (lf 8855337954478412857360) (lf 92918464454791) (lf 92918464454791)) (node (lf 1387172460461703204) (lf 8855365009061525962828) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1777815) (lf 17114833147)) (node (node (lf 114908697043081) (lf 131952670539816) (lf 114908697043081) (lf 114908697043081)) (node (lf 69823216705567) (lf 8707493781512778776584) (lf 69823216705567) (lf 69823216705567)) (lf 2089183) (lf 3506485)) (node (node (lf 999903581552427150) (lf 138551887888456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128107132035271) (lf 6272631656766815633428) (lf 128107132035271) (lf 128107132035271)) (lf 1080992018976014504) (lf 3449251)) (node (node (lf 1053937981793255562) (lf 7379562412976084877352) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412365) (lf 9003074050948594499626) (lf 53331750412365) (lf 53331750412365)) (lf 7584211025) (lf 17047249022))) (node (node (node (lf 10403029131) (lf 116558433779736) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 140751649472524) (lf 34638307680295) (lf 34638307680295)) (lf 8120967257) (lf 16980549869)) (node (node (lf 46732801155093) (lf 139649654702126) (lf 46732801155093) (lf 46732801155093)) (node (lf 1144019871287656622) (lf 7231925392399170682888) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1990819) (lf 3162439)) (node (node (lf 1351843) (lf 139652204838996) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 1153052356423565332) (lf 13758980235) (lf 13758980235)) (lf 8389533805) (lf 3506559)) (node (node (lf 7449468967) (lf 7822284274044454305838) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 1153052359242137662) (lf 53331750363153) (lf 53331750363153)) (lf 16846332147) (lf 900827140743299136))))) (node (node (node (node (node (lf 1204357) (lf 116561319755860) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 9371765743541136310324) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178595533) (lf 8781695128555888640080) (lf 132505178595533) (lf 132505178595533)) (lf 2007157)) (node (node (lf 13624270987) (lf 139648178307096) (lf 13624270987) (lf 13624270987)) (node (lf 12819292327) (lf 950363984509779982) (lf 12819292327) (lf 12819292327)) (lf 14564368537) (lf 14093884496544902529118)) (node (node (lf 117108257235077) (lf 112162266251316) (lf 117108257235077) (lf 117108257235077)) (node (lf 2105537) (lf 6051171644292049518604) (lf 2105537) (lf 2105537)) (lf 7047258181) (lf 3391821)) (node (node (lf 6778429477) (lf 16107110512) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921925) (lf 8707610890496253411364) (lf 44535388921925) (lf 44535388921925)) (lf 139104396091627) (lf 878307490117713936))) (node (node (node (lf 4630683653) (lf 116557896908816) (lf 4630683653) (lf 4630683653)) (node (lf 925743) (lf 864791190456238134) (lf 925743) (lf 925743)) (lf 1728707) (lf 1103514964915290292)) (node (node (lf 25840603750411) (lf 9372026936926361485336) (lf 25840603750411) (lf 25840603750411)) (node (lf 105565331554456) (lf 1099000915631702052) (lf 105565331554456) (lf 105565331554456)) (lf 2056413) (lf 1157564759124345024)) (node (node (lf 12282159251) (lf 138550679928886) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289221) (lf 1153012773467504652) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3473751)) (node (node (lf 8486322021408760414342) (lf 8855247890182446678046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960629957) (lf 1153025969217847332) (lf 130306960629957) (lf 130306960629957)) (lf 69826438324303) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 7527082309176361648144) (lf 4765048839) (lf 4765048839)) (node (lf 133602945163411) (lf 927847084408291392) (lf 133602945163411) (lf 133602945163411)) (lf 9003002017000365523092) (lf 1693419988264583272)) (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (node (lf 35738356244511) (lf 140749434413106) (lf 35738356244511) (lf 35738356244511)) (lf 8389369941) (lf 3522847)) (node (node (lf 10671579283) (lf 12885688384) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 8707908114877520871436) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3342697)) (node (node (lf 15637749925) (lf 7379508369780556333096) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300559) (lf 1153055656166457382) (lf 114912858300559) (lf 114912858300559)) (lf 9372026984762366017742) (lf 1335392))) (node (node (node (lf 110511187370117) (lf 1080943082923098128) (lf 110511187370117) (lf 110511187370117)) (node (lf 12148170917) (lf 1080980466855444564) (lf 12148170917) (lf 12148170917)) (lf 2023647) (lf 2072701)) (node (node (lf 114358941221000) (lf 100067235512366) (lf 114358941221000) (lf 114358941221000)) (node (lf 106115691372719) (lf 9002677715489687502856) (lf 106115691372719) (lf 106115691372719)) (lf 1925349) (lf 3506487)) (node (node (lf 4362330129) (lf 13691191372) (lf 4362330129) (lf 4362330129)) (node (lf 128107668906121) (lf 6567806583544469602324) (lf 128107668906121) (lf 128107668906121)) (lf 15906726091) (lf 3375485)) (node (node (lf 303117) (lf 7822338313941447966760) (lf 303117) (lf 303117)) (node (lf 44535523123217) (lf 8560145031993947045938) (lf 44535523123217) (lf 44535523123217)) (lf 132507192107217) (lf 1135014319085289502)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (node (lf 131404458746027) (lf 7600977391653600460852) (lf 131404458746027) (lf 131404458746027)) (node (lf 132505178595473) (lf 1153055658985029712) (lf 132505178595473) (lf 132505178595473)) (lf 66528305913909)) (node (node (lf 1155085) (lf 7379562404179991855128) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 950352989795991572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 761931) (lf 115457101795695841518534718)) (node (node (lf 954862087250813074) (lf 131953475846196) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1663171) (lf 8707529812508821061644) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3457359)) (node (node (lf 810740302977712260) (lf 17046683768) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344827939109294114947140) (lf 7010528450110397169700) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104396091597) (lf 10200834072))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (node (lf 532521) (lf 105561169854522) (lf 532521) (lf 532521)) (lf 64327135043605) (lf 8121147507)) (node (node (lf 96216999387275) (lf 98966650126366) (lf 96216999387275) (lf 96216999387275)) (node (lf 11584834533905444192282) (lf 950352991003951142) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1728715) (lf 3326211)) (node (node (lf 1253401) (lf 13690830906) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 8560054939110678544396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863) (lf 3318163)) (node (node (lf 2751782921) (lf 7600878300367170224158) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132676) (lf 9003056033251550101540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735787) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 7527136352371890192400) (lf 11208417415) (lf 11208417415)) (node (lf 1089970077883973778) (lf 7600977402648716738632) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 974919) (lf 1693419988130267224)) (node (node (lf 139279) (lf 11274764328) (lf 139279) (lf 139279)) (node (lf 69823350956079) (lf 140753059438696) (lf 69823350956079) (lf 69823350956079)) (lf 16980353229) (lf 3162407)) (node (node (lf 2080563215) (lf 139650862661696) (lf 2080563215) (lf 2080563215)) (node (lf 57729796874311) (lf 1153052355886694412) (lf 57729796874311) (lf 57729796874311)) (lf 132506789388457) (lf 3482023)) (node (node (lf 1400875) (lf 9297969753449839362088) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1153019372550635562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762097385646) (lf 16107724912))) (node (node (node (lf 6198790635083801870468) (lf 98966247473176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12148056213) (lf 950349690455752712) (lf 12148056213) (lf 12148056213)) (lf 2023575) (lf 1711436586065690716)) (node (node (lf 12013707411) (lf 112161863598126) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117039) (lf 8560027915313891016712) (lf 140200686117039) (lf 140200686117039)) (lf 1925351) (lf 3506491)) (node (node (lf 6509764625) (lf 13825212494) (lf 6509764625) (lf 6509764625)) (node (lf 8560262138234951729288) (lf 9002812830075578630164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943787) (lf 3506557)) (node (node (lf 1433647) (lf 819750793585803310) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1153051258925187122) (lf 53331750395977) (lf 53331750395977)) (lf 1153054011731837160) (lf 819754092724666420)))) (node (node (node (node (lf 1597579) (lf 95667175669776) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 9298113875234985246772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178546321) (lf 1153055660595642472) (lf 132505178546321) (lf 132505178546321)) (lf 139104664576181)) (node (node (lf 112709673787525) (lf 9298023787849274884120) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953510057) (lf 950352990869733412) (lf 12953510057) (lf 12953510057)) (lf 1007699) (lf 9445881521099197104318)) (node (node (lf 2080579607) (lf 12214288438) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115941660810297348) (lf 6567779557548658819084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3391829)) (node (node (lf 1026919682161262724) (lf 6715371534432717832222) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886871749) (lf 1153014974101405732) (lf 130305886871749) (lf 130305886871749)) (lf 1080994218402152652) (lf 10940039198))) (node (node (node (lf 13221601413) (lf 6715326490739862650896) (lf 13221601413) (lf 13221601413)) (node (lf 925761) (lf 7822320312737077985344) (lf 925761) (lf 925761)) (lf 102762974708232082422267924) (lf 8523800631)) (node (node (lf 113809185431687) (lf 109961766567966) (lf 113809185431687) (lf 113809185431687)) (node (lf 11585104749883086422042) (lf 950367284923760682) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1663131) (lf 3227925)) (node (node (lf 10268893333) (lf 16107044922) (lf 10268893333) (lf 10268893333)) (node (lf 5302198343) (lf 7010564465713276665868) (lf 5302198343) (lf 5302198343)) (lf 15503777959) (lf 3473761)) (node (node (lf 7046766629) (lf 1144001175226892318) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 1153055656032239652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192058063) (lf 13423108168))) (node (node (node (lf 40134926082057) (lf 7527172381168909221904) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 8855365006862502707272) (lf 64324987412517) (lf 64324987412517)) (lf 1827033) (lf 8523833459)) (node (node (lf 79724190736521) (lf 113260972589096) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823216705591) (lf 6124949611188743929864) (lf 69823216705591) (lf 69823216705591)) (lf 1040479) (lf 3244337)) (node (node (lf 999886538786652302) (lf 13422559304) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874249) (lf 1153014972625010702) (lf 57729796874249) (lf 57729796874249)) (lf 1080992019110461608) (lf 3375481)) (node (node (lf 128654538793122) (lf 864783491727310888) (lf 128654538793122) (lf 128654538793122)) (node (lf 8781650092016033906830) (lf 8707746001783609655338) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211053) (lf 16912769148))) (node (node (node (lf 7379454317793767399558) (lf 109961363914776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16443154597) (lf 1044951121154342920) (lf 16443154597) (lf 16443154597)) (lf 8120901717) (lf 16980599021)) (node (node (lf 1220629) (lf 131953073193006) (lf 1220629) (lf 1220629)) (node (lf 140200551833759) (lf 8560036922513145774088) (lf 140200551833759) (lf 140200551833759)) (lf 1925315) (lf 3178821)) (node (node (lf 303139) (lf 131955623329876) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 8707745989688981749780) (lf 5302231115) (lf 5302231115)) (lf 1941613) (lf 3408255)) (node (node (lf 7449468971) (lf 927837185984905262) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 9003074061943710777406) (lf 53331750395921) (lf 53331750395921)) (lf 1153054011597586640) (lf 109964249595962)))) (node (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 100062001053750) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1080978823360086160) (lf 134705544077493)) (node (node (lf 112159850864778) (lf 954846690329395224) (lf 112159850864778) (lf 112159850864778)) (node (lf 12953493657) (lf 1004407181514620964) (lf 12953493657) (lf 12953493657)) (lf 104576584825608356753915930) (lf 141304359002305)) (node (node (lf 10671562903) (lf 116560447045686) (lf 10671562903) (lf 10671562903)) (node (lf 112713432342661) (lf 1153011673955860492) (lf 112713432342661) (lf 112713432342661)) (lf 16443547813) (lf 3539285)) (node (node (lf 127005875364007) (lf 6715398556030482104350) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 8707664933691781955620) (lf 114912724033677) (lf 114912724033677)) (lf 1957999) (lf 11678277678))) (node (node (node (lf 7231862348606289805445) (lf 6715371526736136437776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834129) (lf 9371846814931498893376) (lf 7583834129) (lf 7583834129)) (lf 9003002018649834406084) (lf 17114783927)) (node (node (lf 96217938911371) (lf 10603986974) (lf 96217938911371) (lf 96217938911371)) (node (lf 2064564) (lf 1071979318270083114) (lf 2064564) (lf 2064564)) (lf 6510321749) (lf 3359007)) (node (node (lf 14563877001) (lf 109964048269376) (lf 14563877001) (lf 14563877001)) (node (lf 13490512007) (lf 1153025967607234572) (lf 13490512007) (lf 13490512007)) (lf 66528037642313) (lf 3195235)) (node (node (lf 11342766217) (lf 6641611585233067819048) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465414) (lf 7010564480006927826982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507191861423) (lf 13826023502))) (node (node (node (lf 110511187370119) (lf 7600977371862391160848) (lf 110511187370119) (lf 110511187370119)) (node (lf 1387172460461703188) (lf 1080976068271931468) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1728711) (lf 16980599027)) (node (node (lf 79724123619464) (lf 11275272232) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638307647519) (lf 1152998479547695112) (lf 34638307647519) (lf 34638307647519)) (lf 1826975) (lf 3522869)) (node (node (lf 8191210140077751713934) (lf 139651399532616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 7231862348601457147924) (lf 128107132035269) (lf 128107132035269)) (lf 1925227) (lf 3506553)) (node (node (lf 352293) (lf 864783493874843688) (lf 352293) (lf 352293)) (node (lf 62127843434573) (lf 1153051258388316202) (lf 62127843434573) (lf 62127843434573)) (lf 7584194665) (lf 878307491057238046))) (node (node (node (lf 11476770955) (lf 10201333784) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503578646) (lf 140752454778892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510288921) (lf 16980549853)) (node (node (lf 46732801122309) (lf 100067638165556) (lf 46732801122309) (lf 46732801122309)) (node (lf 1144019871287591070) (lf 8707664918298619166728) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1597603) (lf 3342663)) (node (node (lf 1368227) (lf 16107044960) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 1153055654958497812) (lf 15772278987) (lf 15772278987)) (lf 7584194637) (lf 3539327)) (node (node (lf 4228243471) (lf 864786792409727022) (lf 4228243471) (lf 4228243471)) (node (lf 62127843385361) (lf 1153055657777070142) (lf 62127843385361) (lf 62127843385361)) (lf 16443662515) (lf 1080969474624847936))))))
set_option maxRecDepth 524288 in
private def p22062 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcba1e8c4db07a10d16186834483af06040eb41db8302076a0ecc18103b10f4e26d83d2879f136c1e743d589b60f521ebc4db07ad1a6e26e869a8d271374349469789ba1a5a128c18304a109360c1824c8493060c124424b8306092a0aec4df02b9055e26f815682b3137c0ac469589ba1a5234cc4dd0d3133461758cd0992b18e464a48598302216269cc11d0281057e26f815e9a6f0fd42bd8c0c9a6b0cec206837082b7137c0ad4d33997a1922698c4c30ca218c468e4d2f82320a0266fc4250c32337a696c6190c2a321a695c587197131fe26d833b08e11d2626f8c7e8df71d2437d4d298e060d62693cccd0c95349605680b30039348e1b6836b0a2214bc2ab4d21882e01ac0a0846d06e1347623e8d1c9a3f18d43244d1d99aa19b268dc7590c89327e0be8c9e9a33198432f85009a2f10241d74d158a8218c432647058eba1c12689c58b0b0e1402688c41719dd343e08f806b0281343632e82f919cd342e0a08d0984d60aea683c6170c36321a682c64d0eae1dce3ba84d70ee61a22681cc6f0c9931c632d84d705ae18dc34446ed98e21bb2680c11f09be02e4072815700b601840a3837299ff13742dd86930d2e11ac31f82fb017a328a67ec6350c9932be2438cae98cf137c17b8c6699f7137c2dd80bb0d2611ac6514cf986ee0f7423e84d30a860c4c19b835907821c2c3804cf7812e0072219c423086510fe21f8c8f0642165a657c61d195d110e21284cd088533d60358cf3882e0392678c14102460a92677c48900d6039c072807b014200dc0198ced86d633ae23681408e3b1cec38e470b8eea1c2a674c2e119b9339e26e8ce6991f109464746cf884a1b3a673c69d0b7a1a5a672c4cf0b1e1a0a5e0c4bb0d0632842c7838297072efc5e082571705338e267868299c315043264cdf864210fa657c425099a32ba66ec19b0501336e2128cae99ab19243b4ccd50ed13366666864899af18542804cd58ed61d62669c6550c1619b2668c63f1967137434f8cb2999f108c3048434990312a42508c80999b30dc3ac4ccb80c2016c00e4cc98c1e1922639c63118e5331e13f8cc585661b8c661c76b0dd933063288c768dc31dd43704cbf8b8232e2627c649189e1b8265ecc7b0ead32ee19b87218eea1c842294cb98c7218f42804443890e110a65bc77b0e1f1d3c3874cb58b1e10541da4cb38cba1a52658c60b0c91309631a8c24995f04242214cad890232ae29f864c990b135c1728c84995311ec1fd84e0994f02ec6194ca5983e0072651c40f07a932862c386610d05327e28a81908d8f1bd43634c9d84fe1b963ae86e49937137417886950972056264cc6650cc6140264bc033021a004c0504c958852198c3024c93884a132c2214c91884a110a647c31b087d3236212843e8e731cec39c4c8b81de092203cc4dd05f216f434c407780ee000c03c45c38b82170c2804c898caa19b2643c5af0b6a1402642c5a30d15320e26f82e9190304ac0ac4c7f829202b40ab46e98dea1ba263ec73118f71dd43b94c7989ae18dc166868898ef135c31b82e30d1131d63b587688e2f090c12f47038e2e1dac38147198eba1c62639c4d70ca231b4344876918e31dac3bb4c35986a1da2362c73b0d8931be39c873b0ebd31b6328866c98d705240ac46cf89960c6c220453780b21b3c3b186b28a6b14dc29a847098d315bc2e44c678c7e1a52028c17f0a6e0142127c4f509f203cc1274c638302318a632c03301411aee39d86ba8acf06042b34c638ad2159a051c67d0a2e166a04fc09f000a028a1dcc5330ade0ee40d44c6187360eb425d4c5f8066043262ec3990975316e296850098b30cfc00e4c57861210bc18b4c558306093a629c48508e13146287855680a301440d34c4f8eea1d5a626c20b009a076427781a88e931d543a443a782fa0e9a36ac6d504810cce18583ab0665312e0be803904ea065a1d3c269032d0e5e1d3839709751af61348c468d631ac435e4c4986160cca3a9c05108e11d363a68752988f05f401a818e988b01340d24c438a3e05f413881909883138c36887650e7d16760be859c987f1d8c367456780fe076a2b2c5650ace12ea36ac6cf0ec61b5252ec30b007a14841974a57861600f42908330877300340ec43b3877212941d94a4f86fa0ed2088c00f067e0444244837090cb1d5437d485f82fa00f4290819290b315cc04581da8d7f17fc127459d8492092c00384e9032d16662cc84e70b390fb63ba86be87cf14ac61543e58a321a0a1f0c3e107ce0f941f883db10c90f861f083e510ba0f7c42c43e187da294c1f08a5687db0fe41f68a4e87cf0ffc1f983e714b90f9642f886307ca215a579c0410a4e0672577c5010b6e165a2aec45708aa020c04384ba8ab71574272855a95cf06c40d68aee95c32b84573825515e52b8612c825715c130c626d8c30987b30ec2e34373829200721b6c37308b20db261dc56d0ad612ea61cc733186f1dac38b4c358ed61cca1c8c377072130ce26d833b06f210141e84c3186760f522e7c379075d07762b781dc8b9b173c27785cc85ff18fc17f4c2f8112076a389c6f90eca1c4a616c215035130ae288855498531624613c5910a013096121827e9847046407e81349843120c324444988461124245843495ff05640a3810c95cb2b9412a8afe983f01f404084ba983b13e42738039032d) (ReplayFast.packedGroup 6 0x383e05c815a998b090c16a8cc51be936f631a8dbc9c1b305c09981cb1609382e08c81171161382631a86311251381e17680b902b9373e22d845d1935364e6c9864c8c97192c6e7825e9c0b12a425382f11ae6380e17886949c030bb40ae4cbb89aa32ea6ffc5bd0bdd37f61818cb29bf719542bd866e9beb046c6fa4df989ea165a6fbc383097537d616a8c249be7130c6e14df185a637be0e88bd4842308440ea4ded8b0619ba6f5c2d303a22f226f4c3770e1606226f3c553082e0db26e1c60b1b8536963058d3097fb13c431349b78072268628f8196933f26844cf82e505b626a24cfc99f05ba27ba4d0c52f05ae0b8c4d046b18b462ff2297c2df05a60b844db435188fa14ba09ac42308921c5438f8c370e421ac43ac813506a2192a6cac03b18911d8605e80e48d7332f432644498846112421b8d95026a1ae435887210ec236926cac34d06aa365244fcc7d09c114be23b8483113d0d8e262843486bb0d8c1ae84708a5b14bc296847094cb12fc21a48a1914211fc5324de5999a10d26f1c6370ee71dcc2704de18a36065a6efc0bb02ad377625f8d789bb7182c699c6510d1334cc3444dd98e7213826ebc6491bab31bc2704dd38c6218d4445477f85460a7408746e98dd21dfa6e8c4770c12131c6bc4dcf8dbe1d826e6c71d0db9372e16b8c249b9330846e3ccbd18e1371663d8c709b8733546694dc198e20b5c08c82430c6e32726dfc63518e20b5c1218c9d993a1de26decd3318e136ee19d840b06e136e62de86989b6f163c2e74db58b7a1a5a3b9c7730e610456267858f075d043e08a8007021d36ce39b83c29b631824324470988ea1c22396c0850e5936be06383d69b5b196c16d86889b5716fc6d4c40707a5369e18784ba9b4b0d2c3254da38b760f3a6b2c2db1ac91abe01a81968aa3152c2a8850080031abc0004da18ac614026cfcc91191a1a0c0838d9d8a320cba6cdc6350c9536660a480c102ad365e1a284709a4f349c218449f8caa127a6cac6451b271bfc3af47718236330431b87230ef11bc637887708bfb17f43114d9180f602626c7c33b079d30a66148d190d050e4e24d83929a57162c6954d8d86ee127a6c5c45b08de05026c4c58f082a17da196c0370659361e25b83b48eeb0cdc3ba4d29897e11cc1f783131a5102fe05f80c300391a3e026868e9b0b150c67e4d83817603922e7c4070b9d33a631b8ce88e6f1c3c39b4d8187ba1dd26bfc36b062210ca6bec3110c0e32326b0c485099a163c20886cf063635826bdc2f702b135e666c84349aef046409a4d75806e0cba65bc3bf196e1a1a6b9c46f02b135c62058d4c9adf131c07e8611086935b625a83b69ad715dc2f74d638c62358a038c0711ad3003c0864d679a3212ea6b2c5a30d15358e2d086869ac30ebc1d9837d1abf00cc04c4d5d98520dec1d745b189361a1a1bfc37f0b620f3a6a1c6310ca21c8c37f87790eda1d7c6a14d5b8ca2356631886869aaf31dc65e8c209aab108c1b8836d066a0c4437e8c370861354e009810c8e071c0c2184d518cb6353e3188688879b30ec1e683829a9b0cec1e84d4b86fa0ec22a2c5450e4e1d0a6a4c3110861351e036855301ce03941b680371a8b01ec0504d438d0e1914334859f0a7215dc2f84c39987210c26a0c67709751c6e392864c8e130c4c219838f0e121c6a651c4bf0c1e328a69fc3c3196e1a2a694c433186e348639984e09a3b13141898d29086533fe092801c99f718c4674c6510d11147628e832e8c57333421846258c5613a43124ca389c230e421a4c85824a03d2626c63f0d2930b62b781da984718246104aff807a14840cb4af38a7e193a577c65d0d252b9e69686928eeb0ddc1df476b86f20f423b2c5a305c21a321cac39509751d8e3288c848ebb00b40188440887f109421f475b8ac62bba3aac4c31a391d3e67d8cfe8223000c088474789be2bfa39fc4891a411cf631b8ce88e7711e4611472f89b6328a396c18118990ee60c083b88e5706bc57346f583662bca347c17f185906760bc819c862b0c2418a431786120c5a18cc309063110de2118436878313541e04435884610d2218c4230861138626984e08d13135c344415389b2054a345c4d70d151a1e26b8686878b135c34743c389aa0f121dfc4d5077d062626a83c282ef05dc0c446f18dea1bc236fc6f50dbd1bfe39d86fe8d6f1d5435b47278eca1c9a37cc7650df11c263a787088e471d7439147258eba1d6a383c76b0e491bce3b587068db71dac36d449f8eea127a375c7750dd51abe37986ae8e531bcc3a346b58e5e1ad2271c76309c50ce63b1833889c71cf427147278e7e138a24fc72b093d1c96396849e88a71c9c22947238e4a114a37fc72908a51bf6391845286731bf419c46af8dfe0ce2000c6af000132a62698ca89a7b004c62a4c8f890a132c6474d3b823e0562346c4d70d19308631a8c2099bf133466f4d0f8912343a673c65d19cd31ae26f8c6a9917060c6454c4582fe311235fc1830d7d07760c081dc832f05f40cb419582fa0652195c30b06550cc618583308c0b10a43024c2f830230ba07ac42b01e906460be8190832705f40c9418f82fa063a0d3c17f034d06a60bf81a883ab06040ea41a582fe06920d1c17f034506860bf81a0888f10942234441884a1102222c42508890e0e1878382865b0c2c196432f8616)) (q (ReplayFast.packedGroup 6 0x13044898907191e241429f890f0d463622182c539053a1e943d1877f115e1aec1ec88450d660c1426980e301ce02ec036890907c62412269c3d90a72134c423806d120a0fec1a7835307de243c3918acb120e0eac2fb484787b207340728449017617dc48483e9121d211603181cd006a039a3f7c29d18e224023f6c31b014d1f4e2be857f14251dfe35d82a3053a05944374741991a1d0464847458496180c30086948e8300ec086439d8a3616542cc84f5183a132c1ce8623088d1cee20b855306e11c5e32887158c9232f4343441d883e1b3c20e46dd8702007236dc4b702bd1b3e24286ce8db313bc2aa464b85da02e4703815b0c96117425486cd806600dc22046b380b21aca35dc29d12191ace69283728d1338147018cb30882324433183290c45194e06f806306e701640ae815b02520dca325c0591c0e02e4094815b01be0524031801c8c6732e434c462f815e02d400e457980c6017400e4449806a3782000c001053a1124486452580f60322224c29d00020e4c48844358d2a32fc34b43938086000414e8435122502463348091072510d62bc84bf086a1124000829d052e149439a8725184623fa292c44902de059423f8001053a138465483d907ea0fa42928909120a30cc45780bb103114964d28847141e1494505457980020a74485448b89d2092a21ac001053a242c224847f053a010c3128001052e06ac25f848b0e661cd461b8c750e4a192c3048c230c9210c421a864f0fda1fbc502862f0c6618c407d8a070d4215e418983531406303c20a816f108915e628385470e821d0c27186f90ca60c542bc86688c97010c000829d1225122e0218001053a122c48945a980da0392245c001053a122c487452580da360a245c609089211fc25f829d00020a5c2458431186e1d6461088fe8917182414e80430c4a1dfc2928dd116fe114424545258c12112423f84bf09c20a740218625000206ac07d81310266122c7068b050a0e0d4c0df81c5178e2edc29381770a8e1ca4366448b8c1211240b7847f097e138421184d300020a74350831107b2245440c80a71a860d244824449853a0004151886e80870004151829d008621ba219c313097e0e443798d20878b196c3b9404380020a74021890c869712d41d7433988ba11b41b7425f88260db20eec3af096a3392021c29d0002244414e80430002242a021c001053a0a5c47f811908fe000414e8043122a05bc0ee425d868602dc1e841dd8c6a12fc21184d300020a7440c890105ae31c432d87790ee61c94372872307b219341408539069e0664482806d06da039c0e68521006e065a021c0430cba1a7c659869708de04d6480816502de22bc40c8c6b1c0e07746f888e481ff07a45c7404385e2059445740018086097c07f813505460d4414b80010c1e12fc07e84350e321db412e892719a6245a12ec4bf086a30dc3ac8c208003010c12f80ff026a0a8c1a88001052e183c25f80fd086a30dc3ac8433184237743168cb3125103fe09a825f00860a8c1a8829704ba0ce434f887301fe21c219cc4bf06710976000825f0546010c1a8834b054621cc14b8871048618d4307829d0c9203fc3ac8cb30db618e41258bf10cfa2fbc0f4825c869704d412f84bf00860a8c1a88297067321cc4388339110903e60b4880e80030b0409a825f0086183c1518351052e0f1400080f910e603fe6e9860f0c921d5c63d8c71110d03e66e9888b1112196c3444001852e04d402182a306a2097c1e284bf09a60bc41778000815313d431340a780da379a000c60f084621cc434878f0f2621c44368df51b9a046c31a86e30dce1b8405480ab014e30dc37f8757086a10c46cd80ff01f20d2c2928000878b0b0425f860f01fa059421a87150dc20f141788e0b1162309445943c58c1e03f421983c5125110ce3188ddc878b183c07e86351bb9097e1518043026a0a5c12f891f10fa04640b288bd05e224cc6df897c869b046c6df425f852e010c12f813505460a7448f887d02ca05bc08c88bd104e01641a6897d196611bc499824918d6381c12181d51bd623ca1a6cdbf1265097e09a897b00860a8c1a8829704bd0ce631a8dc284bf130c48f86351b8624ca021c979026a1dfc151829d052e06ac708888304be2634492893902ca230c12184bf08e6134c0b7882d008601641248b6d05a60b5c47c898f1c0e11bc6594059828e04940ac4043848604643e9842305820bb417888f9131e18dc32d827f0dc61b9c3728c370d761bfc3bc84330e760f140218023069a01642d485ab06721aca12fc2a311060a5c4928e11026a11cc3088d6f0e3e1b7c38b8938826b26044ba829705460d4470b825f01fa183c49a8921117e382c31a84d91bea37340b081350dc602944148957186e01b41b180e50826258a21bc41701cd097e14b8921126a385c07e860f0efe0a7414b824304be18945b7824901e2051c181815884bf385c1518351052e090c08c863501fa183c21183030c96097c29c86d90dba1d1437086bb0e3a122c6e58d77089210dc3908cb300aa255c188833508b60dba642c1471909385e151887e998b051432a8cc49b9b0b5408d8df5028a1b9c36281529b9724844c28dcb1269309e2b18c268e8b10d46e687168d6b151c02c86b50e89351e20b8d469c2b051c25d4e1386ee0622708c97901fa220a67fc12919fd) (q (ReplayFast.packedGroup 6 0x147c0c849a780020aa23f7c03b05511c7e2b785668dbf07ac5e843e5899a18641f28c8c84c31c7c36f82608b832e540f18bb283332c740f58bb2808717040cc804319660ae434f865d0d2e118466884dd05521fbc4d3856f03b6159c2c88a0b000a004c2de84cd0d0219fc08989eb140a0954509c25716fd281658f81eb176927ae4f58a04934f32cc15c85c119a21a7c15487ef0332010c47f83930cba1a5c4d389d1030a2e5c0f9823313de16f451045c1807606640218cb30572118434f865d0d2e334426e82a3000213342e08a0b134e245a505c8590ade280e61784ba934f0e4c1568839972e095c0f48be50cfa2f7a2e0c4cd08b605f42da819709ce13ac501439397aa077c0f181e1174e2fe42248b3e83330e4c01d8393008632cc15c869f0cba1a5c31e846f19a220e42de85c1033209f448082d5055a282c4f589a6941731ac0ae81db0d1e2ef24f5c233119521166ea864c833306645e181a7041a000c5ea818f03be2e9a0ccc19905521fbc42281df03ce2f542b38b3e9073068c2c8883917aa0aa43f781df108920e613e8bbd055a07cc4f545918ade075a1c9c043057232cc34f8cd107260aa43f782430c7a18e4237865d0d2e282c5d3884502fe1a3c0d3859102ba2d54001800d0022012c6138151019e028406f8838941706144674845974e09f45c543939416010c1218845057232cc34f865d0d2e0a8c1c987ad0f56280c2d785c1126e283e11388e89417010c12189349407133432e8cb90c32280c341484599a20ae40f280428e8b059444141e5924a24e41218910808732cc66882b90d3e1d14230865d0d2e13740f288590ade076c6178005097613343408043031e1dfe5d081e917dd1b8e0a28df505aa1b8a35dca0b03c62112329c0130225164631e846f08b619740bf81a3034e1704001800f0022012c65c81410226133432941e58d76164466882b90d3e1d14659877f0fde0794505cb8d03d22f2a0f2ccb305721fbc668869f0e8a0794422c1df173d079615c87ef0d3e07945d047ef88de116c0c7802f007205023bfc6bb19a20ae415446bb8b2232cc22d8cd105721a7c3a2865d0002133434186190d762f2c3bf81e90d9a065c5c646bb8d3e334432e869705721d14659859108de000426686830c320a8c42281ef141605fc34787ef02ba003c006846109ba1aec0a58c3a941707cc0f88bbe908b1a7c668865d0d2e0ae43a28cb308b6164400084cd0d061864151846109ba283c3bf8c1f14261e7c35d84f70d9a21140f18be8908b1acc47388ad05aa23a235dc45b108a282c65c80110d75284e26e8461183e11bc22d8e070b82211450580a1021a052c62e8440941f1a7c668865d05721d14659845b0002133423084dd0efe307c36680988b23334415c869f0e8a16445e74a0388b6280a2c8c6810cfa1a7c32e86970ac60ae4659845b0b220a8c0008a038e82323428c8a0a8b231a0466882b90d3e1d1465984610cba13744448591183e222a2c8c2b911123344154869f0e8a32cc2c88a03111707840ef8b168b230ae433e869f0cba1a5c2b18cd10e8a32cc31e846108de13746728591108a282c44581e11675222e2b18c610132052c445815c9417006400d8cb8940711bc22d8c65013e02840308140934b2ca40f38b8c9117381c05d85ca9113146c0c848478066044a422c009001632e23bfc8451652077c0f18b170efe2ce2422c1e103d6079c5e58b8d0eff146c2da81968dc71b8c66182ae8d1f14cc34746bb821a0074185844080770a74151803b10dd1a26266858b0ca71864341464b8aa636ea060c46d024a04a406083d089db13b4197403b8d7605bc01d44d38982138224ac2f10d650f9e26083f509c10e7626083ef09c10c1624a87228183030400e403b853a00ec40c41a982fe05f40e641358072111a01dc77f053a22bc182800105460a7414b82f100b204d422e846f025232cc1f384d3073a211c00580630c9616d40e681a90fde13942fe8c91007632322dac039007a1102269c45d08de0f9c094830505e2000414e84a70952132c702869b02b61a8405c80bb09a616d43d186b28b6b13cc27b85ca89a70a5c3f780630b6a211419c841887cf0c141f383071c090f9e18282f11966016400082a3053a0e7442383e70a220ca464643e78002002c32582f119660a741f3803b0066323432986230bfa02ec27884f51c061a6c35085ca87cf0bc46598c9108821a2431183230d4213c42aa439d89da002427e810d0c46324209ac30505e2134c35d8001053a0e740e581350f46211a09ac2f102ba02ec0ac84b9026a0c9c01b832301ce106435085e90d2d04d6178815d0176056425c84a91c0e10941f3803301ce222422d8639191a1444311869f026a1a5a444c2f102b212e426e8c9b0d360d74350852b0aaa139c2e543e785e2056425c84a9088e110422d848519361a6c35083e6873b0a5c18282f11c0e056425c815d01661fbc05d84b70952000414e87a3108e018c2da8845039a036401c844108b6121464d8cb30d4210641ce83b6908f1e9435947ef835218f4299869a8b6b000414b8063007a0c9c01b8323039a039c0d484190b6a1a8434b44d3853a0a5c47f4305853a0a5c47f829d1222046435d847f00020a7431a89150fde1de43be87250dca1ce4324864d0c0e14e448082d70502066418284e10986) (ReplayFast.packedGroup 6 0x394e16d87729bdb19546f64e518c1230e2378c6f10569393e16e8d50989f102c6274e4d87ee1dca725c2f10176056a1c4cc75186e132423b860908620e243834c3987de0c4c61c84e09c930f4c1eb833b08412856304860b14290e261c48668812331d437984c90b060242054c4e7015121761f7885c9c8f14e41b84e4585de010a721c1d1056910fe242843e878b0b741e24e418eba05023b4c769089938fe2d28e129c7b31541474e3b866e387a71cc6350c6228aa71bc1db09ce065a71ac30d084e11c2719c78302e61f2a69cc79902d61f2a5f3c487020a34e23cbc7c702d61e5a315c4770c552a164d48a8496e72f9c5b9825917e5170622a846302810d8e2e081e903be2f72130c26106c538c60f581e117ad38be27384ef0ab1014e09080529c5b103c3b04e199112064428f86828dbf078436f4ceb90b208742df85b30705116622c8cea9c2301ac7088e189c570dc41b58513189138a6024802b00e5389e32e85bd0d3a1a4a664c477199138961ea865b0486388e3bb8cc305651c1e21184c50e0d38863e087c300391c0e3d487a70039191e3818358829f18c4385814f1bf51136323844d0c9d313e2df8d8e8c5718ac327449f828a127a3f3c635189e37d23f2c7e50fce007202fc12100be05026a6c0bd081a353270fc6310cb6168465b414f829e0f0270ec2c9058624a270dc12b05e60572705c4170b5137ee26b8c7b0e42125e24b8d4e82db05b40b888288e2f18c438b46e384861b8a6bdc4c91bf532ae23d8caa994711f46514d1d88ea3472579c47b15e51d9631b876499bf04940ab48a186a2228266cc48319f90ac625f82b0944314cc51043b9825635ea106c20d0771172e30084f509e2172c301869a936f09e44db46dd890a337a1eac65b0592353a1a1c3d507a60d0c36e463d8c7a18e464c8c870d2d314e2128c52879b182466c8430877f0f8c19b83be810f12ec04383cc99ab18c466a8c6c980b0ddc63047f586160c3427984eb090a30123f8ce0b0fe218243fa4e1189e613ac2ac8af70aad382e307860b101137666ec876e980f1ddc63a8668980b0da41b5806d0aad2ea62098e0a970b0c2c27d84eb090e110464681090c452ba660285d7180d17262e483d68d3f1f2c70b8e1115d201ac5c286a30d3e1f3c3ea87b90fba18c41fd847d195a1d5c3af8c7b0e7213842488c7705321ea25c2ce111c2e2ba403484eb053e13cc03585591c362ea45c284fb09d6189c3ea87a50f86183c60b4ba989f613ac708829f15d2385c03484f300d615643ce800b032a386c313830b1b121f543dc87a50f861eec307818506262ea270dc30b099a121c09d844095d338441518ae896ab13045aa4b85939a1f52574ce171c22002c27984eb00221e74574829f032a2bdc2ac872b0532069a57bc4171c152ba63ce8e11001613cc27580110aae0a640d3829f032a1cae574872b170a06d457b4e1986160c34244836e9c2f1f2c0b487829c231f2c0b287949c1f002c00b80990142383620a81148ce31374213830d0c7e19c208ac30b061e0452705c30b061a01ac244836a98fb103c63e4dc786160c3c267858f076d31f6187830d1b4519c60918470870302c41c083d0856311cc27042af85621274157466b8cd612443384211810a0842511cc7d18e1268e2418dc719f91ca60068098866700dc28c83328deb16e42d985008a5f137426f872913461bd429782d9144526ce001800501951bd626e84df134614bc39489b281f3059407c417982f21bd26f5c18103b613dc00e4de7801202826eec0351595375603f81d49ba714c40d14ac594fe07845624433890210ca0e4c5150392359601781928387070c6b24aa389de165a53cc169128d29c65388a79036a2a8a538c1b714e1373648f893305ae25f26e5c7950f3205943e54d9b8a66069a6c1c163117d35de4a38d6f82ca21d26b3c531034d35962988abf8096069a559c16511012a56460888102ca25fa541c165130529ce5598a8294e306e453849f9809a06824fac9f5035a06bc53849f594e606d454a49a389ba137c39489a313f227d2559c4df04a107de47a886d02ca22b20d2c04b034907d60fb81f4956314c40d24997932e2a540db8ab2932f06c40d68aa2865f0cbc4ce82df13a90cbe17282e1132d00c6018832e951311ec51b4a85917e05cc40949a982ce05ac41442d185a20b3416489a883fb14cc0d241f5957e07d454441f789b6137c0f781f703fa080c5588a85009a01ec06549f985aa27e2692c2d705ba265a690c9c3138a0b744c9499f8a520672394c4dd09be267a369c5470e521b4a5f0cd2117c2236a690c4df115532fe14f886a97f7236c4558be182ca21aa5e9c533188908061008bfb03ee2f4a100c1f304022f8265ec08504160762659c2ed1c1d318619b83e3078131762db8341079d309e19283ae984b133c6b34c2388f60f8c2704c2181da020c00e4c1d88f6303e26184e093ef196c6b249f393e631c44fb4bb382560ba40ae444b8ef61df43878739077e112c2704b7f890e0184083814096df11ec1fd877286c300c42898361065d2db62b4851b0b2d27363e7853f0f711d164c0874511851c56318871488670fbc21949c7939a14fc4e34ae9836e06c40dc8ae884a3054445640ef81de09425aac47d07ea375a594c01700160282565c51b0325288610681a293d7)))) (q (q (ReplayFast.packedGroup 6 0x9ac0a043cd88de349c15083cc94c71f9c05b814d195e114421d47e7852a0aea38cc0df01ce02941ec83c08d8311dc30787e688a3105c6938e81054911360b58956887708dc4bf43cd92fe08ec46d438984da339219dc69d0cba3392190c0bd0b7e1cba12fc5411bca113205bce89129a10ec12f8609098e3a246b780b712920c8449f8ca90e6a1c9457943218c1201ac19083cd12310c8624484770c12131c091829b0282234407b8a1b199a333a05bc0b7087635bc12f8e89064224fc22889030712246419d85430536234219dc33b1255114630484c709b20a5448c811b0c6a11442a185fd85422342228c4770846191453487570ebe1c8439c834909c10cee23b8609098e0cec36087590e661914611894306f211441c386311cb2253a1c3c145014a02f40a982d911d50cee32a84c718ea19b2190c43b1ade3a2412f84770c12131c035848906762464091814101ee333c38c876d06410cee30483cc84bf3a2421d8945016e097c19d8e891ade252423e84c3070e1cd439285fd123218d4655893e84bf104c12f45fd852a0a6c48188d10c16286a1c3c4e119520f6412f893e867702dc20a825f06763a246b78919127e0e1c4818cc512550e1e48c8635098611f41508eb511a21d5c3af86e118f61ce466e8387184623ac4a180bd1d1d097e36781070212323c12f85fd0a2239fa19dc12316fe0a6c14a80b7082a3a246b787b112062344261860b0bfa24fc74b833b0eb117f624384cb084a1b3c18d806b0bfa04141b584650c9e307c1be8eac8c571164315836a8c9325242a088d0870f2464660894e86b70cdc1ed835a816f35bc05b8e8908760e1c4a089450c922464304806b079b18d41e64387887602dc74489411d120a544818945070e24aa324c4c308fa2514728893e88773ac47448874816f02dc6b74381809a069a05bcebd1d1211f42618a631282240c30580b712920fd42708733067731d4190cc89125502de30584870f6a1ec4261847d016e246431a8d1f1bae1d5c1f783dd18f624fc4a18cc100d630c44a740b78f6a1ec4261847d02462dfc190875f0e7213841ec83ef07ba24fc4a18cf500d60cec1c080b717ce0072190c487053623440918b7f0c161ed43d88425089a192474b85390c6224fc4a7841700d61cfc26e837106da2f9c19e864f064210ec64c8c1f086d3af675e8eb11d1235bc43a8941129211f426182a1052a340e1fa88d1123213842a086351a05337608d82df19b93af67588e891ade21d44a087b10f6a11f42618487052a3ad448c87570ebe31ec39c8cc109c2253c1f783dd127e250c0358c3197ce30c275dc5190a2e323275cc60b1a3d3ade6c289e29b0336044a14eb585420a5408488d1123233f46c285390e7e24fa759c26b04da3242758c1651add3a06235845b0aa63a026e8c6cf04e6323a6b7ce89128d1dae204876a99db02f41e84a639d1235ba52cc54311a1295652a83fb07c6298a52aca5907d229521e6c489098611f46e883cd1bae03dc18883d919d90e26211860b098611f426c8388870f108c30584c308fa0e1a715c7790e4a191224fc06901cd0e2631a811b1a3e375c1e6875706921c821c3ccd307121d9c3b78733093e1c7427083871c553abe2b48c2e9d5b104c18d83b09d57018c06f4ea980920072753c48908260dc2744c16302d63a241508e909b0b12046c2432d873e0cb2752c4e30ea13a8e3048c889d4310541d9461f8c3e0c9619284469d3f0de420483b48c570c443154db188ee36c274ec57d0cd53a6e03680e686470c8c3ae86cd0b6a00fa74cc22911b91dd61ed87749cd3131c7344e978a86113212fc31b00d6097a744ce8902d6260c74a816b126a33144904e9582c60a6c749c16b1d2308bc46d416382c605ac43f4e8f86f23962746c1c5188d17f625a84a7191e0c6c2fe8517075d375e23e8dd69d1716f417a4e8982d62432743c4170bed30c620b85bb18620cec05880b706d60c8c00e4e858a7e12043928359089e32b2715c477098a10c26bec69d0e9d349e32e869d1c4e0bec34a4c59867610347154ba7899232225bacbeb16ea09545d34a6988ee349a50dc5410899285629f8cd88e0b29a450a8a1a8c9f0c3462c43598e4a1c143278d7d06b10bd631f82f50d353a0e31f82f51b710e3e188838e9bdb13246f6453782f2010429b4e3f8c1219b2378c65509921bc2673c2f519cd0f7e1ef80ab1c7d3a0603683709cb316ec72c4e7f89fa188a1e4c0e70792037a534ca150c1e29a273ec535034d38d627984fb0c8638d273dc4eb09e615522e4c4f3061a13dc18785c89cf311dc6bc438989b2051432a8388886f01ac21b4e778a8239ca73ac5e70d2539ce318865b05ba3412738c40d0ec139be01c8de08d7318c46a785410d712d660d081a3009e14d20a8c15116b139b604581d89bf313a46fc4a3190b212ea516c56903b5287e50f82dd05aa28b250fca3105c6287a735c5d30a82271a734c477199d399e28d81949ccb139c27a8622980f19446034c4d85d63132603cc0719f5398e22b84ba9cc3145c28c8446893f136424f49d9998a2762225c37707ba16ac225868c9cbf15a40eb4e5d87ba134a72dc51f0329376e3188dda9cb3103c1e94e578b7e02f41e94c5389b60cec6294e55810a087a6b5c5391ad51d2e23e84c10c1e30e22d6c74b0b591bc66f681d10de1) (q (ReplayFast.packedGroup 6 0x11dc3d8894700d6122414a89190206104c5d482a100be1164468836b0e0e0c7c3af801d0e72113415883e9128504561f48a34814f011c16380b7082a0454104845100d6122417a82a5014e382c2a9873b093e06a418f831d07321cfc22f8465067a0cfc6108c24869b122426c8903123225144a3860f023618d423b84bf1af2355407b85390c550bd61638451091201ac08180b7008e082420a811501de136452289190f6211dc08d86c111d60b7c141894f069a17f2141c65d0d3a0e22104c7e7058d053e163804701de02dc243814f08a201ac5d48413191e0c6c69187b100d9053e16380b7195e011c0a784510fda0a920a7c0ef058e011c05b84cf082a163c0918b7f090e1144035831b17ce0dac1d7837d0f62193a023c04701de251a088c46302423292023c0ef12820a0c088804701de1d2c4a2411181de250408882c7090e02dc266804701de0fbc260828305ea38e423e84e10e6a1c943988c7b0dc20fb44a789190f661ebc1718c770236347c3468281093a126c32c86571d0a18342948153029e1c9c10485ac85eb11f4260804707de138416380ef016e044439a865d0e4a121c266834708fa246431a8d1f1956181c4a4869d1b3d0a0e0778371120507365638918822303bc4a084c101de0b1c02380b7053604444a7863107de11f427087350e4a29643264111899a121c091842509ba18fc3388471066a07344a0847d07de130427081110e69073632e8487099a0d1c29f85430fd2278434e8ae71b3d04462438358808f03bc4a3828301de11444a084c1029a0b1c1b88047070e04440778e3908fa25241fa84e10e6a1c9417a4111891201ac20b82a5014e382c2a9864b093e01ec39f81110666365406585f10a4208540e6404781de2504077838706e216bc1ef81ab098238e423e894907ea138439887350dc231ec392894f1232240c3d987af02360b8c3b28c771a3e37ec140868d0cb2195c3068047133e14a462043df86e20e1c1ef85af858e02dc26683cd00d62f9c53182a4870f03bc4a082c7053603bc1c384c108fa253c32489490c620fd44224387858e01ac24480ef129e0e1c495444b8982112a1c3c631098211f41e283871ce51146077893e850703bc4a380ef058e0a0c035893e85070a0c228425f88fa12fc307825e88a303bc4a042f5920633244a24283858e0dc414182f50536130423e837101de252448c890307ea138439886e11bea24aa17ac37105ea0a0c1efc0ef098211f4681894885eb0dc414184c101de0bd41ef837101de25241fa82c7091233c407b80ef08a2328c481445181de25121efc47d1412277451c8a370dce183c2708c6f14350bd61638123090e0dc426e863f084a11c419a8283016e1974077893f18fe130423e894912860fd427087310e160bd41ef88ea85070b1c07780b7029a0a0c14d8451127d0a0e141827b05490a0e05b847d01de0a0c39b8919016e1a7423e865d058e03bc31f8ce70d2615442cf85af091233c407b89fb098211f41ee8ca309c227b439880ab1bd127ee07789428b5f13044fd85af14691cde34e84c10cba289431f8ce70d2615444fe859f148216be05583dd1c261cdc2704283816e0b1c077814d12322f9c24384cd084a1a7432e84dd0c7e19c434986950aa216bc1418c89002a052c6fb4c898cba1a743448d2d18b33254643437181de0dc44a34c33852a0b1a618c65b15e529761ba86350236120407784d90a8636143ab8d930dc20cdc66e8a431c5a27fa1b8c37109020b1c07782a114ba25041f784d30e6a1c94563cd8511a1297614a8918869b1cf4370834d0eae0cd47238cfc8e0f150467e43758542277a081c11d020605021b8c0ef06e2252405b82c7148a11dc4a0894707ea134c39a872506ea0a84324437581de0b1c14a89190c6a11dc3264371816e03bc1638a4508ee0dc44a7863106e90e1e29c83dd1b76250a1baca4509b224fc14a8941128e24ac48c84c5028a196c1e2811b18e20f743bb877d12861c1c362838706ea35c21b8c0b701de0b1c0a68caf14ba116c235893f00d6105c1b8836b1b1615346ca4a5d852a349a522ccaf12891c6632e869d0676341c349408f811e1c62519c009003204322a8c65d1af9152e60f80a080db133c209806d191e0c6c30a836d0a9635742a8474f9922111c2428a5c8c7b18f434a46ff864e111a373c3fb07ea28ca31cccc30569125e1f18a4485eb0bd42cf85c51b010b1e6bb80ef9d260b1c077816302d625fc150890d0536248431a8cad0eae1b846fa8934869b18c437386e50dfe1de424b40ef82d6058c7498e9501de0a8449a890d12420d344c240ef9d2a05ac749816300d202dc163848109b2053432e869d1a4e1d3c31686391b1603bc1508935121a24844b7811b1bea090c19b86e7158e1bfa28ec4410a3a32420a7c481066e053a579c6311a0929a601c818e94c701ac2a981a9091201ac70584370e7601ec32746c180d6105c67980e7015e02d467b8cee889b31640588c32879b12240838322877b060c0bf828e858f058c05b84d9089a01ac244816b126a051416383cd130a18c432d83d50eee1de43be87250d8a1b04490811b1c4a054c4868caf12ea108c23b87230c9a0cd429c8d3506e225bc20983bd0e0e258a360c29b1d210f360b1844d02d624d43f3892114c625d4360890d016e05341e6848900d6) (ReplayFast.packedGroup 6 0x2bca104c0c704112f0625b83ae977f00140cb464b821211121adc2f9011f02e4325405586b6015404745b58b6a26823a9c6270d051cde3a987368c8f11d418983db066e191a577c42b1c291cf62678db68a9b046439e4071805a01c2228c54d08a12b9e0cd8ae680f30bc41cc8079097235ca0d1c15d02b611bc25c8e028343068c4fc81a109e6000c1b9499d890e137c08f899d0ee238d405f4ae785a62efa1c3c0170036052c1c3440b8816363a563c4bb0cba30f2542c10d14f3121c646475183661b4e29383550046142c36881790afe1b4a013c02718ad1bee26581348b0b1bec2c2462389ea166a13bc2770c45074e3a881d309c529b613b89a094cf0cdc5334135807a04d22e5c5cb18a90e4605c8e1a811f0cdc1bb808f0721299e2d58d3e8b1b16341584a658cb6378a24dc47d0c62126c24787728b6318243188d32877f308c2d587310e1631ec2d883be8ebb02e435986cd0eba037a531c10b0645297626684ba933b047c70043838ada0e0a18fc4b70952104c18f8097076126664cc82d905b626724ccc99905ca276a34dc8c911c20b6c02188e282bf0be4063869b096a12e41eb846d02bd2966263860918e528663338e889407183c73c49ef90b215a450147f3885231523f8c11f02ad1c163f888070fe61844406427d8e0a29b450c861114cd0816156820504fa27ba088c11d0221292e05d8bb29493016c03581391b2d29160e08d66948718c43224a41805a044a388cc3509a51c362a183e30fdd1b1e32d82d70486388c63845cf8caa390a26ccc6709720ee224cc4d90e1a1c4439186c7093116361e187308a0332e4577437f880e173c1bf8c5d0b1a140251cc12b02b128d616d8c308dc30f7426986e10e61113e227863f17a60a3a513ce61088e32441d584851ae90cae1af832a809f01440d3804f08e1289651289a914f2207a512ca85116901ce006800500e5286e40c890d02d222ba506c12b089e282625c815e93ff144c2ac49fd85e2010a4fdc6370236051432d8243198d27b602485248c9f051c0ab410180d61224265831b0d9e104c1e6836b020a193c04a8d4a81d303a408049e18bb6177c60c405f8006003c089805e81e3092464580f10281277e25f84c112c1277626087ee938f18d431549a78aae1caa422c7ad0f520b543cc47ef88fa2112109c9110532047c17881590972010c489890d11fe130c01d88cb134e243c350839904261fbc47249a788fa1c1c3af873909c210041f4881901762422322c47d0a7e32a46378644933f1db4428c7251b61213628a81948fdf066c1698bc28fdb330c157441f810a0752109c299083e00ec10947e98856109408947e78d023502109c04d0d1e047c26f81a7034214c47038213018e17d42f78159096614d4244841b0b1e0afa20fc04d05321a3c08f84df0fd2381c10980c702b212cc01d81a70a6214d4244841f0fda30543f3890e8fdb39ac4e3854314191fa60268299007606823f3c5dd0bb630223b8c487020e39022ffc5ff04951d860a2811b05aa054a3a5c65d0d3a319a37cc4cd0d12335c34146d18a0e05e418a86f90da11d0e0eb8e5503b51cfe2438cda86471214191473b85ae2bca2b8c57103b50f0e3858c7b078509c6133864918aa004c71b419d84e2396a022c04503f6067239bc5351b2d1c9e31b82808e3715c40eb46e78dea17ba370c4d509823632360c4cd0cba1a0a076c0ed021918a621284290c5119c63f782a6889f18fc34d43c38786062422785b08cb311b40ab46578b7e0cfa24cc49902a5192e08f815c8c93001c00281db09ea3152315c47d1be5183626182a48bfb269c153439985de0e622d7c47314c90bd623982f48b5b035c714405f8912017a2bac14719bd15262b98e6c8903120438d452989ae350a290c3871781127e2668d9e893b135c3b8449786f615d2228c58d0bed0c964d08325032d1136187830b076d1016328866e87bf10ac214824c822b171419f40a7822a029c51c411587f604521ccc6a11b690df62a6837c8713130c669437d8a921402046c37d01190e1e2138da6850716ec141437186e221342008a3886eb17b473a437187fa0fec4284359898631b21a6c5bb0d590cfe05e833d88120de41e9431d8c1e347a17ac4bf08610a9632a857d0cdd0a0e1bc8da884bf0c9c220420986f236aa0e6c6f90e8506a61bc84051b1d053e1bc84071b4503be2078da2816f133c65a40a787f6125a023c2bb014e1204163804701de02dc26c8caf186606a4034814f144e29244ef811b0c6a108c2a18cfd1b261d5c19a83370dc2290c66e840906f233b44ff41a9986602dc1638caf01de053c5138a49084606a45258375014e14fc31a811b0902011c07784d90e0e364c3ab83370dc2290c66e84090ec227fa0d4c0ef016e0b1c0a78caf1492108c6198a2714ba029a0a7c14f186602dc1638caf014e03bc4a28949097e32a439a8725054207320a7c0ef058e02dc0238283129e029c24082a111a2150c739892a824718e43bb40a7814e06a4023845108260b1c035814f01de0d32053c0ef128e0b1c228806b0912048c0a080f7053606a4053814f01de240c4a4894504be23420d4c2c708a201ac2448295016e011c20980a7029e03bc26c8a45129224644a384bf023606a407b82a10c6a11dc211894911a219243838d930eb20cd461b8d7e8353))) (q (ReplayFast.packedGroup 6 0x1076417816f130510464bf888102de20aa1afc90d10de05bc40c425f9732079c59b415584aa09645db40c38996097a01fc85902aa06ac18383030632030c0ea857103b6139c27784f50ad215bc10f83e106be00ac395803f0aad0f86134824086bf0c0c18c81db0ad20c1c0aa83e106be07a45e243e1860e06b450243658172107a1afcb8703d62c4a061c18100b20c646f581d50022030c1b9435d899e0afa1a2c56901450c8e5098b64863306040028017010a0dca120c191031e139c00281da8397107c0ea814902b5055642c830300b21e1c108841f010a031c06180b903de15c40ed8deb09de13d42af85690ea605540e58253057d072e01d8752830f18dc5b7415580b20ae462a83070086199c00f84df060200ec15182970002190c2168425099a12ec341832302aa0d14238843906ba174c2f785f3038e072c20d8385030e090418c81e916be0354099880e86332b8c576825515f9090628585850631061e0c38ae515e1061e06a880f048204cc36b8b6316ee21940c3831886bb0c8c20e83af07c2027c3df40679c5e17ba01fc399017217cc2f7806709be00fc22e84630256055425d855905520d7c20882b904da1114268403f89be0564259855906ba0d941af84110c86027c1488191007d019e08f80670ab11d4e3c3808503b615a427a84e70606016420f80c31bd615c43ce811f1a7612a43b88307053e1d4c15f47bf968a07ac60640678912019c0a0479d8f0e107c05c87088f0f0c0c26f815b095212cc25c814914161c5e10f81d48e132054435816f11b507b65a28c0d03da2eb20b1c70902c635da384c8b510d205c445f415f8b8a057a381c0471d121e1a30ec30b0c0e182c30487a50c961f0a2d8c04714490f16304871684f3323413c84408713066c5e3418983121eb2101c7091ad634720cac16b0f6906263ea87cb0f7e080c0ca87cf03121f641f4847d098613843998c7507121e9439a87250016006c00b8011078a1c0c383848f853a1e721e2c7cb0f7e080c0ca87cf03121f641f4847d098613843998c7507120a443d2418987d211f42d8873109c20ac425e8491091e1a7c3e183dd0f321f7426f85a11ac6387c3bd83370e1e1ee40c483c5090a029408f815d05d238d22d8cc7b09321f7426ac9fd0d3e1e621eec4dd07b9126632d8d62832b06543e543dd93fa319a1e2c485060b1334185800b0036110430e8c8c832b065426084c30f761f640d1ce0f1b8d06560ca879504061efc0d1816f0f050bae31889dc83471e54005801b002e00440d1862d0c6a18c438187dd05d61a8434a84b9077230c20d1c795060a1ee41e287a11b96105c23e830b0016006c1868017002231fc1c88e0703461c0c22e87dd05ae0da429c8af2878b1e5418583050f72105c23e830d1b96068c3ee89dd146a0b6c1ee85390f760da470684850fb216c43e141a3882e0c2c187830d0d420bc47028dcf03460dac1b480d70a720ec43f783dd0f750c1618287dd07c6308c3998c7502ca1e644fe87d907121fbc01d85430f390c161f1833708fa002c00d80170022196c0b284990ee61e643d082d707221c0a0cac2030f7e065457b87cb08fa1ee419b83e3060a1f7431884990f4213541e287990d87047c70344d58982130c5c244998c62196c4ee85ab091e32da182caf70f7211f4005801b002e004414c87030c6a0c1408f89fd05e21f640ae84c3053e370c10943058016006c00b80110e0613cc3cc8845060a029405587a10b7a0bbc10f82a3034d0c1608d833709aa1d8424c86c3060a318261ac65b05ae1dca4eec47d0cb6394a0cacb8f0406277408f84df001613cc275801105460a7c14c81951c6a069c244813f0ab230d24eec01700221a844ee4c7f8cb619543ee89fd0fb130d6395879c93bb0bc403c80c90345267e4cf8ea28407080c3da89dd18fe2bdc71949dd8faa080c3da87bf0016006c00b801119121f2c3e783e913ba1c0c61a87950536384261acc350f692776639863506160c34244806b17520dbc3dd853913b9322671987b48f1705cc3c54c7f8f9631ce0b8879484071ed410182370f9d31be69c87b48c3b18740864c05823e38d2506c2c914b11c2e05c87f084071ee43e58c6f0f7e1ed43ea8d3908f639743988c7b07aa1f7438587750b3e301405287350e4a1ccc63a800b0036005c0088a0d0e06347c63987d91a1a080c3d04c738c0e0c2c005801b002e00441c4860902e21e94710864b0f2931be3da8c6f1c651e160b581730f0931be1ed8b858f7638343ec43db8cce0af21e0c4cb1709080e1ed8377066e1dd410183c08fc705ac3f14c678cba0e1a506c2f7141919b63368c751a3530e62398c38986305943cc4b8f9c2e1e6258ccc31171e078458c4c5d89721a0a62bc4c7080931060b98826987b196c2d0868a986b05c43e5464b890e192a619c09700ca039a618c1e703be2caa390c4b702b11c062668c8c8dfb0014003814a8cd300e413a818e804f14141aa8026833b07140ce453382de209a229c99f0cd1015626a83db066e108c26283130dfa1c8422986f30e021c3c02a448b89160652027c4df017232cc7038c310966052422e846f009e13bc29981db043930c605c8cb3042e087c0a48c2c984306040bf80b905da085a031c15b02ba0dcc254845d00c6000436680de98330fec158458d87d216842c64c098a7e) (q (ReplayFast.packedGroup 6 0x76c2d98066943702141088a2d1342076a4cec41f01c6037c20b8075001a012c0ed85b3043d107e6ea81d5083e038c06f800d000a105c03a4907899a0ae436685b50e8219f43ce4305881e0f42031c0b91c0e3084027845d00020c140314647917e191c49048e58c0a344a457cd190df1140e5378a7b0cb6140c15c88af05ba051447281cf056a330c3bb890d02ca21bc14c8c7711fd239615c890d0572267448788e514f629bc28188af05ba051432d830707260b9c47f8c7702ca1ddc3be8a1b10de330c39c86c5056a1d840ef80a519ea241423d8a8f01ca038c0348c4714222eb42c783ef120d2a3e1ec841509a6241a4cec2b90466267253dca0114f5044e0078003022529ee15c891494ef01fc6f54a7582ca221a05fc0bf06e5281e1c8804f01723aaa4d0c5f30bde105c71746fd857216d422b84250cea268437e84ba94030c0c021450391ca140c15c835f072219c2472c2b911ca08844cec03b1195140e1818502921318c409147a383aa107c04481568a070ae43d185028247196c0e882db024636b2281c2b9121a280408f815d13fa29bc15c89150a0609ec638877d0e7226744728e07018e20641f58908933b0ac4472811f02b212a402c899d1215140e15c85029403047c15c8a6f13fa31ac0f781d503a20c1c14c8bd51be228045034a6f857224022dac4cd15fe16d43804a53899a111a0dec02f037a063a528c1eb1619290659981eb17b928c60f081e3161d285e0eb81d509ce2efa509c5b5191928460ef81e31769282e0ef81e71669280616d82e11401281658e81e1172927ee4cd81e316c527a617288e893cf07a45bd452d8a5a15624f2c013000e0262329c0050ca5277658f81e1172d276e27384e91a7a076a4eccb9904be07a40ef8be918c62f224eac5151895274e28b81da81ff03fc5d181df17a103fe0f180fe93a3147c35749c585b60b7445646398cb6051416e8e4f07261ddc0e78638938700bc0c749c18496092427a801303b512ae25084ab0d05266e5b481e916b920ce50281e903ce2d32322c6350c890cbe1978832933310046ec499393323482451c8a31382270c16b89c49147228c16d82d313a9228e4e882e113b520ce41988a313350cbe40a816911b5083e197820f138122d645588db11be0534333816b02ca22d465f88d0916b22d446588cf119a271c47048b59396274c4f489d91335228e0b488aa91430de468b47158c6211f46eb84910e29227e1668de2909b0c0c69d47f39c8a075a3a6cc2f14611c4660f8c648d9725044b1817110f114de2728aa28043008429b4665899e0ec223cc51b18950d46450835108e611e44514663896a129c61346338cc619942e18632856f1bac15b464982fe060410c454787ea1c446bd4517800a354a289c871138e220a286c29710d5140e14c88fe895f16c445a445582de2072213c16110510f6e1838bfe871b197415f436f82ca23121abcebb0bde0d1e289851119190cae473824311d10bfe6658140850f05cc417424d88561fca107c9c505c6264a0e6c513065507260e481b7036a29da0e4ca6f03722a82013c1ad004d01ee1078590804f06c45504025804a2a5c01381c9004a2a5c013802f095e10a4212842b09462aec03d8ab7039a29ec0ce8ac1050e09a40e28a8f1cce10bc55e83b7071a279c50881b104b22abc55a8285049907360e68025152e3a3401341cd804a09a454b407b804a2a5c1348afe804f009454b8269004e071c64f4027957607340128a9704d2117c22a8aff06de0bfc03d8e6f1582009c54742ff94f607ac55e402794ea009454b826915fe2adc1aa81b9084a10bc01389e50dee00040dd8c3f146e2abc1118178839b29d40dc8025152e09a401a82ff188e1124389819714da2bfc0dd8abd151e140c5608ab7155e177c0138527039a151a199c1c710990cb601781c5031d01162938044805309b401442ff884a0cb2143c425085609ac52041a584d61c4a0bbc3550c9101ee1368516805310a421282fe804b10940128ac104da2b0c33c8624804b079c0f48a7b157a00940d581b7035a06d455d8aaf14ea05fc29881c3034a01ec0148287043900960bb8025060e2b0a0bbc25304b61c4c5474025804a14340bb86cb0e9a0f6c2128333156e0d1c131826b156a2a3c2fc842f0c250d1e2128333156e1c4c547842f142e19ec56140298852109c2878da0804b10940148025156e0ccc53d406f8056117c22a807500de03741b4432d868e0d541ab8ab7065a2ae2389c0330fd1145e33e851680f700ac213842b00f63aa2201c4551cc50c5618a8713080521960f18c4b1619211656c81e315b91efe59081e316491e763ce81e703d607845c8479d8c522c6c0ef8b308c53078c0f48b148a2f145c314478787fa10045294753978e305c0d98b0487f31d4c1fc83f510b51d4e42b840114a10f2e26d845f079612ea17fc5110c4d0bee17f82fa8e3318ec62d46d7928e05b60b6887f02e6203a368c4c308fa227c6ad431786aa0c5a324c0230da1191e16a89fa8b93068c38c4585882630ca262c4c50c8d01e635080788abf130461c426784ce19222abc5c903110676017819c8a1731f40c4420b841631142778cbc893f121c24f432589960c92268c48319610c7623b831c84eb09d401c810c8873047c5bf86b2885b00ac6c84215842a2f4a127c24f1875) (ReplayFast.packedGroup 6 0x26d416b89bc80c7019c1b28009057219c4181804300c60202033c3030572216426680b700121a8c033867d0cea185430c81c9037a0aa420b85ef0112070438b40678606010c35184cd00c600246508c2f03ae076c65980670076020649a86471309019e002807f010a2672031c06300ce161c040841710ee11ec1ec86a30ade17bc2b98661016e21e4260800910e20ae443981cd099a02240ea8e45110e288c26941cd90e60024438850304860ae44e080b710f2103c43d8377082e21dc19b853907b21a8c43e81cd04061314189825b048e2e6a033c067016e0204031841710ee11ec1ec800910e21fcc443863710f2130461a8872810302dc35185f30422038c072807f010102de35184150b1e21642f9871f016d022e1e782110b7e15241e840678b1e161c63181db010a022c0718417040e000414e84cd01b619cc044406384a2018c6318a2d0bd60214071406386061a8c03386a30392105c20a83030086140c42c8009057219d433f85fd01120754031824e84a30c0c0c086a304a219f433a81c90bde103c2b785910b720a2c0c486f900010946351830300cf0944033428b8ade084438f81db000a2672128c3030086140c00482b90d4600042668ca1185e075c659824f849e059453a8dc11165093e48b8929116218e449242478606216415c80090d46285c12081c700c600046c484cd0dfa32844e9874e840f076c631800d000a021403a80de839317cc108871f01c506f60c080b50b21022600280890a2e100c28e419f8be614ac2fb412d861a0c140c440db8a2e004c00284cd0e82294c2428d9c8197325c51340b58b7e062437a4015802a379a058c0b1036206bc56d40b195ae06e4591400986060022057c013000e0282040c02b014101be072872b082e14b2024c10f146622ba014c42514b9002635182b9052e019c01480090bde17cc64f804901b21e72024c6a3052e0ae401480090bde327c0338cd117660874040400980521a8c14b806705723344340867d0cee163c4448009176608742818049015e264c0c28a7304a22a045a9806f03c22c1a057c503163202bc0378be1030a2a7a057c02503be2a72037c6a3015d0126351821d00922c640fa806f015f307c05080070056052c072840f0a4101be0128ac9040e2a1a024c2211325002635186770cfa00a414b80670012012405780bd016a08640c4817f033e0c6c68940498d460a5c15c888900ce163c0048d451632140c33e8667016217ac073804900ea0d840378367030a1c041238059149602b40c4801d0442281447c860f0fd502c63518009052e0ae444486770d0200a403386670bea105c20780d901b6062458c806f0e5629c40bf828b051a013435980cb0aba072439b40098d460a5c0148067001202c40cf85310bea036414b82b91112199c2818b1900de06144ee40b18012001c35182970572222433e86810052019c10c81bd08ba04ac3a080b10e8a140c0c2812c8013002c004858b0d4619dc33e8029052e344c31d8605050a093c06d80650ab217d2127c0290d460a5c0338219057222240588503030a2bd4126c1af171502c614b82b90cce0e4c037c69b119d00a615c806f016216fc2dc80af016a0624014867d0cee163c2f3824d1466325c68980e7005a0c6a126c24f0d460a5c05885b900de02bc2df818900520ae4444858f0706179c2c586770cfa1a0405a85030062091c0c28be1049a0c6c3cd8d12863713f431d83690039093600480071a26052c21487e6848f04b43a24031944e324452980e7090a00c2096c0870c1e2eda014c0b10b7e093c351850300de029414b8067057200a46c485f71d0e03643ce8aff13d619a43a28a53010e183c5208a3101fa21fc43c886b10f633e443b408790fa22f40b28974805302c412786a30a0601bc14b80670572327c3a280290cfe13341b1860f11ca061446c40298e8a0a5c15c8c9f0f3a17a42df8189015e16e42d985030d4600a425a86750cbe0d8c3078087192e02840038c550d76049e12b825916c9021e1d789ff06361f041be402981ae17a42df8189015e16e42d982150d0600a42888559010e025c0968019024e1c6437a8247051d04b6317810d09fa1b3c31340878706028400380370296100c043846506d502c6127806f0d460a5c15c8cd1025a103c058824d0102327c2fb424d8b6e136c340867d0cee163c2c5838709f2052c0438461049a107c23183bc89f300643ad863b06d3091c302412d99a21a8c14b824f06d201bc10a82b90ba2139429581911b1202043408677025a06f40078013019504b62318469025a021c04180ca86d30ae4273858703220202127c6a3052e01bc10a80670572334426f8059190632040958391149612cc0c481bd0ba213e41278ca101521acc147845b120d06f627886411c7901be14b82b919a22ecc0de8a9700de02063518a6f0a0501be340867d0cee163c2c585e70bca038c0728c970056289c62480a1001a01f4040807500de100c25d846506d129be0338a6e952f311c0c78a8f805e037a537c0ff1342264a0dec6a3052e019c15c82170b7e16e40bf8285051a062420f81bd0a0603fc35d8a6f055a2e5c53dc1e917bd29d653a88c694df233c4d0c18511cb28445cb41bd988e06f406f441f8cfa19dc472406780ce159c38f8c631341019e50d841f01c6267420b8005145a))))) (q (q (q (ReplayFast.packedGroup 6 0x102424d89551c7625b210ac94502e221f2009c013128a085443e8305188225143e087c30386088c47943058026075c4a24215826a004e10a8299042a004c4bd82fb923e0a364bc8257938e0722123cd8511b1085643e821502ca22f4095824712fa18fc3508c9a848f0854009897b10fa059445e84c312f218c429982e90f821f0c1c88a4b02f223cc4b683bf12a9085643e891f010e091c29986a105e208540e58df111e5091e48f801312f625e43e087c312fa3734674816f0ef2209c39286e5000223642a68d8511e6091c4aa40138026209c000823111b1093e31b8122848f0bb40bc4215882a195c0c48c210d6602e405841d58676185c30d865d09ba068c2c784cf0b9218f4643846119720bec1bd8497097605240ea420f853a2362100c7790e4a07ee383800111b107760b5894483af05ac45e41c9853e242a0e1c4151a0106be1eb8188833f0fa41e14199812a33da0bcc5850d6504d60b88944824f031c36d8e48823b05a441340759ad201d2079c2e90d6503c639b85350c8502de16e8c3c8163039401580e280df04b42bc80e480a716ec024c0bb081e0f4c39784b70cb1009e057884680332edc0da8b04802b3164280401380120a8c00c86a3082a36242c7819f016d003e00c86a30012003c20a8d890b1e067c2c786a3054602da007c6a300120a7c007829919160a8c3348303008604ec09e81370026140c00a80af040600cc6328713108e351403f84cd0d7603fc03180271ace0d1c4fa806e804f17bc6cd80b0802b037c50d879c8027003c00c86a300120a7c2c380a30cee39bc24f865303b6319414c8c8b0092140a007c0090532009c2c785870146002435186770d02093c14f800f0ace07ec10180af002a0a8c14f88890cee1a04281801300c60a8c444821503be22240784013830a004c0188c1f1996014c57581b9035e2e746b38b8080a72b840298259037206bc5b08d6716b5014e0dc81af175e359c5c4400f804e161c2c780a300121a8c151829f1112140c00783030086014c0c280f196ca05545d040538546014c361806313b2233c69288e280a7075c4518b1880632a2c54c82591549004e54d8a8d04b22a9a007c009004e19dc15186a3053e2224340858f0a062704124800f049613c40d383030c0237f412781830032162c2ac8b19048e04fc00386b301e6047400983df158a27742388a490fce06141e58ceb041d009e00482a30d460a7c02985ef01e200c42b78a2104821c7c4e0850300c206144cb8135024e066433a867f0e9a009c5494135962e07ac5cf406180c61dfa018c0f10d46014c2f78031082a0024151829f0606010c0308c4701b203741018d9b01fe02c610b825080c31a8c004829f00a617bc078830305460c042e980cd00c2037c34785030f3a2bfc4f5859d01610186030818f0f3903c614c800880a7002414c86a300120a8c01885e90032014c07883031c5e286c3a181c301bd03c61518e2f0acd014e3518009053e0a8c64f801901e2140c01885e9081e062420a879d0d76005405780d901ba11642e0830301fe08742978dd3051a014c4fd825906c619d433f8511183e156400e8bfd090e1b32078c9c10bfe07ec3ce403180120a8c00c86a3053e17dc0cf81c9193e156427485110532092c01840b7899e15644ff851103b900663518009053e0a64244841700d610dc00c8d890b1e11440788553016e1abc28186bb1342018e4678243119900c628186bb024e0d8a00ccd11001304d403180190f3a163c2c380a30a060ae400486a30062322c024c04902f2077c4ee417993ba095c0f38b328093222c4d24031857204d403180190f3a163c2c380a302f2000406d84250606351c33b86810b16140c00486a31922294c018845708ba367420785e7000e1484124814b1c0e0124445821480930124100832a8093095c12c8b0b03c22d7200cc1790572012400c858f0d02032c00040198d46002415c804903f605e4281813500c60d8c35d825704b227ec0008c9700661054672810d033e198c00c404980c604d433e8503057200242ff86bb00921a8c472828d84aa0a2e0ef899a84a31cac45140199c1e00640578d1919c907ee0fd824a849f062409684db01760e1a123c0e70e56179c10c88a2842b2e345e6825b16cd07ee124865f0026001c67280a082f30ae400482a8809319fc33a8e0f05721a8c0878c97087a1a2420a83af033e0dec02441358572018c00486a30602174c0668aff0b3a07ec09a8c43193e063c4448a970cd200bc2f782150606140c058c24f048e05e4058424f946207840f181f19696096459c41358572000435181c71b1204d418181bb038a06ac0fd8aff00c60c042e980cd03e2091a09ac4cd0b0e37840518134848f091c0bcc1eb0dbe2f6c5dd8afb03f205e2123cb31165e2b645908b2d165607e436941f1800206ec0e281c703f60ae457f80630602174c066824714a619f40f0884503c61efc0f88b46848f07ec351847903c2081e0f18b4c83f70ae457f86a3188e1abc4e885151b12325c0e64045836207ec0224179837205e20f8c1b903e205e636a8178808b1b5402242038006003405040418082149c35a41cd94a60002096c30f025906f60de8bc303e62ef20dec1f103f22f52044c30d061e0f3c0c440638572002403185fc81030c341878189081e022a033ca1f1362) (q (ReplayFast.packedGroup 6 0x164428045c5969e07845f145578aae252a2e1c57d0b0626e22e0c65b056916e64948a59123d155e4a7855706d116de18386a68b6706641d944c7931e24e416e88c286db131c2ae84630ede14e438e8d4906d9118e231855c819f035406780d315a916c627386d88b4b22446e8888e85270a4c46840bf80b202fa2d1cdd1116d167631a8d2e8b1723cc6e888ec8b0b22f42be8c5688a315ec228457390fa2834439447588ea21522b7c899112e2964449455d898e38fa2acca37147e28ec51e8557898e182423b8cd486af116c1ab431780460c5a2a8c0d713d9152601780e68a6b27940a5452b82da14ac43a4533838a039a298c58f0a5f003c04f4305861a0c3c182452d800e092203ac02d00e914ae0b786d68097012c09c8299027e39f2290c0030e5114762548bc08a230a7c20843ff894e35b20eec4a91b0d06be27d830f03ba06ba1fcc3ff07f1140638d869689fb10bc00444f9929a134e0b88884899323dc74c8948864b000414e8324898b00d401e83b688c311842588692835f0c340d744b3896612ee1fb8786896712cc1fa885c8967218c1fd885688eb2964413405588ea015224dc8eb03a224aa165c2cb1c3a24f41668916859724ac4a782d712310b0e24d82cb11d20b0c473449b925623ac169891888d311a4162c49b058a0b3c49e449b91d20b2447e42cb858a0b2c48b4497890a16842d188f087e30fc44304485931623f42d2897288d323ac49582db129d119645f83cf1301118e304876888a31324202444b90da168c4434429885229ac2bf8a60876b21641d783b5006e0cc42738566886b13a427a8594885b0c64516428b851627ea214c57d0b06297a17bc3b3076212dc17b441f83d62c4220bc503057d0f7e274862287af0f5c452858311350f5e2be857f113904860908198879f05342d843cb8bb233621e1c54315e50efe0c480bb025a155a1dec26319090ee6265873e833f16840cf438d8216132c37f4387898e267a1a1c08906850e0e1578d00867b025419e437f83d618a218bc507062d013e176804e86fb003c2a842af861a0aba1b5c0d708590da600489448627121c189436786f20dfa13bc6670e0504462348110809f0e4402741a18a3e09da0bfc17f03410d8607e8a02868f09b439f42fb81720bec3ae433d882a293a17fc11f0e920bfa157c4eb09f60aba0fdc2f90b7a02e40fd433b8c6610d2195c9e117e90c6e0c4840f01110c4e08380c2860b0f440c442fb82fe060410b42f78aca1652179c34b19c50abe05a830f1b5e0622146c4cf1851095e67f864e848f0bcc51c420f8dd60aba100c2f902be01640c480be82bf0be40af80c708de05720fdc6990d2e11bc5044073805601cc04d41dd8b8a06242e141c98966055a08ec4a902ad031605d833c810f02ec3b540139b32031400e40098012021c45e8933002625844bc81dd023a25ec4fe8299001e25d44be8dcd1c12209c260847d0cb6393208ec979001224cc0e4891f04ae25d2043c08712ea0774007811c83bb25dc4ba801312c20fd4260897908fa138439a8725039207ec48f4087810e07744134087801208044ba897b002625844bc8d1112aa0fbc60e87350e4a0724043420192f6004c4b08977001225e414c829f123e242c31a860b16aa25d20eec16912e9072614c8008826b103c72b412780d639c2043c91f0002091a029c38d18990026499897500a6021c43e897b001214ca043c97500a60d44009896112f625e44bb83e70e6231ec043813512fa22f432d863118e235444fb8d631ab2247c16088f312da167c0ee812b024d021e4fe808680a70d44009896112ea0724499897900a6242c30585471a6225dc350897c80a724cc43e8975002625841a88291123e059445e805312f218d40098961099225dc1fa87ef0a82083a0eec01312c2292c1c8896d11e60b6c22541c992ea0d4443e893312f20774485860b138e18ac6988087123e18b40e4897c83bb004c4b081dd12ee0a4448f8165117a014e6f689610ece1dbc63d873918e239740b7897d12da014c41341dd802625841f387350e4a0a4448f8707041d07260958c9a82f314fc39d413592fa393c4bc4013870a25d44b08933002625dc18281350402247c0ee8179117a25e4146897b1c8a23cc0e886e303910a3609a820105f505e64fe828d12f504d643e8087026a080448f81dd002625dc3e087c313fa0bc44bd84c312f218d40b78827092a05e43f783fb07d225544b68215863e392a0bcc7c10f8614fc0bc8954840308044a281d706260854100894503ba004c4bb82f7011e08b44794313904e08040b98944842b0854100c299010e004c4bb81dd19a225ec3e087c30256080424a83b91c0e2ecc525831f11e602944b68a5512aa169419b8db318390806413816f04010776009897703ba0c1611b894483bb004c4bb897d03ba247c63887790e4a25e423e81fa83bb077443e897d0cb6004c4bb8305128a0b244bc847d05361ae446c430583ba080614c887c83bb14cc100813503ba04ac4be865b002625dc3e087c305d2381c5d98a4b0d66056447980a512da0c7c16d83e914ce2552100c47f12fa004c4bb891f02e225144bc820118e1077645e8305010e0a640ee430592fa22f416e891f18e21df404381690d8a209c3b080a512f2004c4bb8c710ef21c9423e870711b201a407283d90826) (ReplayFast.packedGroup 6 0x221a0ebc079127a031403c8295129e29d409582e9110e11fc0b7815d106202ec10a8972818b03140eb81fb126e0c0416682d1077a24941e788b0877b1944261863718f22dbc3bb8c7508a205ac1c38584859b0dc448b8651098618dc63c82cd16de1ddc0b98c7506a6101423e85e1113d0dc60b8887283f701e449e81d780f203140fd81d7077a261c3e787cd02d623041648a5902e625dc17b882a83af031403c81fb00f20dc416484c302d6195445888c30c6e11f452c8b6f0a8e0e1c0eb4371859205cc1b889250f4e1ea440d85b902e20bdc43843718592130c0b9865502e218dc6388b6f0eee31d46bd840504760d4c23e85e10ee50d4e4ad826b105908ee180888310ee1b2c6e8857283f7262c11d817111c60a8444341e988aa21ca0d4cab3118103160628371126e01e40fd40c5818a01e4261837107960f6c0d4892318e21ddc1a98c75110231b40f48ded12c906a623e86550986151c23182150c1a1d9c3b78c7b0e72393c6ac8ca9135a26bc2cf81a913550f6e4928c710eee31d4306898687970f2c14f8886879704bc53a4371818a0426257894a818b01e40628109126e07ee26181fb06e2194449c863108fa15f420287670ede1db463d87390e4a1a1c27085d90c990dc614f888c83f724f449c89170ca211fc26186370afa10143b3876f0eda31ec39c87250d0e0f2c2704109925603161ed865500f2130c084892312320a7449480c5124a18c423e854703f6204441f88490a8207a433640c58caa013c492863108fa151c30682150ece31ec4fb868713e627c42cf80c482130f6c32a807909860dc414e846108ea31c43bb8c7518da181c4c38e3f0012144402783bf0212220223ac29f114d1186230846398e21ddc63a860c88c3118423e84d888c30a7c454437192920f6c32a80790986253c16b863718e22dbc3bb877d18ea1ce46368d7b08c2181c1b8846304d61ff4084855888c701e444a85a50add118626184e108fa252a1b8c40106e2214c4278dd108e90f6e03c83db08fe118449189290c1a1db446689250e4a3452230c47f08c2118c02784d911ee088446e44d98c1a1d9c3b68c7b0e4a31c44c7870711c5118e097841108fe18340fd87671b8a20c2230c949129e252c468854113450f6e14e82bc877b05c444043b9846e08bc46e439988e62a221c6c38d10fd0bee254845d05f50a0e0a28282871b109c45f438990d20db60b7881286af21cc0b288b286a70594460433b86de2212193c3fb0a7e1fba135c26b1a1d042608f848702120bdc3258b7f1926343c27642ff9cba308c43c8c8f10ed0bde2438109077a0bfa16cc52b103d0856261860d07d2376203cc2bd053e01e20f4c6070c1207a20fdc4c3133218320f4c3b90011030e2ae80088157181c304838d001101e605580c3118a22140f486a100f207ec102c29d11f608844704079918a07a44178079044a23ea0f4c989021710742de822711f5030e05580c310fe220c434887308fa042c44086a105e221cc03c84d910da14046f888708217130c30685470ede21e439c84e1195210041f48877101e329c43d40c38156030c08588c300f223e414e81158442237a085c0c30d4202ac0858115052207a448b88b305e201e41cc88e9053a09b400488cf02fe18241c441e98522142c35081e9042a0bc41cc81cb053a09b4131800902fe18245e38be507b608145f84215915a088414e88aa822b1a840b7881d10260bc403c84d90396205c6f8881a8217030c05588bf00f223d4110829d11b5030e05580c3126a22cc49b816f103a16f450740c38156030c3e887d5130e230c4c0860d08fe130c3b785470e72259c0b784e1195220b41f4895b092a08544b840c38caa02ac26e848305b2130c0b7833b022a1f343e788c1092a0bc42de88f70396074401283530012042c061866f0ede1ce427083d905ee16641838bde85ef042c26580970bd20c9c17b40c38aee160c4b284cb012e030c19383b708ba1c821a9c4c30906182471f876f0e721c7423184e108620f641a9895900ca0db208ac16f0676130c241860d0a8e1dbc39c84e119520fa408a8357044e162c47743878b4622e21abc483098618343b7873909c219541ab41158b7a22e408a88ba86af178c231433b8986120c41588130c1a1dbc39c84e107d220940af8227102d0b664bf88bf05b20bbe2de85fc85b325fc15ac239105102ae055887f11061e5444288730986051432a82b511021a8407c81e910da0b642e786f10dde1bac43c87390ece10542ae866f001215dc6e885f310ee16ec611887a83d31a841778db906ae07a215ac14508fa130c30685470ece1dbc43c80f90dd61ce427083e910f60454436828385b2173a055c0ab150506de6e88008815702ac0b2893481570e1c0a685f50e8a059428586a10caa051408b84dd036e23d40e882d9056a1bbc3628153014a02ac4b7840f0b760a0c72c80e30162118425284b50a9506de3e386a1029a3a0c177835706762484004829d04da09a416a8609036e22d22fec22711e917d60b2897f029a0a74148823311690e1e0b2842683d318b41c38008836f2e940db81e917e6143c5fb45bd853a013a1abc5bd05de19241ab43999c0a373c75943578d4216f41cc82ef1b720cec25383568bd707845ef45e98996187a2f2c72d007d17260e886e28b2308dc11188f68a03))) (q (ReplayFast.packedGroup 6 0xfbc4a186570d95019602282b9002a0e4448c80b9125625240328caf06b609ac3858369129e0b2c49f84b7028e12fc31b807880cb011415c80150722246405c892b0f6221d423f894b0c6a030449f810b129e08040af82f900ca250c0ae815b07d212a418f8a631282277c2bf83e706ee1fbc39985390de60e3c19c410b90ea11fc4d18c710a821df446887390b520f9c20986ca818318d408c847f142a14fc1fd875713461fbc4a7848d02be32ec4a140b7811e0b0402282b9195e09ac1cc8391016e1384398873518f61c940608d51143a0a846c289d681830e4451582a11d6d02de5238a2f149a28a41f18a64814f196c0eb4079808a0ae4657826b0732047c3a4865b0ee62dbc1ec80a710021ffc1e88ccb1a12116200ac07902d6005411188ac802b01e400a822311d1005603c8173016e011403c801502e61644060874b04d6042c111804506fa32bc47988ed11ce23c425f863507c61fbc2a182a11191042e00a88f905420452060c0c1102e08a4074c2a11029030602282c50b22047c657826b04460efc47988f911fa1e7c4768473097e196c318877307de0f8c47788f1099e163c05d864f022d02de111881680f3011415c80790211024e244806b1a1501e602282b9016e01e400a814d008a0ae4657812f04a6033413581450216054c3d8892b09360da448c82c302ea24fc31a86c90d6e03041be869d03aa250c4a08433012612fc6118d290e6203a410740c1808a0ae449582fd018234ec0a181228183011415c81d1023e1e8c17e811f02ba28ac15082d313c627e40604153808a0ae44a54145808a0ae408582271291042e02282b911d502de4758225103d01e614a8015802a05c4111886c802b011415c82d900f2042c05b894f0f6a1ec44a589190cba046431a814506fa1a740ea89431282098c13682ab1a8e24fc02a801506d1051602282b9016e23ac11382d0822f0de42048e9f04ba066200ac689099a328400a410b80f2011415c81630d0a0bf40e58469125623ac48c8df10cf609a407f40c183362ee205bc045057221d203cc045057223ac1108292808b011403c8982815712fc1f1889e80f306f4022894d053e01e402284d280f301144a68079008a2534022820480f3011419d85bd03f6011603c80c1130a011415e40699c5a04d419080bd0b7e01a442c80510435011614f80c1008a0e3402280c1053e24d44c0887f0f8e1f2c414822511ea0c0c14889211b9231c43bb8c751bda258c05580be808b0a7c08580c1016e24d414880cd0602174c0db898110fe22fc49086311c9e045c0a289a30ef21df437286c5050201140a941b785ae0b744d8410b8b7a03044c0887f126a23d431881230286320c08540c1849e06dc0608356849f0a7c15e41b7836e06f618082bc836f0304495829f018207a406085bd11d2088446782530075030606082bc82ff263c4af89731c121c320b0cc711aa22492061ca0b13b9030614f80c3018201e453a40c3857a030c06080790b7a0316443816f1061030e15e80c100f223f4110829d11c5030615e8655098602dc14880c1018611fc0b288b118e21ddc3be836d18ea1ce46f688b902c2195c45d80c5001215744614161916231c43bc86e5115a153414e88b481871954261886910e20514660824f01f21ddc3be886d18ea1ce46f688790cae21ec61188771ba2030c44140c1852202dc06081610b7a05bc176881b0f0220b43c18c71017e37243bb80ab18ea37b44114161816e0a44060810b860e094c01d830302fe072c0de88e711f2232416b89a303622f0a060c4c310e231c43bb877d18ea1ce46f68879018216f4104880f10f60fac61182b1036e21da060c87118e21ddc63a8ded10f20d64303877d0e721e543c88655098621b41278143110611f4175855d01560f640048dd105fe21dc43d83fd06f203046ef880e818b308c72e8386816f03144c180b700f203144c240b7818a042c23280b7018a25fa05bc29f018a24d4085865109ae0314141887f117e260408b80b705ba051431884831c9e05843b387790efa20a422882a50aba1b144b1848d0012054c6e88723014a255c19a83370ed625ba05bc8bf028a0b7408b83ed0dd631ec2e08c71016e1a2c0b081cf1242167c41482e7043a029405e815313750a0e45f88f50ec61bb4141410b818a25fc062893502160a1c06289470592260467d8a590eee25d463a834708a2132c4b14287818a24d408580c5128e21fc4bf8651059226042418a5907aa30244ba877712ae31d46e8845112c5042e062897f018a0bbc15a40c5850e042c06288c502d62532143c079018a26440628989050e031449d4287821603141b8894d131a0f543be8739050e1f643eb82f704d625ec60c895c86e3031427c810b853e03144c480c506760314085888483f7107444241d787b21dca062c1d7052a03120ebc1fb03ae2204168c1711291075e0fd893703f6104406281a9072204ac3d188f705d2075c16d8def00f216da166c749077e332a10ac215102d08ee1c88a4b11e107ee06281fb052a0dc4148892a83f7075c06281fb052a194416481710986220c318847d16de151c11d41fb818a0a54062829103f50856063882483f721d403c81d70ca20314261847f0a8e155c0b1816f1296250440f86311ba20e4449f846916dd075e03c898b018a01e40eb8171052a) (q (ReplayFast.packedGroup 6 0x2322062c299052e0ba4095815d00ee0e44062822111d1031614c829705d204ac0ae80770722292c2e68365052203140b0891511fa12140c281d1172505861c882e9025605640a1819f0c62048c47b40c591f2089c4c3407783d21c240fd81ae80af003c35181e9018a0d7c32d8709030a2aa41188221105a203c10a847d0c621b8412288230012358403b882100ae2bd2022c299052e334453a8bfb0e8a03e41ab863108fa003c32d81a9008a058411e81e505ba1d5c3af8c7b0e7212646ac83e71176167c19f88b8808b06a45fd80450e8909ae14c833a84d32bfc20a8ea10bee153c35742538cce02aa11acaff142507964e282351165074e0f289388387074c0e18916845723a411588ce8237094c492811b1271075e0eb892905aa231a131c4cb14f1095e23f8c0e849f24dc1fa892e830f23fc0c3890e849b10343fa4237922e191449640e981d212cc42d83f110cd06ce0d98236848b12fc1b0423d89063382074c4bb01d2296c1f98a5e84770e2c60341cb839624ea117cad3159a10bc54840f5820a03d20d9c22f106a0b840d94237909620ec16f8842842724a449e82131229083e414881b103a083c40c423585ba27a2117c2e3036508a631886091c5633ea111c2dd1bb5079649288831b82263a0cfcbb3014a11f431885410c9a28d43ab819f04750586434888308fa39da08dc1e51186263c263811b0c6e32740b0421b8a5a122a0bac17511b5014e02985cb089d07261218ae70391084e4e3898e841f271c416420184022332104c209053a32fa104c201040a221443f886f0a2621ca102c2a311be233c47088cb11b6271c4664201853214320fdc41103f608f441441fb8a820294062847d0cb618c451a864d0eae31ec0cf8d59042a05bc22580c710f5075e16e82d7116107560e182db11cd074e0e188e705b624a20e5c991124e244c6e08884839323ec4e388f88387070c16982e11279070e47482d711f905d64c28983124223d40ba887e837b084c48041b587a20f4c1a08c68835b06b40da824c82d305a44bf41b788ee0f120d6caf5035a2be20d9c84105ca20da0d7c88302de20b20cdc63109a105fe31886510c12114a0bac54d05c21ba467441538a9a0b84372877919f5051614c80f8826b006428a875281f304d407c842710fd04d61c488be8243062405e812080a71a84029412189d606ba05fc2ed017d045e25c84a9060e386208ac7710011042e26f89f903922d62014c029015104261768e0705f632ca025c2a30095040e03e853480ab07ac02a40e9819a0fe2060c015082d012630c8048816f00541ae40b1802a3152055c015057d024e00a82ba80f313fc157406985da281a020c1b30081019600a8a9680ab21941bf402183660082022c54108fa2bca00ac04505720054058896300d202dc657897500ca02ac45f80790cba3a2c490811b1c4e18b423789471352024c1be895700aa25ba05bc045002a21fc15c89471b0602ae032804500d234340554069802a011415c8465008a005415c8947016e011400a8935130a196c15c8947059201a4657826b054225d44ab898111b611dc1e1406980ca02ac0228015126a261415c8947059202c44b187c90f8a199c129887f0182248431b811913020f544d18dc9045e1de43bd850511b61b9438780691a8e167413f896f12ae149c12280550eea184c2d38ea481830e4405540b1808a005415c8947016202de11a8828816302ac0228015057201943e387cb0162070c23240b180ca0114267858f067a02ac20a80150572251c3e387cb045e236c4c082c7117e02e4058825700dd02ae02282b9002a01e64a3822311e9019602282b9002a10ec4a340498652294a00ac07902d6012402282b902c6289469c87970156005403288b700d222ec65788bd097e22cc61187310e6a31ec46183d5118e1a74713862d1a56120429c8dfe8157012403c816b046e230203cc04505720124084406989b6195c190840f026a02f422f84a5096a038c058854a80cb011415c84890126344421b806b02060482024c06502e601e4024822f01d101260228079195e00540348d0d00ca05cc1c8826b009202dc08580c10e621cd463d8725022a02ac0bf82a111c5045648b89390542361446740ab8cb60f54055410b817204b425f89df0f82070a060c47b184613843de83d9070502ae23d8979124a02ac4b840b78e16050c05c812d04d601146578d0d06a6257c49687b712aa254c23e865b0386108c370895080f3011400a80691a1a01940b881730cce094c40788730f261e3c44380b9072221c4117886b1106012443d80791c1621da03cc65b18f21df439c87790e4a1ddc66182c908f633f468f853d0a76308c24980c10bf20aca024c5bf009101a6034806505420ee2034c06502e2220411b8065802a011415c892b00ca0b6440f8caf06d211cc25f80691a1a0a544a782cb1296196c318877307d60fdc4a18209128101a602282b900ca0b6440f8949054208f44684065808a0ae43d887b5002a02e41c880651a1a01e4657826b0706070c034893f07b2277c05b4079808a0ae448c894f0c6e24ac32d82cb002a1ebc3d9866704a621d423f8119129635446e48af30eee1de43be850519861b9439c872704fe149c12280c109c201e41ec893f0b520aaa060c493097e17040e9861280f321d423f84e11846) (ReplayFast.packedGroup 6 0x23f2039c11f008a27f4178820502ba07240de404780360a7c02282391032083c009882f13fa20c200dc12f054608cc10040138d8e050c42640118016011400d8011053e004c3e689371246243c05f82d718e2090c03b88f68027002c008801b0c62011402380730f4e245c00980bf0926048c4734073801618c423e804500e60c9c3db892d017e0b5c638824311da01de3bb81d10fd901ce005868509261244363892d0f56302405f81c2808f0a7c00d847d008a23fc03b8901120a12440bc401180361a1408f814d008a0a7c0398009097e01dc023860f126e248c00889c7131101de47f8901120a196c16b818680e7121c083877106262dfc0a082a3099a16640748073084200bc35281ec808f11f425f860f148608dc6de891a8037047c022801b002e38244c5895f064e12f425f81148037002c022829f002e3824494893d13161f6c4af8915048602fc656832711fa1d5c249849103a20ada00bc9fd0155004e00580450d0a1e9c48b8923123602fc32d81d516dd0046008847d1a3e1d5c63d8c710ebe1ce400482b1002e004c40e840107d624dc498873d07ee24ba009c11f001e0a8c703822b126d004623e8d1f0eb230dc18882f50012004c2218615099a09ec00b811f04961dc46428010802f11f468f875718f631c44594013802611f468f8759186e03dc2d78008802711f468f875718f631c4082810711660046005847d1a3e1d5c63d8c710d0a18d413d811f0f5602fc47481c30d1a353c2cf85ab092224c46eb801307b20d0a005c18909b601dc00884cd00160f743e58045002e1e64141878302de1e542438c04802f002c34f80108017005c00587d503120c343da87990f5a322404380990f761f2c3dc82310e6231ec1ea815f0fb9005e3ea80470f06059c3da400b80221f54005800f079e0c340c4830f001603bc19083bf0f31002e00881a30016005c04d80790022005400d8679001613ac0cb80c2803701dc00884cd0616002c00d8a8514a501e60408079171d020627b801703b1004604580910112020400887d481230244044830d03120c3c0778321077e1f5450c8798812302241868189061e03bc19083bf019a02043ea880304ee1f7a044c4eb0116026404484f70b2602043e787d90f7615ec3568090813301dc126818881231f5427984eb0aaa2734609408b8f061f2c0b980810f69022604087cb00ee0f0412240818f961f6402287d508fa13dc27587a9011202042cd87bb01161f3c1f387350e4a3ae4383848f0f49022e26187d508fa062404583d9081e13843c1873302de024430e8794810301dc0c4830b061e13dc2758080811301dc0c4800b061a005c59480990782021c61887948103132c0f4407781021ed403b87a101121f3c04080a70d5a13ac09084f70b26065403b87a109f618840c4830f042a306c11f85df0af6305c3c48d4d1cf502263e58189061a0c8403c878480ef029c04087cb00ee053c11681e5002300440964077845a053c09087cb031201dc50c87e102e61e2405d812c80ef08b43e5814f03120c3c03b831b081602243048c4081131f2c04e847d01120f64270873318ea2e9c3fb855f0ff101de11681890b76020405380770b3e053c3e5809d09f613ac310830b042a1f7460186d1059e08ea0f2c1730f1900460c4800b0036005c00880bb008e1f920a7c1210f96029c403880d100a11cc0a7880b07ce1ccc63a8d7b0ff5053e3e5878b031204b405d87e282431f540c48121080e02242cf830d029e029c005801b002e00443ec8e21036e1f72090c0810f6a02040c4830d04a6079204ec0a7097e130c40440818f960654040809d0afa1f3a04ec4f7002e13fc04e80a7010213ac2ca82210d4a04840ec84fb0c42002c10a83a706c508560538214844313ec27580a70c42306c10ac0150e090276110808189d6029c0c4800b09ee006c18680170022020410a814f013908560c4830f042a313c3d082250f0508563dc804500121f743c1827f0f5102060ca8189061a142c18d83210b3e1e841df8081008a00243ee87d50f3230c43d4842308e61b441728795093a08a45d4834f0f71020604080a70479065605387d881170624187830d0116085204ec09d0b360a02053c0a70f321f2c34f8194814f09ac05380090fba0a0c005801701321f2c02287a90f0609b4185830f07b20fdc33287ba8507062400584f700360c3400b84eb0022021c0078b290b2e0a066f5821484ff0ff4136c2b10e6231ec63887ac814f1f2c13581890016006c00b80110fba1f5471087b50c6211f425f81730f0602ec1df8391060a0b2c05387ac84d713543e587b504d6057e0c4817302be1e0c3d0850b045b08b43e7426b89aa31ba129c0871a71091663987b4847b13dc2758b290b360852118c47b073908863c182390f9d085600584eb074e1e720f4c44d0762101c2ca41e58f6a1e0c11f87ce835f0dec2b283ae833f182c3aa41618c6230dc3ac8db0822f0f6430484231cd210c409883490a51031631888510e69023e160808f0532070a03bc34d0d51014e029805795d217742f08c1080a7176c2f18c0a808b094c1488299052e0114442898d1276015c174812b083a320c0ae805914960e440a184b900a623ec484899080af094c135804599a20a5c14c8291008a0ba4095815902ba050c08b805700ee0e4406288dd044e)))) (q (q (ReplayFast.packedGroup 6 0x140c02184cf030a23941da8dd50e3e2704221861501ea087c19f84ad01e1005e14f80a1001a025c04a81ab0d7a0a64183805b14e21cac0288017074602ac00581ab0d7a0c1c181800d053e006c14c85030086061402f811119c6018c2b384ef09ea02a43218425090e11c202fc57111c9005e00580a1001a0a7c14c830700b606ac35e872b00a23a9c04a809700360394026820b0702007427284f104662f9c313833106c6005c671827c80b7006c0d58c9f0ab601ac080805f148a06b2025c00b053e006c14c80a10356016c0258abf0856066429b4085801616ca030c08500c1028600780aa813b05b416c409b955a079c53f4085839e030c513800903be2edc5d5842f16c901865f28b6b085e2f62012c02503c229f2006c09b001a0a8c050400d801a02c44ea8c4b013602740428015025e325c0878275019609ec1818307038a016407c80df01ce018436e86c1083202f41e480af12fe019c19540af825e29d40d4816503861ac44564061801a02c4097827500c20c0c02c80af0851032e04d8061052e248c2bf891c8163026c000809d002a003457f8a53015502be0b285c306dd026e0308015001a29a44e186bd060e026c00680150d7a29a404e806115fe0214057800907c2029a057ca53088a121c1eb40a783c6290403c842f14a102860508060813b003462182a300c20274050c8790afe220204ec00d00c2015600a89d10a3e027404c8054813b29b4017801513a2026409981e303d62b6204dc41f026607ac56f4099988606ec0008a6d000e00144db801510b2076c2b8803f1cca19fc2da814b080502265eb8bd117762bec5ed8089166100861aa802081172ce40f08bca80c300340428307015600541818bf90116026412086bd00c1026657f8c0100020a8c0e381c50376294c6098c9716062f140448b4c8117005457f8c01188627440ce81c703762d345818c13178a0226069835503f20082030c5eb1699009e5188b68801b003400a8503121e1f4c042830300760c1c4198bf9044e08cc11c89bf107a27244e589cf009e34dc4ca80d902a100360458061011200340428015015602bc1838c550d7e180c34184cd004e0a2c12d8362811701840428063860e2392030c089001a159c27a80af016100a61838832801b0214006879d001a021400a83070d7623940c2808b192e0a641518062801b003403080290111022e12a89e68053159c03f80150052115c25080a10d9a02a2014c0ab001601fc2b38dd510b2027c05780290296013c0848000805300540144089860e02144194061801a19d4055400d810a005405583070956022c0308425099a1a0c2b88517090e0c0c006813702760a641518e7d035a0222030c08b010a02ac18384ab002a194c0ed857109ce13bc34184a3021e044c030813d026e04ec00082991cfa269a045c307010a022c0c28b6502aa1dfa045c0ab0606010c183808b099a3244221868308ba15c46358089052e2dd404d8066811702ac1818307000202242b88683095201840458c8317f5022e05583070606000404485710d0612a40308bfb0bca056a030c00100c1022618c8bfb00c30a6403040858016005400d85990a6e0c1c33b86810cfa140c04280890ad22db4757885918c6397c51685970fe6100c00680050a1e276c1f280bf0012194c181800101160a6443f80fd01322a3401889ee8117069c0338b8304be2dcc0d880628113022414c8089060e005415188890186022429b82a318a2005444483030b32280404283070036027c0578203034e022c033811f009e0b34128408b802a0e4a044c08b010a1664281887f011202660c288da811300540458889013202242cc85030cfa1a0418380c3019600241a880fd04c2183c3a2408b813202142cc867d0d0200541818001052e010c04580cb00ce2c6204cc0850b32023e4fe850312fe24d443f89851b8224845d98981044e23d414b839103f6236a042c015011e02140008888810b023c0048015008a166433e86810cee0c1c29b80990ad2397c51685970fe6003404286530a320c0c00081a7043e171c11784db13dd0266048808f002a37e4022824b0b32140c183809f18c6009c18180010086026404d804f03862dd204dc35703ae2dd204cc5990606010c0478009011213040228503060e0054008811b0726183c70481d7049e375a047c5990cfa1a0433b83070a6e1094045808f0886127c1e6843f0ad2158c04c809f0e22351403582a3060631440fa821d14e2232204cc5990d0219f433b8307011e127c21f85690116024618380c2811f1664340867d0116005418380db019628b4061408b88f21d3a044c5990a060c1c6fc801512ca258c49780450496247412180891c8a25ac16b830317d5022611388ee810307ac59040799c622cb203bcbd717b605dc5dd407382861b1a00dc01b0125011e0aa832280370c1c18180ab0a0606041c9801b030205f441c82ad0f55006e0c0817d03062e840ef8bce802f129c1a54013815604640978171035210444a489fd131631c46df8779121e1b9414e88dd009e153447b4011808a0a7c00889371246261c48789c7002626244fe898a802300441518233119d004600d829f002224440098017131d0046151801b053e047c022847d002212240238d0f1c0e322c0858073011e01dc32d8af3002615044654077844e) (q (ReplayFast.packedGroup 6 0xa2022c03d00ae011404b80d9015600545368aff08920bca022c01d00c205f402680570b9a004424b85c4807b05f42ba8051007a04a405780cb151d00f601e8035151d00f62ba805102ae00f425c817d00ba02c406f83a5008a0a740cb4045802e015c1c2851f031a338c01d804500b5017601380aa807b12dc254803d01ca017442f8d650a360eba030c17d009a007420480bb06f2021c12e81b50aea014401e846d02390136176800b009a01a202bc30700ad011602281d31221016e1c2803b1301015e00e86aa80a7014c2ef805680b313bc1bd806480a302540a4808c803b105400e8051012a038a028c41502fa007402c80af01c601440ab8ddd10be1472028c41501c602540284059806a00bc07040518aea01ba00ec051003a0eb420a8533003a01441d6851b082a35940734051803a132c20a80510752217c74d8a5680a3016420a80b302fa01440424059803a12a420a8aff07661abc62384e70a2a023c2f8401d80b200740038acb028e10ac05d80b9082a05f426f885f032606bc27285150be217dc0448062803b10540be80b3019602b42a4801c80b3018402c8415038e17c202cc0ad016605f402c841500b6018403e84b7011f02ec05c80b3082a05f457f826907660214357812509ca0564044c6910ba101f620a8aff075d016e05680b30ada15ac02d4061882a018422485491bc1018605680b302fa01660c5805880b7137c577803d82fa0074065803d0761016600e805184de099464240418a0e0d54020401396762c4412c8b5080230144008806111810046028897f002222040228923130e004c49b4051929200544bf8171110201444bf882b02d6230402c83910536132202cc05112fe05ac4608987121e262c41587cd1246016402d87790e4a0c744bb82fd0189018654a801700c101ce3a1821880c305a4415405b98e224da02cc70b00e624da028c17312fd013e13c8234809307e43a84031865e005c5fd4027802a140c027803110be22246238c9f0322270c0c78a6913d6090410d84e5000601240d38009014e009c18181f1006f07840444031802a013c0188017055100c60278037060e0054197805100622704061405181f2005400d83070116279429080510ace29dc27384ef09ea0c4c31380bc80a32794281818501f20c1c472808b016e0c1c00a867d0756098c004884700c100c62818185060e026c41980c3002a19dc33e8681145a27bc00287e90061013e01b8145008a00dc00b800f17f608cc4bf404d812e018a01bc05b011602dc027807d002a311c4fe801b060e00dc026830300b2032c028808f0cfa289c1d58090811f070c07f408b8a5e0032026c0150036000c290830300c500de027805b008a2ecc14c8037009a07f4558808f060e14c42f740378116320c2548bb305d204ac027805b002a006c147846b0c7602fc007809f0a4236442928037015102fe14c8045011d022e02d8bb306d6320c0a384b9095200540228c47060e315435f828509e21a0c2988c510e56236a027c05b009e027c1768059060e005405f808b18aa1afc32f8ce2817f016c03e804f013e02dc00a801b001600cc01b8c47060e19f4513809180c20022045c05b00fa005400d800b0066311c183850305161aec12a88e480fb005400d8dd50ace01fc005804f09de357c001807d007d016e281801500b6217c4448191031e29a44f5824114a613a4003800918aa029c045802703e209640f08a4080b70c1c048805b106501f61058bb3034d016e21682ed1cbd01464f280331abe3644086807d0fe1012e10681c10bdd00ee01d8051017e012c4c1865100b6005c43f88bf09060a7446d80cd12420b8c6ab8a5915e6181c0048543191e255a066c29100b502fe02d80170b7a0a4414e81748017002c05f40cb80160662062c00b087102f6005828c8163002c2bc40af801633fa054c00b06cd0286005849480db002c373406b801601b2032c00b1849018e00586b280bf002c1b9401d8016007202dc05b0096005c43f890d1b8224d202dc01710fe2434005804b1306006c305819b12421d6463a866b1d3a15dc4bf841500b622fc0798c83012e077202dc483044624d2028c015002e01140e5804b002e01146d28670809726444c28015008a084a01dc96b12d2258c028804b02ca259445c805b0012002c02286310ca2067c084891d11de054c01d88d480b7182421184c309060334062816104ae16bc17a811707b203ec0988529036e05fc1dd85810629014600b88788097174c006402991ea23f447b858d11e1005e1518029002e04bc028805b0a06237410088df002222ac31a805f11c60b8c025876518ee1a3446484910b420c9c46b812711a5012e00b805b053e140c097820111be0144014847d11ba18d400d87790efa1c9439c831d19560f9c004804b11a5017e72288cf0b92232202dc12f002e0822028c01711b5012e08088d48053005c007812f0411005e0558503030a028400680170b121a0433b829f0356222414c830700b62aac5d88aad036206e43a68b8b15ea012c0614017860e005c41980a1053e0a6400b8029001a0c1c0d5885f188601944e1819104c613941c08135046609f2014c307001a06ac267802910be0ffc70c401780160c1c18180a1001a0a7c00d829903561af404a801700d604ec09f813901ba16b4665842b0156) (ReplayFast.packedGroup 5 0x133414b803d0606010c42c801f002a0154029807f0ace1c7c6ea857109de338c00186cf00460e7c22084030022003c025803f02050046615804d0021008e2f98c2b0045014e00a80ab099a014c02ac85915fe13141db807f1c6d014e00f8832809b007c014804d13c22fb412a8bb0809b2dec5be85d516f101062548c5c8077043c64780748073028400e40338df60002010c0350665007e1838092802720cc010801f169a01045a7821100f600540178b09167e2bfc019801303fe2d0c0cb851516920cb40dd803b15bd00860f581e117be00a40178c1b004200e41338054804307ac00a8aff1802065c0c7851518260cb40dd8b0300422f12020c833003e2d342eb8561002a00a40178aff16a22d0c2848309006606ac009819709d214541388b491676148c0bd85f90a8a138c0e2860f0dee0c5c56f4013805200e40094033805200540c786690027099c009400980520024308860f1319008e02980108017024c001c0ab0cfe19e433e827300360c0c7228003004e20cc00082a3052e06940198c9718be10f430c86150a2e002c07689e5004601ac00880410726019c0eb83568083076c61680410b620132011c02705460c0c007806d016a357c2a981c1043e086407c80c710b20edc011405597de09645bd40238092106c2f9402181a20084113802280930124055404f863203e2024c0490ad2076c00a8345004e0a8c06d800080930034024804f0b0e02aa024c3070092030a027c0a3002a11e428d888915fe07342cd4049811602aa01bc03701f1010627380588047008c020403b8ea22c9a017c0030125007e1038b348007310c0e381bb003e00140018a6d005e005457f89d10a3e05f4303800106060a5c21280ab0cea19fc2da80430132115c22e840302b203e43a2800f01be039c00683c707b20e1402c89b300e607bc2cf803b10fe019c02a8b01167a078403b403b8e2a29d201bc03b0e89007e62182a30125001633e80aa800729b401780050006005457f89d1188612a425b84b9003e19f475781a10bf60f7c21a83b106ea17b42f38415080e0af400a8aff060606ec14b80010432013c064845d019e05740d98392803f024c02b85d3013229b4017801f002a2bfc4e88c430376071c181803700922b745a08b25168e0354020404983c6020403c8b2b165e012456c403783d600da02bca6d095212dc262800d012501460ff81f316ad0116014867d0cf60112026cad10bb62b3a023c3a1072901160238ba117e2096c5b8403d802a2702014c029002a030448140298602024a00ec09302fa013400e8015142d007600e817d009a018401e80a5008a132c0088009044e))) (q (ReplayFast.packedGroup 4 0x440178889012600cc024400b8126002c151805c8017005404e89e518be002c0098029049201140554029852e0172005c09f0d7a00d419240058006005400d801f005200b4015809306060e4c1b5805f00a200140c28031037e0a8c01b4005812600b401d8013003e002c002804907562eac5b283ad144e13f45db40138006007c472801314f500ee00a8e8c805b000c00f80150059002e001801f002a002c016c32d0185002e09d801500160a9c0b1813b18be03ac087802d01da091c2ba874701ae15441448c5300e1002e00a813b18be000c00f830306d615d41c980510076002c0fb403b86d6000c00f801506060e4c028813b18be15d464b803b037e00de10b81f68047000c00f80c2803300546f080108027007c5084011803e004a004c9e1182a175c60940038126000c63180031d5e005418180111cde008c08780011a7604ec01386250012007c00c80308047000c00a80111cde007c04d80030092132c212803d13dd00461818003007a0124757801f00ba0a8c00080110d2a00dc011403d8cee02aa01bc049070a115c26f8c930cfa00da011c5690092132c212874c8023132c212845b08ce0e5c2204003803e02ac02e8303054600042668003001a003c0088683009e15c2008c01f000602ac045802f1065000e055805d0002) (q (ReplayFast.packedGroup 2 0x39c0618677008e37840418007029627f400e40018156002c007800d099e009c00b8015012e0024009839b0cfa0eac33b80010e02111c07684028013002c055800f001a025c2678017002a006c00f89d108921abc57f8021007212ac02086831142139425884b5152a2b1c004400b8016008c00580150032) (ReplayFast.packedGroup 0 0x9300160014001801f002a02ac007800d000200440128ac501be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22062 : (runProg 6 (evenMask 217) (s22062,get4 s22062 0) p22062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h64 h78 h88 h92 h93 h94 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22062 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4576,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1157 24),(R Z5587 u93 93),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2069,(R Z7829 u64 64),Z2069,Z2069⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4917 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1385 u28 28),Z6110,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u43 Z2250 43),(R u94 Z3204 94)⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5116 u14 14) u78 78) u93 93),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1625,Z6859,Z1625,Z1625⟩,(R u113 Z2521 113),Z3652⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),Z7400,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u22 Z2752 22),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4759 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z5659 u93 93),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,(R Z2101 u112 112),(R Z2993 u124 124)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5044 u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u92 Z1453 92),Z6330,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u109 Z2313 109),Z3299⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1771,Z6946,Z1771,Z1771⟩,(R u113 Z2558 113),Z3716⟩,⟨⟨Z983,(R Z5224 u93 93),Z983,Z983⟩,⟨Z1983,(R Z7443 u64 64),Z1983,Z1983⟩,Z2795,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1226 24),Z5768,(R u24 Z1226 24),(R u24 Z1226 24)⟩,Z2203,(R u107 Z3045 107)⟩,⟨⟨Z341,(R (R Z5069 u14 14) u78 78),Z341,Z341⟩,⟨Z1572,Z6442,Z1572,Z1572⟩,(R u45 Z2331 45),Z3462⟩,⟨⟨(R Z613 u80 80),(R (R Z5149 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u107 Z1827 107),Z7018,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2646,Z3793⟩,⟨⟨(R u92 Z1024 92),Z5328,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2018,Z7544,Z2018,Z2018⟩,Z2828,(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R Z4878 u112 112),Z178,Z178⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5830 u112 112),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u107 Z2233 107),(R u109 Z3139 109)⟩,⟨⟨(R Z402 u88 88),(R (R Z5086 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1590,Z6749,Z1590,Z1590⟩,(R Z2456 u64 64),Z3572⟩,⟨⟨(R u16 Z782 16),(R (R Z5166 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1879,Z7197,Z1879,Z1879⟩,(R u49 Z2682 49),Z3864⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),Z5378,(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z2053,Z7630,Z2053,Z2053⟩,(R u24 Z2856 24),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z5608,Z1167,Z1167⟩,⟨Z2079,(R Z7836 u64 64),Z2079,Z2079⟩,Z2958⟩,⟨⟨(R u65 Z237 65),(R Z4991 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1393 92),Z6160,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u107 Z2277 107),(R Z3234 u64 64)⟩,⟨⟨Z501,(R (R Z5120 u14 14) u78 78),Z501,Z501⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6900 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2527 49),Z3675⟩,⟨⟨Z907,(R (R Z5188 u14 14) u78 78),Z907,Z907⟩,⟨Z1949,Z7409,Z1949,Z1949⟩,Z2768,Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1206 24),(R Z5669 u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u109 (R u107 Z2140 107) 109),Z2997⟩,⟨⟨Z317,(R Z5055 u124 124),Z317,Z317⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z6345 u64 64),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,(R u109 Z2317 109),(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u107 Z556 107),(R (R Z5137 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1777,Z6960,Z1777,Z1777⟩,(R u49 Z2588 49),Z3722⟩,⟨⟨Z988,(R Z5247 u93 93),Z988,Z988⟩,⟨Z1987,Z7472,Z1987,Z1987⟩,Z2805,(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4841,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1301 u93 93),(R Z5774 u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u43 Z2211 43),(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z349,(R (R Z5074 u14 14) u78 78),Z349,Z349⟩,⟨Z1576,Z6618,Z1576,Z1576⟩,(R u45 Z2337 45),Z3471⟩,⟨⟨(R u109 Z659 109),(R (R Z5153 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1838,(R Z7030 u64 64),Z1838,Z1838⟩,Z2660,Z3813⟩,⟨⟨Z1031,Z5344,Z1031,Z1031⟩,⟨Z2032,Z7580,Z2032,Z2032⟩,Z2835,(R (R (R Z4171 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨Z184,(R (R Z4904 u14 14) u78 78),Z184,Z184⟩,⟨(R u94 (R u92 Z1344 92) 94),Z5858,(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,(R u107 Z2237 107),(R Z3179 u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5104 u14 14) u78 78) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1604,Z6779,Z1604,Z1604⟩,(R u113 Z2508 113),Z3579⟩,⟨⟨(R u16 Z786 16),(R (R Z5170 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1884,Z7223,Z1884,Z1884⟩,(R u113 Z2714 113),Z3874⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),(R Z5410 u112 112),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z2057,Z7708,Z2057,Z2057⟩,Z2872,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1190,Z5626,Z1190,Z1190⟩,⟨Z2087,Z7843,Z2087,Z2087⟩,Z2965⟩,⟨⟨(R u22 Z263 22),Z5013,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u92 Z1440 92),(R Z6230 u64 64),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u45 Z2300 45),Z3246⟩,⟨⟨Z509,(R (R (R Z5124 u14 14) u78 78) u124 124),Z509,Z509⟩,⟨Z1731,(R Z6916 u64 64),Z1731,Z1731⟩,(R u113 Z2550 113),Z3688⟩,⟨⟨(R Z931 u86 86),(R (R Z5192 u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1965,Z7419,Z1965,Z1965⟩,Z2777,(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4767 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (R Z5746 u93 93) u112 112),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,Z2176,(R u43 Z3005 43)⟩,⟨⟨Z330,(R (R Z5061 u14 14) u78 78),Z330,Z330⟩,⟨(R Z1488 u30 30),Z6352,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u109 Z2323 109),Z3339⟩,⟨⟨(R u16 Z566 16),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1781,Z6967,Z1781,Z1781⟩,(R u113 Z2605 113),Z3758⟩,⟨⟨(R u24 Z996 24),(R Z5253 u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1991,(R Z7482 u64 64),Z1991,Z1991⟩,Z2816,(R (R Z4150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1306 u93 93),(R Z5791 u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u43 Z2224 43),(R u45 Z3108 45)⟩,⟨⟨(R u16 Z364 16),(R (R Z5078 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1582,(R Z6708 u64 64),Z1582,Z1582⟩,(R (R Z2381 u78 78) u112 112),Z3500⟩,⟨⟨(R u16 Z732 16),(R (R Z5157 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1847,(R Z7036 u64 64),Z1847,Z1847⟩,Z2670,Z3842⟩,⟨⟨(R u22 Z1044 22),(R Z5352 u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2044,Z7608,Z2044,Z2044⟩,Z2839,(R (R (R Z4178 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨Z189,(R (R Z4909 u14 14) u78 78),Z189,Z189⟩,⟨(R u92 Z1348 92),Z5972,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u107 Z2241 107),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5108 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1608,Z6789,Z1608,Z1608⟩,(R u113 Z2512 113),Z3596⟩,⟨⟨(R u16 Z796 16),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1888,(R Z7247 u64 64),Z1888,Z1888⟩,(R u113 Z2725 113),Z3879⟩,⟨⟨(R u24 Z1149 24),Z5524,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2061,(R Z7732 u64 64),Z2061,Z2061⟩,(R Z2889 u88 88),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4755 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),(R Z5647 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2096 u112 112),(R Z7850 u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2989⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5020,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u92 Z1445 92),Z6306,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u45 Z2308 45),Z3262⟩,⟨⟨(R u43 Z522 43),(R (R Z5128 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1756,Z6938,Z1756,Z1756⟩,(R u113 Z2554 113),Z3710⟩,⟨⟨Z936,(R Z5197 u93 93),Z936,Z936⟩,⟨Z1976,Z7436,Z1976,Z1976⟩,(R Z2784 u86 86),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4773 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u22 Z1217 22) 24),Z5757,(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,Z2195,(R u107 Z3037 107)⟩,⟨⟨Z334,(R (R Z5065 u14 14) u78 78),Z334,Z334⟩,⟨(R u94 Z1558 94),Z6426,(R u94 Z1558 94),(R u94 Z1558 94)⟩,(R u109 Z2327 109),Z3432⟩,⟨⟨(R u92 Z599 92),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1807,Z6988,Z1807,Z1807⟩,Z2628,Z3762⟩,⟨⟨(R u24 Z1008 24),Z5288,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1995,Z7493,Z1995,Z1995⟩,Z2820,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,Z4869,Z164,Z164⟩,⟨Z1317,Z5803,Z1317,Z1317⟩,(R u107 Z2228 107),(R u45 Z3119 45)⟩,⟨⟨Z383,(R (R Z5082 u14 14) u78 78),Z383,Z383⟩,⟨Z1586,Z6718,Z1586,Z1586⟩,(R u45 (R u43 Z2395 43) 45),Z3563⟩,⟨⟨(R Z773 u80 80),(R (R Z5161 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1858,(R Z7169 u64 64),Z1858,Z1858⟩,(R Z2678 u124 124),Z3859⟩,⟨⟨(R Z1091 u86 86),(R (R Z5368 u93 93) u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2049,(R Z7617 u64 64),Z2049,Z2049⟩,Z2846,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨Z193,(R (R Z4913 u14 14) u78 78),Z193,Z193⟩,⟨Z1353,Z6012,Z1353,Z1353⟩,(R u43 Z2246 43),(R u94 Z3197 94)⟩,⟨⟨Z469,(R (R (R Z5112 u14 14) u78 78) u124 124),Z469,Z469⟩,⟨Z1618,(R Z6805 u64 64),Z1618,Z1618⟩,(R u113 Z2517 113),Z3633⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5180 u14 14) u78 78) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),(R Z7286 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2742,Z3883⟩,⟨⟨(R u24 Z1153 24),(R Z5541 u93 93),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2065,(R Z7814 u64 64),Z2065,Z2065⟩,(R u49 Z2902 49),(R Z4532 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4584,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1158 24),Z5590,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2072,(R Z7832 u64 64),Z2072,Z2072⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1387 92),Z6112,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u43 Z2252 43),Z3205⟩,⟨⟨Z488,(R (R Z5117 u14 14) u78 78),Z488,Z488⟩,⟨(R u94 (R u92 Z1652 92) 94),(R Z6880 u64 64),(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,Z2522,Z3653⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,Z7403,Z1939,Z1939⟩,(R u22 Z2754 22),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4760 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R Z5662 u93 93),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,(R u45 (R u43 Z2103 43) 45),(R Z2994 u124 124)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z5048 u112 112) u124 124),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u92 Z1456 92),Z6332,(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u109 Z2314 109),Z3305⟩,⟨⟨(R u107 Z548 107),(R (R Z5134 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1772,Z6954,Z1772,Z1772⟩,(R u49 Z2576 49),Z3718⟩,⟨⟨Z984,Z5234,Z984,Z984⟩,⟨Z1984,Z7464,Z1984,Z1984⟩,Z2796,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1255,(R Z5769 u112 112),Z1255,Z1255⟩,Z2204,(R Z3047 u124 124)⟩,⟨⟨Z343,(R (R (R Z5070 u14 14) u78 78) u124 124),Z343,Z343⟩,⟨Z1573,(R Z6446 u64 64),Z1573,Z1573⟩,(R u45 Z2332 45),Z3463⟩,⟨⟨Z618,(R (R Z5150 u14 14) u78 78),Z618,Z618⟩,⟨(R u107 Z1828 107),(R Z7021 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2648,Z3794⟩,⟨⟨Z1025,(R Z5329 u93 93),Z1025,Z1025⟩,⟨Z2020,(R Z7545 u64 64),Z2020,Z2020⟩,Z2831,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,Z4879,Z179,Z179⟩,⟨(R u94 (R u92 Z1334 92) 94),Z5839,(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,(R u107 Z2234 107),(R u109 Z3143 109)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5087 u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1591,Z6757,Z1591,Z1591⟩,(R u49 Z2505 49),Z3574⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1880,Z7198,Z1880,Z1880⟩,(R u113 Z2708 113),Z3866⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),Z5381,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z2054,(R Z7631 u64 64),Z2054,Z2054⟩,(R u24 Z2859 24),(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4712 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,Z5617,Z1186,Z1186⟩,⟨Z2081,Z7837,Z2081,Z2081⟩,Z2959⟩,⟨⟨(R u65 Z239 65),Z5001,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1394 92),Z6174,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u45 Z2297 45),(R Z3235 u64 64)⟩,⟨⟨Z505,(R (R Z5121 u14 14) u78 78),Z505,Z505⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6902,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2528 49),Z3680⟩,⟨⟨Z923,(R (R Z5189 u14 14) u78 78),Z923,Z923⟩,⟨Z1955,(R Z7410 u64 64),Z1955,Z1955⟩,Z2771,(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4764 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1208 24),Z5671,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u109 (R u107 Z2141 107) 109),(R Z2998 u124 124)⟩,⟨⟨Z320,(R (R Z5057 u14 14) u78 78),Z320,Z320⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z6346 u64 64),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,(R u109 Z2320 109),(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5138 u14 14) u78 78) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1778,Z6963,Z1778,Z1778⟩,(R u113 Z2602 113),Z3733⟩,⟨⟨Z989,Z5249,Z989,Z989⟩,⟨Z1988,(R Z7473 u64 64),Z1988,Z1988⟩,Z2807,(R (R (R Z4146 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1302 u93 93),(R Z5779 u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u43 Z2212 43),(R Z3076 u28 28)⟩,⟨⟨Z352,(R (R Z5075 u14 14) u78 78),Z352,Z352⟩,⟨Z1577,(R Z6649 u64 64),Z1577,Z1577⟩,(R u109 Z2360 109),Z3493⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z5154 u14 14) u78 78) u124 124),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1840,Z7032,Z1840,Z1840⟩,Z2664,Z3820⟩,⟨⟨(R u92 Z1035 92),(R Z5347 u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2035,Z7584,Z2035,Z2035⟩,Z2836,(R (R (R Z4172 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨Z185,(R (R Z4905 u14 14) u78 78),Z185,Z185⟩,⟨(R u94 (R u92 Z1345 92) 94),(R Z5864 u112 112),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,(R u107 Z2238 107),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5105 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1605,Z6782,Z1605,Z1605⟩,(R u113 Z2509 113),Z3589⟩,⟨⟨(R u16 Z787 16),(R (R Z5171 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1885,(R Z7226 u64 64),Z1885,Z1885⟩,(R u113 Z2718 113),Z3875⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),(R Z5510 u93 93),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z2058,(R Z7711 u64 64),Z2058,Z2058⟩,Z2878,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4751 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,Z5630,Z1191,Z1191⟩,⟨Z2088,(R Z7845 u64 64),Z2088,Z2088⟩,Z2971⟩,⟨⟨(R u22 Z266 22),Z5015,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u92 Z1441 92),Z6294,(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u45 Z2301 45),Z3258⟩,⟨⟨(R Z510 u78 78),(R (R Z5125 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1742,Z6932,Z1742,Z1742⟩,(R u113 Z2551 113),Z3690⟩,⟨⟨(R Z932 u86 86),Z5194,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1967,Z7420,Z1967,Z1967⟩,Z2781,(R (R Z4051 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4768,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u22 Z1214 22) 24),Z5753,(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,Z2177,(R u43 Z3007 43)⟩,⟨⟨Z331,(R (R (R Z5062 u14 14) u78 78) u93 93),Z331,Z331⟩,⟨(R Z1489 u30 30),Z6384,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2324 109),Z3351⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1782,Z6969,Z1782,Z1782⟩,(R u113 Z2614 113),Z3759⟩,⟨⟨Z999,Z5257,Z999,Z999⟩,⟨Z1992,Z7484,Z1992,Z1992⟩,Z2817,(R (R Z4151 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4865 u124 124),Z139,Z139⟩,⟨Z1307,Z5792,Z1307,Z1307⟩,(R u43 Z2225 43),(R u45 Z3113 45)⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R Z5079 u14 14) u78 78),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1583,(R Z6710 u64 64),Z1583,Z1583⟩,(R u45 (R u43 Z2383 43) 45),Z3506⟩,⟨⟨Z750,(R (R Z5158 u14 14) u78 78),Z750,Z750⟩,⟨Z1849,Z7069,Z1849,Z1849⟩,Z2673,Z3847⟩,⟨⟨(R u22 Z1051 22),(R Z5358 u112 112),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z2046,Z7610,Z2046,Z2046⟩,Z2840,(R (R (R Z4179 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨Z190,(R (R (R Z4910 u14 14) u78 78) u93 93),Z190,Z190⟩,⟨(R u92 Z1349 92),Z5976,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u43 Z2243 43),Z3189⟩,⟨⟨(R u65 Z449 65),(R (R Z5109 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1615,Z6791,Z1615,Z1615⟩,(R u113 Z2513 113),Z3613⟩,⟨⟨(R u16 Z797 16),(R (R Z5177 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1889,Z7267,Z1889,Z1889⟩,(R u113 Z2726 113),Z3880⟩,⟨⟨(R u24 Z1150 24),Z5525,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2062,Z7810,Z2062,Z2062⟩,(R Z2890 u88 88),(R Z4460 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4756 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),Z5648,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2097 u112 112),(R Z7851 u64 64),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2990⟩,⟨⟨(R Z295 u78 78),Z5032,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1447 92),Z6308,(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u45 Z2309 45),Z3263⟩,⟨⟨(R u43 Z531 43),(R (R Z5129 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1768,Z6942,Z1768,Z1768⟩,(R u113 Z2555 113),Z3712⟩,⟨⟨Z941,(R Z5203 u112 112),Z941,Z941⟩,⟨Z1979,Z7437,Z1979,Z1979⟩,(R Z2785 u86 86),(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1219 24),(R Z5758 u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z2199,(R u107 Z3041 107)⟩,⟨⟨Z335,(R (R Z5066 u14 14) u78 78),Z335,Z335⟩,⟨(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),Z6430,(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94)⟩,(R u109 Z2328 109),Z3437⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u107 Z1815 107),(R Z6991 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2636,Z3763⟩,⟨⟨(R u92 Z1017 92),(R Z5293 u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2002,Z7497,Z2002,Z2002⟩,Z2821,(R (R Z4160 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,(R Z4871 u112 112),Z172,Z172⟩,⟨Z1327,(R Z5807 u112 112),Z1327,Z1327⟩,(R u107 Z2229 107),(R u45 Z3121 45)⟩,⟨⟨Z386,(R (R (R Z5083 u14 14) u78 78) u112 112),Z386,Z386⟩,⟨Z1587,Z6726,Z1587,Z1587⟩,(R u109 (R u107 Z2419 107) 109),Z3564⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5162 u14 14) u78 78) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1859,Z7188,Z1859,Z1859⟩,(R Z2679 u124 124),Z3860⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z5372 u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2050,Z7623,Z2050,Z2050⟩,(R u24 Z2847 24),(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4914 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z6050,Z1360,Z1360⟩,(R u43 Z2247 43),(R u94 Z3199 94)⟩,⟨⟨Z474,(R (R Z5113 u14 14) u78 78),Z474,Z474⟩,⟨(R Z1619 u93 93),Z6814,(R Z1619 u93 93),(R Z1619 u93 93)⟩,(R u113 Z2518 113),Z3635⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5181 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1924 109),(R Z7289 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2748,Z3884⟩,⟨⟨(R u24 Z1154 24),Z5542,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2066,Z7815,Z2066,Z2066⟩,(R u113 Z2921 113),(R (R Z4544 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4640 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1159,Z5594,Z1159,Z1159⟩,⟨Z2076,Z7833,Z2076,Z2076⟩,Z2942⟩,⟨⟨(R u65 Z232 65),(R (R Z4919 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1388 92),Z6120,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u107 Z2270 107),Z3211⟩,⟨⟨Z489,(R (R Z5118 u14 14) u78 78),Z489,Z489⟩,⟨(R u92 Z1658 92),(R Z6883 u64 64),(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R u49 Z2524 49),Z3654⟩,⟨⟨(R u22 Z894 22),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1943,Z7406,Z1943,Z1943⟩,Z2755,Z3984⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4761 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u22 Z1204 22) 24),Z5666,(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,(R u109 (R u107 Z2129 107) 109),(R Z2995 u124 124)⟩,⟨⟨Z300,Z5052,Z300,Z300⟩,⟨(R (R u92 Z1461 92) u124 124),Z6342,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,(R u109 Z2315 109),(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1774,Z6955,Z1774,Z1774⟩,(R u49 Z2578 49),Z3719⟩,⟨⟨Z985,Z5239,Z985,Z985⟩,⟨Z1985,Z7466,Z1985,Z1985⟩,Z2797,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1267,Z5770,Z1267,Z1267⟩,Z2205,(R Z3073 u64 64)⟩,⟨⟨Z344,(R (R Z5071 u14 14) u78 78),Z344,Z344⟩,⟨Z1574,(R Z6448 u64 64),Z1574,Z1574⟩,(R u45 Z2334 45),Z3465⟩,⟨⟨(R u45 Z634 45),(R (R Z5151 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,(R Z7026 u64 64),Z1833,Z1833⟩,Z2650,Z3799⟩,⟨⟨(R u92 Z1029 92),Z5339,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2021,(R Z7563 u64 64),Z2021,Z2021⟩,Z2833,(R (R (R Z4169 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨Z180,Z4885,Z180,Z180⟩,⟨(R u92 Z1335 92),(R (R Z5854 u112 112) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u107 Z2235 107),(R u109 Z3145 109)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5102 u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1592,Z6760,Z1592,Z1592⟩,(R u113 Z2506 113),Z3575⟩,⟨⟨(R u16 Z784 16),(R (R Z5168 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1882,(R Z7201 u64 64),Z1882,Z1882⟩,(R u113 Z2712 113),Z3868⟩,⟨⟨(R u22 Z1102 22),Z5384,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2055,(R Z7632 u64 64),Z2055,Z2055⟩,Z2867,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4724 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z5621,Z1187,Z1187⟩,⟨Z2082,(R Z7839 u64 64),Z2082,Z2082⟩,Z2961⟩,⟨⟨Z244,(R Z5011 u93 93),Z244,Z244⟩,⟨(R u92 Z1395 92),Z6176,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u45 Z2298 45),(R Z3236 u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5122 u14 14) u78 78) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6904,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2531 49),Z3683⟩,⟨⟨Z924,(R (R (R Z5190 u14 14) u78 78) u124 124),Z924,Z924⟩,⟨Z1962,Z7412,Z1962,Z1962⟩,Z2772,Z4044⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1210 24),(R Z5701 u112 112),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2155,Z2999⟩,⟨⟨Z328,(R (R Z5059 u14 14) u78 78),Z328,Z328⟩,⟨Z1477,(R Z6348 u64 64),Z1477,Z1477⟩,(R u109 Z2321 109),(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5139 u14 14) u78 78) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1779,Z6964,Z1779,Z1779⟩,(R u113 Z2603 113),Z3735⟩,⟨⟨(R u24 Z990 24),Z5250,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1989,(R Z7478 u64 64),Z1989,Z1989⟩,Z2810,(R (R (R Z4148 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R Z5787 u124 124),Z1304,Z1304⟩,(R u43 Z2213 43),(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z353,(R (R Z5076 u14 14) u78 78),Z353,Z353⟩,⟨Z1579,(R Z6650 u64 64),Z1579,Z1579⟩,(R u109 Z2361 109),Z3496⟩,⟨⟨Z724,(R (R Z5155 u14 14) u78 78),Z724,Z724⟩,⟨Z1841,(R Z7033 u64 64),Z1841,Z1841⟩,Z2666,Z3823⟩,⟨⟨(R Z1038 u88 88),Z5348,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2038,Z7586,Z2038,Z2038⟩,Z2837,(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨Z186,(R (R Z4907 u14 14) u78 78),Z186,Z186⟩,⟨(R u94 (R u92 Z1346 92) 94),(R Z5869 u124 124),(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,(R u107 Z2239 107),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z5106 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1606,Z6786,Z1606,Z1606⟩,(R u113 Z2510 113),Z3591⟩,⟨⟨(R u16 Z794 16),(R (R Z5172 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1886,Z7240,Z1886,Z1886⟩,(R u113 Z2719 113),Z3876⟩,⟨⟨(R u22 Z1114 22),Z5511,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2059,(R Z7726 u64 64),Z2059,Z2059⟩,Z2880,Z4421⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4752 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z5639,Z1193,Z1193⟩,⟨Z2091,(R Z7847 u64 64),Z2091,Z2091⟩,Z2978⟩,⟨⟨Z277,(R Z5018 u124 124),Z277,Z277⟩,⟨(R u92 Z1442 92),Z6296,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u45 Z2306 45),Z3260⟩,⟨⟨(R Z511 u78 78),(R (R Z5126 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1754,Z6933,Z1754,Z1754⟩,(R u113 Z2552 113),Z3707⟩,⟨⟨Z933,Z5195,Z933,Z933⟩,⟨Z1972,Z7421,Z1972,Z1972⟩,(R Z2782 u86 86),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4770,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u22 Z1215 22) 24),Z5754,(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,Z2178,(R u43 Z3009 43)⟩,⟨⟨Z332,(R (R Z5063 u14 14) u78 78),Z332,Z332⟩,⟨(R Z1490 u30 30),Z6406,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2325 109),Z3357⟩,⟨⟨(R Z589 u28 28),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1784,(R Z6970 u64 64),Z1784,Z1784⟩,(R u113 Z2616 113),Z3760⟩,⟨⟨(R u24 Z1001 24),(R (R Z5263 u93 93) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1993,(R Z7485 u64 64),Z1993,Z1993⟩,Z2818,(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4866,Z141,Z141⟩,⟨Z1315,Z5796,Z1315,Z1315⟩,(R u107 Z2226 107),(R u45 Z3115 45)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R Z5080 u14 14) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1584,Z6713,Z1584,Z1584⟩,(R u45 (R u43 Z2393 43) 45),Z3545⟩,⟨⟨Z761,(R (R Z5159 u14 14) u78 78),Z761,Z761⟩,⟨Z1853,(R Z7081 u64 64),Z1853,Z1853⟩,(R Z2675 u124 124),Z3854⟩,⟨⟨(R (R Z1089 u86 86) u93 93),Z5362,(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z2047,(R Z7611 u64 64),Z2047,Z2047⟩,Z2841,(R (R (R Z4180 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨Z191,(R (R Z4911 u14 14) u78 78),Z191,Z191⟩,⟨(R u94 Z1350 94),Z5978,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u43 Z2244 43),(R u94 Z3191 94)⟩,⟨⟨Z455,(R (R (R Z5110 u14 14) u78 78) u112 112),Z455,Z455⟩,⟨Z1616,(R Z6792 u64 64),Z1616,Z1616⟩,(R u113 Z2515 113),Z3620⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1890,(R Z7271 u64 64),Z1890,Z1890⟩,Z2731,Z3881⟩,⟨⟨(R u24 Z1151 24),Z5531,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2063,(R Z7811 u64 64),Z2063,Z2063⟩,(R Z2891 u88 88),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),(R Z5653 u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R Z2099 u112 112),Z2991⟩,⟨⟨(R Z296 u86 86),Z5034,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u92 Z1450 92),Z6318,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u45 Z2311 45),Z3292⟩,⟨⟨(R u107 Z542 107),(R (R Z5130 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1769,Z6944,Z1769,Z1769⟩,(R u113 Z2556 113),Z3713⟩,⟨⟨Z959,Z5207,Z959,Z959⟩,⟨Z1981,Z7439,Z1981,Z1981⟩,(R Z2786 u86 86),(R (R Z4128 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1220 24),Z5759,(R u24 Z1220 24),(R u24 Z1220 24)⟩,Z2201,(R u107 Z3042 107)⟩,⟨⟨Z336,(R (R Z5067 u14 14) u78 78),Z336,Z336⟩,⟨(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),Z6434,(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94)⟩,Z2329,Z3439⟩,⟨⟨(R u92 Z607 92),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u107 Z1818 107),Z7012,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2642,Z3765⟩,⟨⟨Z1018,(R Z5306 u112 112),Z1018,Z1018⟩,⟨Z2009,(R Z7500 u64 64),Z2009,Z2009⟩,Z2822,(R (R Z4162 u14 14) u78 78)⟩⟩,⟨⟨⟨Z173,Z4872,Z173,Z173⟩,⟨(R (R Z1329 u28 28) u30 30),Z5819,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,(R u107 Z2230 107),(R u109 Z3134 109)⟩,⟨⟨Z392,(R (R Z5084 u14 14) u78 78),Z392,Z392⟩,⟨Z1588,Z6727,Z1588,Z1588⟩,(R u109 (R u107 Z2420 107) 109),Z3569⟩,⟨⟨(R Z775 u80 80),(R (R Z5163 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1869,Z7189,Z1869,Z1869⟩,(R Z2680 u124 124),Z3861⟩,⟨⟨(R Z1094 u93 93),Z5373,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z2051,Z7628,Z2051,Z2051⟩,(R u24 Z2850 24),(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4915 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,(R Z6098 u64 64),Z1371,Z1371⟩,(R u43 Z2248 43),(R u94 Z3202 94)⟩,⟨⟨Z475,(R (R Z5114 u14 14) u78 78),Z475,Z475⟩,⟨(R Z1620 u93 93),Z6832,(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R u113 Z2519 113),Z3642⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5182 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1925 109),(R Z7291 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u22 Z2749 22),Z3885⟩,⟨⟨(R u24 Z1155 24),Z5545,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2067,(R Z7816 u64 64),Z2067,Z2067⟩,(R u113 Z2924 113),Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4684 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,Z5597,Z1164,Z1164⟩,⟨Z2078,Z7834,Z2078,Z2078⟩,Z2946⟩,⟨⟨(R u65 Z233 65),(R (R Z4920 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1391 92),Z6138,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u107 Z2272 107),(R Z3232 u64 64)⟩,⟨⟨Z500,(R (R Z5119 u14 14) u78 78),Z500,Z500⟩,⟨(R u94 (R u92 Z1664 92) 94),Z6886,(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,(R u49 Z2525 49),Z3672⟩,⟨⟨(R u22 Z901 22),(R (R (R Z5187 u14 14) u78 78) u124 124),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1944,Z7407,Z1944,Z1944⟩,Z2762,Z4012⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4762 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u22 Z1205 22) 24),(R Z5667 u112 112),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,(R u109 (R u107 Z2139 107) 109),(R Z2996 u124 124)⟩,⟨⟨Z314,Z5053,Z314,Z314⟩,⟨(R (R u92 Z1462 92) u124 124),Z6344,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u109 Z2316 109),(R Z3312 u124 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z5136 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1775,(R Z6958 u64 64),Z1775,Z1775⟩,(R u49 Z2579 49),Z3721⟩,⟨⟨Z986,Z5243,Z986,Z986⟩,⟨Z1986,(R Z7467 u64 64),Z1986,Z1986⟩,Z2801,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1296,(R Z5771 u124 124),Z1296,Z1296⟩,Z2206,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z346,(R (R Z5072 u14 14) u78 78),Z346,Z346⟩,⟨Z1575,(R Z6529 u64 64),Z1575,Z1575⟩,(R u45 Z2335 45),Z3467⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z7027,Z1837,Z1837⟩,Z2651,Z3800⟩,⟨⟨(R u92 Z1030 92),Z5343,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2026,(R Z7566 u64 64),Z2026,Z2026⟩,Z2834,(R (R (R Z4170 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨Z182,(R Z4894 u112 112),Z182,Z182⟩,⟨(R u94 Z1338 94),(R Z5857 u124 124),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u107 Z2236 107),Z3158⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5103 u14 14) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1603,Z6762,Z1603,Z1603⟩,(R u113 Z2507 113),Z3578⟩,⟨⟨(R u16 Z785 16),(R (R (R Z5169 u14 14) u78 78) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1883,Z7216,Z1883,Z1883⟩,(R u113 Z2713 113),Z3873⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),Z5391,(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z2056,Z7707,Z2056,Z2056⟩,Z2869,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1189,Z5625,Z1189,Z1189⟩,⟨Z2085,(R Z7842 u64 64),Z2085,Z2085⟩,Z2962⟩,⟨⟨Z247,Z5012,Z247,Z247⟩,⟨Z1412,Z6182,Z1412,Z1412⟩,(R u45 Z2299 45),Z3237⟩,⟨⟨(R Z508 u78 78),(R (R Z5123 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6913,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3684⟩,⟨⟨(R Z930 u86 86),(R (R (R Z5191 u14 14) u78 78) u124 124),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1964,Z7415,Z1964,Z1964⟩,Z2774,(R (R Z4049 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4766 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R Z5714 u93 93) u124 124),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,Z2175,(R u43 Z3002 43)⟩,⟨⟨Z329,(R (R Z5060 u14 14) u78 78),Z329,Z329⟩,⟨(R Z1487 u30 30),Z6350,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u109 Z2322 109),Z3327⟩,⟨⟨Z565,(R (R (R Z5140 u14 14) u78 78) u93 93),Z565,Z565⟩,⟨Z1780,Z6966,Z1780,Z1780⟩,(R u113 Z2604 113),Z3756⟩,⟨⟨(R u24 Z995 24),Z5251,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1990,Z7481,Z1990,Z1990⟩,Z2815,(R (R Z4149 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1305 u93 93),Z5789,(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u43 Z2222 43),(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R (R Z5077 u14 14) u78 78) u93 93),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1581,(R Z6688 u64 64),Z1581,Z1581⟩,(R u109 Z2363 109),Z3498⟩,⟨⟨(R u16 Z729 16),(R (R Z5156 u14 14) u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1843,(R Z7035 u64 64),Z1843,Z1843⟩,Z2667,Z3830⟩,⟨⟨Z1042,Z5350,Z1042,Z1042⟩,⟨Z2043,(R Z7587 u64 64),Z2043,Z2043⟩,Z2838,(R (R Z4176 u14 14) u78 78)⟩⟩,⟨⟨⟨Z188,(R (R Z4908 u14 14) u78 78),Z188,Z188⟩,⟨(R u92 Z1347 92),Z5970,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u107 Z2240 107),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5107 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1607,Z6788,Z1607,Z1607⟩,(R u113 Z2511 113),Z3595⟩,⟨⟨(R u16 Z795 16),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1887,Z7246,Z1887,Z1887⟩,(R u113 Z2720 113),Z3878⟩,⟨⟨Z1148,(R Z5521 u93 93),Z1148,Z1148⟩,⟨Z2060,(R Z7729 u64 64),Z2060,Z2060⟩,(R Z2888 u88 88),Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4754 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),Z5641,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2094,(R Z7848 u64 64),Z2094,Z2094⟩,Z2979⟩,⟨⟨Z286,Z5019,Z286,Z286⟩,⟨(R u92 Z1444 92),Z6298,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u45 Z2307 45),Z3261⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5127 u14 14) u78 78) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1755,Z6935,Z1755,Z1755⟩,(R u113 Z2553 113),Z3708⟩,⟨⟨(R Z934 u86 86),Z5196,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1975,(R Z7422 u64 64),Z1975,Z1975⟩,(R Z2783 u86 86),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4772,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u22 Z1216 22) 24),Z5755,(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,Z2179,(R u43 Z3018 43)⟩,⟨⟨Z333,(R (R Z5064 u14 14) u78 78),Z333,Z333⟩,⟨(R Z1491 u30 30),Z6422,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2326 109),Z3415⟩,⟨⟨(R u92 Z594 92),(R (R (R Z5144 u14 14) u78 78) u93 93),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u43 Z1789 43),Z6984,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2617 113),Z3761⟩,⟨⟨(R u24 Z1002 24),(R Z5267 u93 93),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1994,(R Z7488 u64 64),Z1994,Z1994⟩,Z2819,(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z4868,Z161,Z161⟩,⟨Z1316,Z5798,Z1316,Z1316⟩,(R u107 Z2227 107),(R u45 Z3117 45)⟩,⟨⟨Z380,(R (R Z5081 u14 14) u78 78),Z380,Z380⟩,⟨Z1585,Z6717,Z1585,Z1585⟩,(R u45 (R u43 Z2394 43) 45),Z3547⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5160 u14 14) u78 78) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1856,(R Z7106 u64 64),Z1856,Z1856⟩,(R Z2676 u124 124),Z3858⟩,⟨⟨(R (R Z1090 u86 86) u93 93),(R Z5363 u93 93),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z2048,Z7614,Z2048,Z2048⟩,(R u24 Z2844 24),(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨Z192,(R (R Z4912 u14 14) u78 78),Z192,Z192⟩,⟨(R u94 Z1351 94),Z6010,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u43 Z2245 43),(R u94 Z3193 94)⟩,⟨⟨Z459,(R (R Z5111 u14 14) u78 78),Z459,Z459⟩,⟨Z1617,Z6801,Z1617,Z1617⟩,(R u113 Z2516 113),Z3632⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5179 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),Z7274,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2734,Z3882⟩,⟨⟨(R u24 Z1152 24),(R Z5535 u93 93),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2064,Z7813,Z2064,Z2064⟩,(R Z2892 u88 88),(R Z4520 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4758 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1199 u88 88),(R (R Z5658 u93 93) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2100 u112 112),Z2992⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5042 u112 112),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u92 Z1451 92),Z6320,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u45 Z2312 45),Z3294⟩,⟨⟨(R u107 Z545 107),(R (R Z5132 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1770,(R Z6945 u64 64),Z1770,Z1770⟩,(R u113 Z2557 113),Z3715⟩,⟨⟨Z980,Z5223,Z980,Z980⟩,⟨Z1982,Z7440,Z1982,Z1982⟩,Z2787,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z4787,Z87,Z87⟩,⟨(R u24 Z1221 24),Z5760,(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z2202,(R u107 Z3044 107)⟩,⟨⟨Z340,(R (R (R Z5068 u14 14) u78 78) u112 112),Z340,Z340⟩,⟨(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),Z6440,(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94)⟩,(R u45 Z2330 45),Z3460⟩,⟨⟨(R u92 Z611 92),(R (R Z5148 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u107 Z1819 107),(R Z7015 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2645,Z3767⟩,⟨⟨(R u92 Z1023 92),Z5327,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2017,Z7514,Z2017,Z2017⟩,Z2823,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨Z176,Z4876,Z176,Z176⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5828 u112 112),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u107 Z2232 107),(R u109 Z3137 109)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z5085 u14 14) u78 78) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1589,(R Z6730 u64 64),Z1589,Z1589⟩,(R u109 (R u107 Z2421 107) 109),Z3570⟩,⟨⟨Z776,(R (R Z5164 u14 14) u78 78),Z776,Z776⟩,⟨Z1875,Z7195,Z1875,Z1875⟩,Z2681,Z3863⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),(R Z5377 u112 112),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z2052,(R Z7629 u64 64),Z2052,Z2052⟩,(R u24 Z2853 24),Z4216⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1383 u28 28),(R Z6100 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u43 Z2249 43),(R u94 Z3203 94)⟩,⟨⟨Z479,(R (R Z5115 u14 14) u78 78),Z479,Z479⟩,⟨(R Z1622 u93 93),Z6835,(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R u113 Z2520 113),Z3651⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5183 u14 14) u78 78) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1930 109),(R Z7292 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u22 Z2750 22),Z3886⟩,⟨⟨(R u24 Z1156 24),(R Z5546 u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2068,(R Z7817 u64 64),Z2068,Z2068⟩,(R u113 Z2928 113),Z4574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22062 ok22062)
