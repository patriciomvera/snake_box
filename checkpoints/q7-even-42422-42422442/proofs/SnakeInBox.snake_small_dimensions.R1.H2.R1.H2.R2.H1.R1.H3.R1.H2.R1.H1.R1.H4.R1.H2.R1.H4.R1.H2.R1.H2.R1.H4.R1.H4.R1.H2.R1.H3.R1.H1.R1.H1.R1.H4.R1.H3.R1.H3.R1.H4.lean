import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s26078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116559507521564) (lf 57349) (lf 57349)) (node (lf 352291) (lf 747685508603494414) (lf 352291) (lf 352291)) (lf 5302231115) (lf 1657385143260479568)) (node (node (lf 110510650499207) (lf 12214599734) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884109) (lf 8707908119275567382548) (lf 130304812884109) (lf 130304812884109)) (lf 53331750395977) (lf 3293461)) (node (node (lf 113810124955783) (lf 116010423418930) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 936838887815708708) (lf 134702322458773) (lf 134702322458773)) (lf 1007643) (lf 3440993)) (node (node (lf 12282159251) (lf 1071972722542493758) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 1099009158747635768) (lf 12819292319) (lf 12819292319)) (lf 16443580645) (lf 13825761358))) (node (node (node (lf 1335443) (lf 11544018974) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 1062952875682791438) (lf 125906229469349) (lf 125906229469349)) (lf 59928820162573) (lf 16443416757)) (node (node (lf 7379454317793767399556) (lf 13691224140) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 909327) (lf 1098971778305130538) (lf 909327) (lf 909327)) (lf 1728707) (lf 3227941)) (node (node (lf 720655664502898824) (lf 950373881590972452) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105015642841239) (lf 1062952877293404198) (lf 105015642841239) (lf 105015642841239)) (lf 8389402717) (lf 3449251)) (node (node (lf 720660063086346376) (lf 9002677715489687502856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377247941) (lf 1099009163579523182) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 1376400))) (node (node (node (lf 13221568645) (lf 954863187835650102) (lf 13221568645) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 738671706507608084) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 130306960629957) (lf 14020088513050675347548)) (node (node (lf 7453250302387237781643) (lf 950373879711924232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 127555966599272) (lf 133602945179827) (lf 133602945179827)) (lf 9002984002601856041108) (lf 3391803)) (node (node (lf 46731190509587) (lf 116011094589482) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104749883086422042) (lf 1062947375842525234) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1585320401457348688) (lf 13087473688)) (node (node (lf 12550627467) (lf 936852085713534984) (lf 12550627467) (lf 12550627467)) (lf 13893165191) (lf 15906726091) (lf 92369177509912))) (node (node (node (lf 10134610055) (lf 1409120) (lf 10134610055) (lf 10134610055)) (node (lf 129205167038635) (lf 7231925398996240449556) (lf 129205167038635) (lf 129205167038635)) (lf 131405666967695) (lf 3326211)) (node (node (lf 918813498284261508) (lf 1044951121556996110) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864371) (lf 1099009161700474990) (lf 64325255864371) (lf 64325255864371)) (lf 5973385289) (lf 3457357)) (node (node (lf 810731505810817156) (lf 14161510456) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150619963546) (lf 9003083062545895768114) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892547) (lf 12080930868)) (node (node (lf 105014166282383) (lf 87970325921804) (lf 105014166282383) (lf 105014166282383)) (lf 128107132035271) (lf 1067481769849749676) (lf 102264782405656)))) (node (node (node (node (lf 155659) (lf 12080021532) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 6567779558648170446862) (lf 1400995) (lf 1400995)) (lf 13893214411) (lf 16846315699)) (node (node (lf 92918464454789) (lf 113262180548666) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763674252) (lf 765702107344224292) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 114912858317001) (lf 3391773)) (node (node (lf 927828394321764486) (lf 116011631378500) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098977826827436180) (lf 1071960076413943844) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2056413) (lf 3539297)) (node (node (lf 6715326495144419672198) (lf 1071972723750453328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1630403) (lf 1062953978281427006) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 14228414548))) (node (node (node (lf 872488965) (lf 109961766567966) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855906) (lf 765699907515662356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 100344827939109294114947084) (lf 2007257)) (node (node (lf 2885787659) (lf 14227865684) (lf 2885787659) (lf 2885787659)) (node (lf 4228210703) (lf 1098976176351641650) (lf 4228210703) (lf 4228210703)) (lf 64327672045637) (lf 3162407)) (node (node (lf 936836693155217544) (lf 950352991003951142) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 104465886920854) (lf 7010564482205951082538) (lf 104465886920854) (lf 104465886920854)) (lf 6241820701) (lf 3391869)) (node (node (lf 972865490711134344) (lf 6272640657369000624136) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 7822338331541218279556) (lf 8707800055974254477374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1621353597059760200) (lf 12214992950))) (node (node (node (lf 11074183301) (lf 14228455508) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 6567788569145960087572) (lf 128104447402121) (lf 128104447402121)) (lf 8117504253868195217548) (lf 1711436585663037532)) (node (node (lf 1207006482449645572) (lf 950352989259120652) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 102816619585683) (lf 882809991307231294) (lf 102816619585683) (lf 102816619585683)) (lf 680007) (lf 3547567)) (node (node (lf 46732801155093) (lf 1044951123436044330) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528627387) (lf 1044938479589195826) (lf 138001528627387) (lf 138001528627387)) (lf 942183) (lf 13087244316)) (node (node (lf 1279072873654468628) (lf 7674701293364533772296) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 40136939708425) (lf 16040943787) (lf 11275534360))) (node (node (node (lf 13356032135) (lf 102266661453876) (lf 13356032135) (lf 13356032135)) (node (lf 1053936882281627786) (lf 103364025581588) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1071971074416656582) (lf 3227913)) (node (node (lf 918828891648401540) (lf 116009215361044) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 6567806592340562624548) (lf 31339638464533) (lf 31339638464533)) (lf 5973286937) (lf 3375445)) (node (node (lf 954862087049461892) (lf 129756532932664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916332548268) (lf 130854501072952) (lf 103916332548268) (lf 103916332548268)) (lf 1925283) (lf 13087719478)) (node (node (lf 855771900802187414) (lf 9002749775282748817420) (lf 855771900802187414) (lf 855771900802187414)) (lf 114912455598217) (lf 16040943823) (lf 116558433779736)))) (node (node (node (node (lf 1204357) (lf 102261024309276) (lf 1204357) (lf 1204357)) (node (lf 1315106070263537698) (lf 846770197963816974) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 13893197963) (lf 68727329300565)) (node (node (lf 92919001391241) (lf 112163608428616) (lf 92919001391241) (lf 92919001391241)) (node (lf 516139) (lf 855774099891798052) (lf 516139) (lf 516139)) (lf 114912791199944) (lf 3359007)) (node (node (lf 114908697059469) (lf 130856044986478) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930803) (lf 846770199574429734) (lf 34638441930803) (lf 34638441930803)) (lf 1728667) (lf 3285391)) (node (node (lf 10330573011789929414664) (lf 1099008065611399276) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 1062957276816310340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 1597536))) (node (node (node (lf 2483134469) (lf 10603986974) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 855771900063236116) (lf 1368103) (lf 1368103)) (lf 130305886871749) (lf 8389615731)) (node (node (lf 10403029131) (lf 950337595827666952) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 114359947362360) (lf 32439284441139) (lf 32439284441139)) (lf 102762974726248130400632852) (lf 3309867)) (node (node (lf 10403094675) (lf 950363986120392742) (lf 10403094675) (lf 10403094675)) (node (lf 1405154423445291032) (lf 855787294702420010) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14832804045) (lf 3539325)) (node (node (lf 1946378259) (lf 7674611221371986198536) (lf 1946378259) (lf 1946378259)) (node (lf 1630279) (lf 8781713142954398154832) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 13825605710))) (node (node (node (lf 1105927) (lf 12081004596) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 8707610881700160389140) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8707854109071898083468) (lf 16846282943)) (node (node (lf 95117487743115) (lf 950349690858405902) (lf 95117487743115) (lf 95117487743115)) (node (lf 6863008549520194945170) (lf 936856485370658884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1777863) (lf 3260741)) (node (node (lf 83418980840614172431630340) (lf 116010422566962) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276715) (lf 9002866889763781591090) (lf 105015911276715) (lf 105015911276715)) (lf 106994141370981130044981282) (lf 1376419)) (node (node (lf 10551960965571011592206) (lf 8707800026287440527368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 48933166948361) (lf 1941613) (lf 819749700382408728))) (node (node (node (lf 40133852209157) (lf 116560312827956) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119232770189) (lf 1098959680723943444) (lf 95119232770189) (lf 95119232770189)) (lf 1071970524325265550) (lf 3195149)) (node (node (lf 43432789794823) (lf 950357387842568212) (lf 43432789794823) (lf 43432789794823)) (node (lf 103915996995749) (lf 846774597486788644) (lf 103915996995749) (lf 103915996995749)) (lf 1777865) (lf 3490133)) (node (node (lf 2080579607) (lf 116011631607876) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 1098986069003108408) (lf 1564735) (lf 1564735)) (lf 7047258149) (lf 13087752250)) (node (node (lf 88521357598865) (lf 801717703244398604) (lf 88521357598865) (lf 88521357598865)) (lf 128107132035209) (lf 909421) (lf 7600977376260437671960)))) (node (node (node (node (lf 1204359) (lf 14227767324) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 936826793187803150) (lf 99517413531813) (lf 99517413531813)) (lf 59928820162635) (lf 16443662517)) (node (node (lf 6198790635083801870468) (lf 13422788680) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 319503) (lf 936839992696242214) (lf 319503) (lf 319503)) (lf 1728595) (lf 3490079)) (node (node (lf 88520417976457) (lf 950357388916310052) (lf 88520417976457) (lf 88520417976457)) (node (lf 65425170178103) (lf 936839987327336486) (lf 65425170178103) (lf 65425170178103)) (lf 1126020867216195738) (lf 3506545)) (node (node (lf 88520954929289) (lf 7010402333927667777544) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840344261) (lf 1071971073140834384) (lf 125907840344261) (lf 125907840344261)) (lf 16040927463) (lf 92369178460184))) (node (node (node (lf 4630814725) (lf 12080971828) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 1062937482922655764) (lf 127005875298439) (lf 127005875298439)) (lf 114912724033677) (lf 2056427)) (node (node (lf 11476787339) (lf 950352988990685192) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 134151156957240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 134704470204565) (lf 3277107)) (node (node (lf 7748434236364146507923) (lf 1071972720931880998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834533905444192282) (lf 9002866885365735079978) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 778271) (lf 92369177829400)) (node (node (lf 10671579283) (lf 855758700152291336) (lf 10671579283) (lf 10671579283)) (lf 13893181639) (lf 7315742795) (lf 918844284810657864))) (node (node (node (lf 9597689991) (lf 13423181896) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 846770198366470164) (lf 1400875) (lf 1400875)) (lf 100949364644900102929465358) (lf 3260675)) (node (node (lf 112709673787525) (lf 116008006647822) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061901273685835922) (lf 1098992669026058320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1630359) (lf 3424585)) (node (node (lf 99516071190661) (lf 1044951123972915250) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001260109995) (lf 8781695112063214223410) (lf 138001260109995) (lf 138001260109995)) (lf 1876163) (lf 1409187)) (node (node (lf 86441664369572064459407374) (lf 720657313635139596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 99135164195684672269221896) (lf 130307497500845) (lf 98966247473176))) (node (node (node (lf 1188989885655097350) (lf 109963377180726) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 130303739125901) (lf 1098981673104474132) (lf 130303739125901) (lf 130303739125901)) (lf 5436465229) (lf 3522835)) (node (node (lf 87420906365063) (lf 1071972719723921428) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 8707664933691781955620) (lf 134702322573461) (lf 134702322573461)) (lf 1007709) (lf 3490139)) (node (node (lf 10671562903) (lf 130856045215854) (lf 10671562903) (lf 10671562903)) (node (lf 4228309023) (lf 1062977062656868408) (lf 4228309023) (lf 4228309023)) (lf 7852564549) (lf 13423370312)) (node (node (lf 88521290481808) (lf 1098955282677432332) (lf 88521290481808) (lf 88521290481808)) (lf 8560262138234951729288) (lf 7315726417) (lf 100066832859164))))) (node (node (node (node (node (lf 90117) (lf 11275075612) (lf 90117) (lf 90117)) (node (lf 417827) (lf 936836692953399310) (lf 417827) (lf 417827)) (lf 7181295691) (lf 7852679219)) (node (node (lf 92919001325703) (lf 12214829110) (lf 92919001325703) (lf 92919001325703)) (node (lf 846771849111306380) (lf 8781695095570539806740) (lf 846771849111306380) (lf 846771849111306380)) (lf 5436448841) (lf 3408153)) (node (node (lf 711647915559436422) (lf 14161281080) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 846776247694688404) (lf 1071946878650089508) (lf 846776247694688404) (lf 846776247694688404)) (lf 104576584825608356753915930) (lf 3473761)) (node (node (lf 10671546503) (lf 1062965523690389572) (lf 10671546503) (lf 10671546503)) (node (lf 105015844192414) (lf 882809993186279486) (lf 105015844192414) (lf 105015844192414)) (lf 15638241477) (lf 13825065027))) (node (node (node (lf 1597587) (lf 98966650126366) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 1071960074937548814) (lf 99517413499013) (lf 99517413499013)) (lf 59928551661581) (lf 1103514964915290292)) (node (node (lf 1138699) (lf 116562057658446) (lf 1138699) (lf 1138699)) (node (lf 4228210727) (lf 97867272749106) (lf 4228210727) (lf 4228210727)) (lf 1990867) (lf 3260709)) (node (node (lf 7674566190327676371080) (lf 1062965521542905892) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 104465887019174) (lf 1071960076548161574) (lf 104465887019174) (lf 104465887019174)) (lf 6510321693) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 103364831543304) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747289221) (lf 7674728344649111994430) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959) (lf 109962438246472))) (node (node (node (lf 10000375941) (lf 12483625018) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 846766899831537684) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 121509793800333) (lf 1711436586065756268)) (node (node (lf 1155085) (lf 1062965519663857672) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 129754989854828) (lf 102816485367955) (lf 102816485367955)) (lf 729171) (lf 3506491)) (node (node (lf 15944596496389) (lf 950363986388828202) (lf 15944596496389) (lf 15944596496389)) (node (lf 105016045559987) (lf 1071954575231483954) (lf 105016045559987) (lf 105016045559987)) (lf 1585320401457315920) (lf 1335324)) (node (node (lf 837756402512576650) (lf 1044938476770623496) (lf 837756402512576650) (lf 837756402512576650)) (lf 15503777927) (lf 15906726059) (lf 10200776728))) (node (node (node (lf 11208351879) (lf 1409148) (lf 11208351879) (lf 11208351879)) (node (lf 129204227498123) (lf 7674647256766074994708) (lf 129204227498123) (lf 129204227498123)) (lf 131405532717255) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 1062965520066510862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 6567788577942053109796) (lf 29140480991253) (lf 29140480991253)) (lf 5973385241) (lf 3359055)) (node (node (lf 954846693886673028) (lf 116011630624824) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224218816401005428890) (lf 104466221613112) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1892515) (lf 12080144436)) (node (node (lf 105014032031887) (lf 103364831576076) (lf 105014032031887) (lf 105014032031887)) (lf 114912455614601) (lf 130307430383788) (lf 109961363914776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 846767998940528654) (lf 1466531) (lf 1466531)) (lf 15772262603) (lf 1126034063570387122)) (node (node (lf 110510650499205) (lf 116560715481146) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709974640019669132) (lf 801730904363253796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 114912858316945) (lf 3440925)) (node (node (lf 927828394254614662) (lf 114359947386960) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9002857884217955877012) (lf 1098981674178215972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810587) (lf 3309923)) (node (node (lf 1253401) (lf 1062977069569114216) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 1071961177536184382) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 14227767363))) (node (node (node (lf 2483101701) (lf 112160789856286) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 801728704534691860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912724082885) (lf 1908953)) (node (node (lf 5033271307) (lf 14228095060) (lf 5033271307) (lf 5033271307)) (node (lf 7449436175) (lf 12617777208) (lf 7449436175) (lf 7449436175)) (lf 64327135043605) (lf 3162411)) (node (node (lf 3422724115) (lf 950357389050527782) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 9002812842170206535722) (lf 855784546461073558) (lf 855784546461073558)) (lf 8389369933) (lf 3416479)) (node (node (lf 972865490711117960) (lf 7010510420318724866056) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8412634141899923931268) (lf 9003074061943710777406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 12483428410))) (node (node (node (lf 13221666949) (lf 1376352) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 747678905762365460) (lf 128104447385737) (lf 128104447385737)) (lf 8707800064226900869260) (lf 2056431)) (node (node (lf 1207006483456303114) (lf 116011094343692) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 133603213631667) (lf 936853186835775550) (lf 133603213631667) (lf 133603213631667)) (lf 581655) (lf 3178821)) (node (node (lf 29139004465157) (lf 1062965521945559082) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916399648939) (lf 1071960077353467954) (lf 103916399648939) (lf 103916399648939)) (lf 942187) (lf 10940039198)) (node (node (lf 1279072873654468620) (lf 8560145008904202862600) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 57729259986953) (lf 16846250155) (lf 918826693161484312))) (node (node (node (lf 7305658333200028598407) (lf 109963242962996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 882786895388934164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 936862535504150670) (lf 3293449)) (node (node (lf 1171471) (lf 950349691261059092) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 765702100364902436) (lf 64325255864357) (lf 64325255864357)) (lf 14564368585) (lf 3391829)) (node (node (lf 954862087250813060) (lf 130856044576824) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685099188) (lf 134153036005432) (lf 12685099188) (lf 12685099188)) (lf 8929278100447367282850) (lf 12482723875)) (node (node (lf 855771900802187406) (lf 6567806579146423091212) (lf 855771900802187406) (lf 855771900802187406)) (lf 128107668906181) (lf 16040911055) (lf 10201333784)))) (node (node (node (node (lf 1335429) (lf 13422362652) (lf 1335429) (lf 1335429)) (node (lf 1315106069256880132) (lf 9002776797980024717326) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 15772246155) (lf 68727329169461)) (node (node (lf 110511187435657) (lf 113263120072776) (lf 110511187435657) (lf 110511187435657)) (node (lf 352271) (lf 936838893184614436) (lf 352271) (lf 352271)) (lf 114912791199888) (lf 3408159)) (node (node (lf 88520417992841) (lf 134154579869812) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339772796967) (lf 801731996895559718) (lf 31339772796967) (lf 31339772796967)) (lf 2056395) (lf 3375473)) (node (node (lf 10330573028832560988180) (lf 1099009165123027054) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115941660810297348) (lf 1071964476071067716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9003074085041038983332) (lf 1335420))) (node (node (node (lf 4630618117) (lf 10604216350) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 882793497827508244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 112713566560397) (lf 8389615723)) (node (node (lf 11476770955) (lf 950340894362599432) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 127554087092280) (lf 63225878470707) (lf 63225878470707)) (lf 134705007206597) (lf 3326251)) (node (node (lf 12013707411) (lf 950367284655325222) (lf 12013707411) (lf 12013707411)) (node (lf 171527639564312) (lf 936852087995236394) (lf 171527639564312) (lf 171527639564312)) (lf 14832795852) (lf 3383707)) (node (node (lf 1946378251) (lf 7674647250169005228040) (lf 1946378251) (lf 1946378251)) (node (lf 5302198343) (lf 8781713156148537688168) (lf 5302198343) (lf 5302198343)) (lf 15638012073) (lf 14228258900))) (node (node (node (lf 1006706695) (lf 918833291573428276) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 8781397857995132813332) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695823) (lf 16779165886)) (node (node (lf 112709673787531) (lf 950350790370050062) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061901273753084066) (lf 1044949473497514064) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1777815) (lf 3293509)) (node (node (lf 99516071190675) (lf 116011094655026) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911211163) (lf 9002893911361545863218) (lf 105015911211163) (lf 105015911211163)) (lf 1892581) (lf 1376323)) (node (node (lf 10551960982613777399830) (lf 8781587002582412951560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 57729259970569) (lf 8389501005) (lf 11543969816))) (node (node (node (lf 1188963496369373188) (lf 12080382004) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739125925) (lf 855787293226024980) (lf 130303739125925) (lf 130303739125925)) (lf 1712209) (lf 3244301)) (node (node (lf 5301854223) (lf 116008409301012) (lf 5301854223) (lf 5301854223)) (node (lf 103915996995733) (lf 7010564478907416199204) (lf 103915996995733) (lf 103915996995733)) (lf 14564270233) (lf 3359063)) (node (node (lf 3691192343) (lf 116012436914256) (lf 3691192343) (lf 3691192343)) (node (lf 4228341815) (lf 1044949469739221048) (lf 4228341815) (lf 4228341815)) (lf 7852630117) (lf 13422362659)) (node (node (lf 88521290481808) (lf 7010564465713276665868) (lf 88521290481808) (lf 88521290481808)) (lf 8560262142083443769540) (lf 7449944145) (lf 819741997224149020)))) (node (node (node (node (lf 1204363) (lf 786460) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 855787292823371790) (lf 95119098552453) (lf 95119098552453)) (lf 59928551710733) (lf 134706483601589)) (node (node (lf 7379382255801213173892) (lf 113263388508236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 909351) (lf 1071947981517602854) (lf 909351) (lf 909351)) (lf 696403) (lf 3522847)) (node (node (lf 114908697043081) (lf 116009483042852) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508519) (lf 1098969576328593446) (lf 65424767508519) (lf 65424767508519)) (lf 1810525) (lf 3277173)) (node (node (lf 88520954912905) (lf 7674485120582419595272) (lf 88520954912905) (lf 88520954912905)) (node (lf 112713432342661) (lf 1062977068025610344) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863) (lf 10201727000))) (node (node (node (lf 9463472261) (lf 954862088324022324) (lf 9463472261) (lf 9463472261)) (node (lf 819747502366670982) (lf 1071944682177413140) (lf 819747502366670982) (lf 819747502366670982)) (lf 130306960662733) (lf 2056379)) (node (node (lf 13624270987) (lf 950357387037261832) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 104466222415934) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 9003002018649834406084) (lf 3309875)) (node (node (lf 1220629) (lf 1098994318696153126) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 103366038847538) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 12986944728738600517712) (lf 10200834072)) (node (node (lf 10671579275) (lf 936823494652919816) (lf 10671579275) (lf 10671579275)) (lf 15503794375) (lf 7315742763) (lf 927853683088670796))) (node (node (node (lf 10134560903) (lf 13691617356) (lf 10134560903) (lf 10134560903)) (node (lf 3959775243) (lf 9002776801278559600660) (lf 3959775243) (lf 3959775243)) (lf 100949364644900102929432590) (lf 3285391)) (node (node (lf 112711552868493) (lf 116011094360078) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 1062977066146562152) (lf 1482805) (lf 1482805)) (lf 118761350283414) (lf 3342667)) (node (node (lf 117108257235077) (lf 1062965522482430002) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010609527555859234970) (lf 9003056040948131495986) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1876131) (lf 1409091)) (node (node (lf 105014166282395) (lf 6567707499954620760076) (lf 105014166282395) (lf 105014166282395)) (lf 99135754527527676485861384) (lf 130307833233612) (lf 7379508360984463310872))) (node (node (node (lf 1188989885655097348) (lf 112162400469046) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 103915460010125) (lf 7674701299961603538964) (lf 103915460010125) (lf 103915460010125)) (lf 53331750412361) (lf 3178773)) (node (node (lf 113809185431687) (lf 1098994317488193556) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915996881045) (lf 8781451909986754379812) (lf 103915996881045) (lf 103915996881045)) (lf 761883) (lf 3318163)) (node (node (lf 10268893319) (lf 134154580099188) (lf 10268893319) (lf 10268893319)) (node (lf 105015911309471) (lf 1071984262045827128) (lf 105015911309471) (lf 105015911309471)) (lf 7852564517) (lf 13691543628)) (node (node (lf 10805772432) (lf 855787292689154060) (lf 10805772432) (lf 10805772432)) (lf 8560262142083443769480) (lf 893033) (lf 1376284))))) (node (node (node (node (node (lf 90119) (lf 11275304988) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 1062937482520002574) (lf 1351843) (lf 1351843)) (lf 5302214667) (lf 16846332147)) (node (node (lf 110511187370119) (lf 109963645616186) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763674276) (lf 8781713109969049321492) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510223437) (lf 3424537)) (node (node (lf 927820697673220230) (lf 12617777235) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098981675319574692) (lf 1098968476816965668) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1810643) (lf 3490145)) (node (node (lf 12282224791) (lf 1071972722945146948) (lf 12282224791) (lf 12282224791)) (node (lf 565315) (lf 936853188714823742) (lf 565315) (lf 565315)) (lf 15638241445) (lf 13826023502))) (node (node (node (lf 7158066364012550996100) (lf 100066161770526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1098981672701820942) (lf 125906229502117) (lf 125906229502117)) (lf 100344827939109294114947140) (lf 7986798647)) (node (node (lf 1006739467) (lf 13825212494) (lf 1006739467) (lf 1006739467)) (node (lf 2886000655) (lf 103366039699506) (lf 2886000655) (lf 2886000655)) (lf 1728659) (lf 3309861)) (node (node (lf 936828446616682632) (lf 1071972720797663268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 104465887019158) (lf 8707800042780114944038) (lf 104465887019158) (lf 104465887019158)) (lf 6241820749) (lf 3219847)) (node (node (lf 972865490711134356) (lf 936836692550746120) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377182341) (lf 8560172060188781084734) (lf 125908377182341) (lf 125908377182341)) (lf 1071984270166769830) (lf 1409168))) (node (node (node (lf 11074117765) (lf 13423149128) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 7674584206371291693076) (lf 92919941079177) (lf 92919941079177)) (lf 130305886822541) (lf 1711436586065756252)) (node (node (lf 42333143932939) (lf 1098994316682887176) (lf 42333143932939) (lf 42333143932939)) (node (lf 133603213615283) (lf 130854501482606) (lf 133603213615283) (lf 133603213615283)) (lf 729159) (lf 3522875)) (node (node (lf 29139004497941) (lf 950367284923760682) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559979) (lf 1098976173398360114) (lf 105016045559979) (lf 105016045559979)) (lf 876645) (lf 1597468)) (node (node (lf 1279038238836817932) (lf 1071960074534895624) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 8486430125394151096454) (lf 16846282987) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 954875282731991116) (lf 13355835527) (lf 13355835527)) (node (lf 837764100167843978) (lf 8707664924895688933396) (lf 837764100167843978) (lf 837764100167843978)) (lf 131405532717199) (lf 3178761)) (node (node (lf 918828891648401546) (lf 1071972719321268238) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 747687701855387684) (lf 64324987412517) (lf 64324987412517)) (lf 6510288969) (lf 3408207)) (node (node (lf 954862087250813074) (lf 116012436029496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227823600260169882) (lf 114361826410552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990891) (lf 13087703092)) (node (node (lf 105014031999119) (lf 855771899526365196) (lf 105014031999119) (lf 105014031999119)) (lf 128106595147913) (lf 1957999) (lf 112160387203096)))) (node (node (node (node (lf 1106053) (lf 100062001020956) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 6567806580245934718990) (lf 1351717) (lf 1351717)) (lf 13758980235) (lf 2007157)) (node (node (lf 92919001325701) (lf 12483035194) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763625100) (lf 90170691354660) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 114912858284177) (lf 3490077)) (node (node (lf 79724190736521) (lf 127557510103144) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319459988) (lf 9002947946860493013028) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1728715) (lf 3342697)) (node (node (lf 31337759301641) (lf 1071984268823871592) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613893) (lf 936856487249707076) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 14228676692))) (node (node (node (lf 4630585349) (lf 113260301500446) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 87970862792724) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 130306155323595) (lf 16376463576)) (node (node (lf 2885804043) (lf 1015904) (lf 2885804043) (lf 2885804043)) (node (lf 4228177935) (lf 104464342564920) (lf 4228177935) (lf 4228177935)) (lf 102762974726248130400632900) (lf 3244331)) (node (node (lf 82814444134824463330082835) (lf 116009617260582) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 855777391849963562) (lf 31339772813337) (lf 31339772813337)) (lf 6241755165) (lf 3441021)) (node (node (lf 1269787) (lf 7674593206973476683784) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 8707908152260916215888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257833) (lf 13422952520))) (node (node (node (lf 13221798021) (lf 1376380) (lf 13221798021) (lf 13221798021)) (node (lf 92919873962120) (lf 7674593213570546450452) (lf 92919873962120) (lf 92919873962120)) (lf 8707854109071898132620) (lf 2056383)) (node (node (lf 9887797112474035109892) (lf 950340894765252622) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133602945163411) (lf 1062953976402378814) (lf 133602945163411) (lf 133602945163411)) (lf 103367511432038938879508502) (lf 3195205)) (node (node (lf 46731190509573) (lf 1071972721200316458) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399648923) (lf 1098981675117740082) (lf 103916399648923) (lf 103916399648923)) (lf 876611) (lf 13087522846)) (node (node (lf 1279072873654419468) (lf 7674728314962298044424) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 57729796874309) (lf 15772246187) (lf 954855490180513816))) (node (node (node (lf 1122313) (lf 112162266251316) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 936830091722686484) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1071971074416656526) (lf 3326217)) (node (node (lf 2080497675) (lf 950350790772703252) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864341) (lf 9002776810074652622884) (lf 64325255864341) (lf 64325255864341)) (lf 1777877) (lf 3424597)) (node (node (lf 1237015) (lf 134154579509304) (lf 1237015) (lf 1237015)) (node (lf 12685099180) (lf 936853181466918968) (lf 12685099180) (lf 12685099180)) (lf 7852597349) (lf 12483584058)) (node (node (lf 855771900802154638) (lf 765688906225369100) (lf 855771900802154638) (lf 855771900802154638)) (lf 128106595131529) (lf 131407344877774) (lf 10201563160)))) (node (node (node (node (lf 1597573) (lf 13690830876) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 9002812826777043746830) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8634004080183119200394) (lf 13724904574675183108148)) (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (node (lf 909355) (lf 1098968479770247204) (lf 909355) (lf 909355)) (lf 114912791167120) (lf 3440927)) (node (node (lf 114908697059465) (lf 950350791846445092) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508531) (lf 9002812839971183280166) (lf 65424767508531) (lf 65424767508531)) (lf 1663131) (lf 3457393)) (node (node (lf 88520954929301) (lf 7674476113383164837896) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681115943859833552900) (lf 1044949475376562256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047274535) (lf 1597564))) (node (node (node (lf 2483200005) (lf 1409192) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707719) (lf 936836693356052500) (lf 100616656707719) (lf 100616656707719)) (lf 121510062301381) (lf 8389615675)) (node (node (lf 13624254603) (lf 116009215262728) (lf 13624254603) (lf 13624254603)) (node (lf 92484965266054652776169490) (lf 129753110380600) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 121510330671253) (lf 3162419)) (node (node (lf 12013723795) (lf 950373881725190182) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1044938479052324906) (lf 1531963) (lf 1531963)) (lf 794719) (lf 1335440)) (node (node (lf 3959660571) (lf 9002812823478508863496) (lf 3959660571) (lf 3959660571)) (lf 6912860231) (lf 1049465172316979368) (lf 1179744))) (node (node (node (lf 2617319431) (lf 12215222326) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580040) (lf 6567806583544469602324) (lf 127554691580040) (lf 127554691580040)) (lf 100949364644900102929465414) (lf 3162371)) (node (node (lf 112711552835723) (lf 950352989393338382) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 1062963872007028816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728711) (lf 3342661)) (node (node (lf 117108257235091) (lf 950367285460631602) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001528610987) (lf 9002947954557074407474) (lf 138001528610987) (lf 138001528610987)) (lf 1925349) (lf 1597608)) (node (node (lf 10551960982613777399822) (lf 9002947931467330224136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 57729796874249) (lf 13429788191944845590604) (lf 918828892184739864))) (node (node (node (lf 1188989884648439812) (lf 12080611380) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915460059277) (lf 1044938477575929876) (lf 103915460059277) (lf 103915460059277)) (lf 44535523156041) (lf 3293453)) (node (node (lf 87420906365067) (lf 116011094409236) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460787) (lf 7674647265562168016932) (lf 134702859460787) (lf 134702859460787)) (lf 1777817) (lf 3539287)) (node (node (lf 3691241495) (lf 127557510332520) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 1062963868517138488) (lf 34638576148511) (lf 34638576148511)) (lf 7315693637) (lf 13423108168)) (node (node (lf 10805821592) (lf 9002812825677532119052) (lf 10805821592) (lf 10805821592)) (lf 7969930299079227113608) (lf 909417) (lf 10603446300)))) (node (node (node (node (lf 1335435) (lf 1015836) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 882808890587643918) (lf 125905692598437) (lf 125905692598437)) (lf 59928820162629) (lf 16443547861)) (node (node (lf 7379454313395251101828) (lf 116561923440716) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 516111) (lf 93469226237994) (lf 516111) (lf 516111)) (lf 679955) (lf 3178789)) (node (node (lf 114909770817677) (lf 116011094540324) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638307680295) (lf 855787294433984550) (lf 34638307680295) (lf 34638307680295)) (lf 6510321749) (lf 3309941)) (node (node (lf 119307280490633) (lf 666607515399782408) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111478853765) (lf 1071984267280367720) (lf 117111478853765) (lf 117111478853765)) (lf 15638257831) (lf 1179676))) (node (node (node (lf 10000343173) (lf 12215189558) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981128999074) (lf 1098966279941685268) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 121510062301325) (lf 16846315707)) (node (node (lf 11476885643) (lf 116011094310920) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 107764757299268) (lf 102816619602099) (lf 102816619602099)) (lf 8117540287063797563540) (lf 3211577)) (node (node (lf 15944596496403) (lf 950357389318963242) (lf 15944596496403) (lf 15944596496403)) (node (lf 11585104751532957909018) (lf 882803388063350834) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 12986944728738600517712) (lf 10939990040)) (node (node (lf 12550660251) (lf 1098953083654176776) (lf 12550660251) (lf 12550660251)) (lf 13490512007) (lf 16040960235) (lf 112159850496076))) (node (node (node (lf 11208302727) (lf 13825835086) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 801722101290909716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 131405666967755) (lf 3293443)) (node (node (lf 112711552835717) (lf 950363984509779982) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 1071984265401319528) (lf 31339638579237) (lf 31339638579237)) (lf 1777753) (lf 3375437)) (node (node (lf 117110136316053) (lf 1071972721737187378) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029098) (lf 8781713126461723738162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1925351) (lf 1597612)) (node (node (lf 88521357582479) (lf 666609714423037964) (lf 88521357582479) (lf 88521357582479)) (lf 114912455614661) (lf 130307833233580) (lf 7822230218754297856024))) (node (node (node (lf 84122371432583) (lf 113261912113206) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812884133) (lf 9002893894868871446548) (lf 130304812884133) (lf 130304812884133)) (lf 5436465225) (lf 3227925)) (node (node (lf 113810124972175) (lf 116009618112550) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460773) (lf 9002812838871671652388) (lf 134702859460773) (lf 134702859460773)) (lf 1007691) (lf 3375457)) (node (node (lf 12282175639) (lf 950373883335802942) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 1071986461069115448) (lf 12819325111) (lf 12819325111)) (lf 6778560549) (lf 13691805772)) (node (node (lf 303139) (lf 1062952875548573708) (lf 303139) (lf 303139)) (lf 8560262142083443753096) (lf 893009) (lf 109962437656604))))) (node (node (node (node (node (lf 155655) (lf 1409052) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 1071944681774759950) (lf 1368227) (lf 1368227)) (lf 99740291179273090748661770) (lf 16443662515)) (node (node (lf 84122371432581) (lf 112162668904506) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062944631225090188) (lf 9003074038853966594068) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510223433) (lf 3375389)) (node (node (lf 927828394321764490) (lf 14161510560) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098981675319574676) (lf 1044938478649671716) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1810635) (lf 3514795)) (node (node (lf 12282159239) (lf 1062965524495695952) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 1044939579771912254) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 14227767331))) (node (node (node (lf 1089541) (lf 102265185058846) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 738678309751390228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 100344237589254090412032012) (lf 2007273)) (node (node (lf 1812045835) (lf 13825441870) (lf 1812045835) (lf 1812045835)) (node (lf 7449436199) (lf 936846589766008882) (lf 7449436199) (lf 7449436199)) (lf 1744981) (lf 3326245)) (node (node (lf 936836693155233932) (lf 1098994318561935396) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 100617260679318) (lf 801734195918815274) (lf 100617260679318) (lf 100617260679318)) (lf 8389369941) (lf 3375485)) (node (node (lf 972861642219094152) (lf 1062937482117349384) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8412670172896167502018) (lf 8560226103384309628990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1908841) (lf 12080775220))) (node (node (node (lf 13221601413) (lf 13691584588) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 9002749779680795328532) (lf 128104447402149) (lf 128104447402149)) (lf 8707854109071898132676) (lf 1711436586065690716)) (node (node (lf 1206980094170578948) (lf 116009215295500) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133602810945683) (lf 134153036365940) (lf 133602810945683) (lf 133602810945683)) (lf 729111) (lf 3350935)) (node (node (lf 46731190542357) (lf 950373881993625642) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559963) (lf 855787295239290930) (lf 105016045559963) (lf 105016045559963)) (lf 942181) (lf 13087014940)) (node (node (lf 10478164980977407000588) (lf 7231979435594699227144) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1646665) (lf 16040943819) (lf 810740302104395800))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578930204834) (lf 9002812830075578630164) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 131405532684431) (lf 3211529)) (node (node (lf 918828891447050372) (lf 1098994317085540366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412501) (lf 9002758795676143108132) (lf 64324987412501) (lf 64324987412501)) (lf 6510288921) (lf 3457359)) (node (node (lf 7822230218758660702340) (lf 127557509644344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399665325) (lf 127555966140472) (lf 103916399665325) (lf 103916399665325)) (lf 1925315) (lf 12215148598)) (node (node (lf 720663361889681550) (lf 6567779557548658819084) (lf 720663361889681550) (lf 720663361889681550)) (lf 128107132035269) (lf 909391) (lf 113259898847256)))) (node (node (node (node (lf 1138821) (lf 12482723868) (lf 1138821) (lf 1138821)) (node (lf 1315079680977813508) (lf 765690005736996878) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 15772278987) (lf 68727329415253)) (node (node (lf 110511187370117) (lf 12483264570) (lf 110511187370117) (lf 110511187370117)) (node (lf 352295) (lf 103365100175396) (lf 352295) (lf 352295)) (lf 114912724066449) (lf 3522845)) (node (node (lf 88520417992845) (lf 129756533358700) (lf 88520417992845) (lf 88520417992845)) (node (lf 1499191) (lf 9003083054849314373668) (lf 1499191) (lf 1499191)) (lf 2056403) (lf 3342701)) (node (node (lf 31337759285257) (lf 1071986467847127148) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412161093) (lf 1044942878306795588) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 1335392))) (node (node (node (lf 1409392645) (lf 116558836432926) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 103364831641620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912724082829) (lf 2056315)) (node (node (lf 9597722763) (lf 116009886015530) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 107762877497400) (lf 1466419) (lf 1466419)) (lf 102762089264516544363790356) (lf 3260715)) (node (node (lf 10134659219) (lf 116011094556710) (lf 10134659219) (lf 10134659219)) (node (lf 171527639580724) (lf 1098971775351849002) (lf 171527639580724) (lf 171527639580724)) (lf 8389369885) (lf 3506557)) (node (node (lf 2080612379) (lf 7010528434717234380808) (lf 2080612379) (lf 2080612379)) (node (lf 8412670172895966150788) (lf 8781695128555888640080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241481) (lf 13691387980))) (node (node (node (lf 7231862348606289805445) (lf 954875282463555660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127554691580068) (lf 8560036929110215540756) (lf 127554691580068) (lf 127554691580068)) (lf 8707854107422429315212) (lf 1958079)) (node (node (lf 1207006483456303108) (lf 116009215311886) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 133603213598867) (lf 1098982773421408318) (lf 133603213598867) (lf 133603213598867)) (lf 1777875) (lf 3227973)) (node (node (lf 46732801187861) (lf 1098994318964588586) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 8707718984583891894322) (lf 138001394393267) (lf 138001394393267)) (lf 942147) (lf 1376291)) (node (node (lf 1302559) (lf 8560226073697495678984) (lf 1302559) (lf 1302559)) (lf 44535120437257) (lf 9224444023324234301610) (lf 810742501127651352))) (node (node (node (lf 40133852209159) (lf 113261777895476) (lf 40133852209159) (lf 40133852209159)) (node (lf 103915460059301) (lf 1062930883168108564) (lf 103915460059301) (lf 103915460059301)) (lf 1071971074416623758) (lf 3178765)) (node (node (lf 2080497671) (lf 950352989795991572) (lf 2080497671) (lf 2080497671)) (node (lf 64324987297813) (lf 801730897383931940) (lf 64324987297813) (lf 64324987297813)) (lf 14564368537) (lf 3473749)) (node (node (lf 1677910035) (lf 116011228954686) (lf 1677910035) (lf 1677910035)) (node (lf 12685050028) (lf 1062953972912341048) (lf 12685050028) (lf 12685050028)) (lf 7047258181) (lf 12482797626)) (node (node (lf 855771350710796430) (lf 9002776796880513089548) (lf 855771350710796430) (lf 855771350710796430)) (lf 128107668971721) (lf 7449976937) (lf 7600959361861928157208)))) (node (node (node (node (lf 1138823) (lf 13825064988) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 855761998687174670) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1679437) (lf 16443662549)) (node (node (lf 110512261243017) (lf 13422559304) (lf 110512261243017) (lf 110512261243017)) (node (lf 516135) (lf 765703206855852070) (lf 516135) (lf 516135)) (lf 114912656949392) (lf 3473695)) (node (node (lf 114909770817679) (lf 950352990869733412) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638441930791) (lf 855775192826708006) (lf 34638441930791) (lf 34638441930791)) (lf 2056347) (lf 3482023)) (node (node (lf 84122774184073) (lf 6272532570977943535624) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747322053) (lf 1062963873886077008) (lf 117111747322053) (lf 117111747322053)) (lf 7449927719) (lf 13087244384))) (node (node (node (lf 4630683653) (lf 116559776645204) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 1044923084413141012) (lf 127005875314855) (lf 127005875314855)) (lf 130306155323589) (lf 2056435)) (node (node (lf 10403045515) (lf 950350789967396872) (lf 10403045515) (lf 10403045515)) (node (lf 92487031319406406334308386) (lf 130852622024760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 134705007206549) (lf 3227955)) (node (node (lf 12013756563) (lf 1062965521677123622) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 1071960076816597034) (lf 34638576115755) (lf 34638576115755)) (lf 778319) (lf 1597584)) (node (node (lf 3959676955) (lf 103363220275208) (lf 3959676955) (lf 3959676955)) (lf 5302181895) (lf 1925227) (lf 1179772))) (node (node (node (lf 2617368583) (lf 12483657786) (lf 2617368583) (lf 2617368583)) (node (lf 127554691563656) (lf 765693304271880212) (lf 127554691563656) (lf 127554691563656)) (lf 100948774286038799349235726) (lf 3227907)) (node (node (lf 95117487743109) (lf 950357387439915022) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929061900174174208146) (lf 1071971071261786192) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1728663) (lf 3408201)) (node (node (lf 117110136283283) (lf 950373882530496562) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816351084699) (lf 8707908135768241799218) (lf 102816351084699) (lf 102816351084699)) (lf 1990885) (lf 1409059)) (node (node (lf 10551960982613777367054) (lf 7010402336126691033100) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 99135754527527676485877828) (lf 130307900154029) (lf 954857689203769368))) (node (node (node (lf 9740205143286557491204) (lf 102266795671606) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884139) (lf 1071960075340202004) (lf 130304812884139) (lf 130304812884139)) (lf 53331750412365) (lf 3326221)) (node (node (lf 113809185431691) (lf 1062965520469164052) (lf 113809185431691) (lf 113809185431691)) (node (lf 99517816152213) (lf 8560090981101837107236) (lf 99517816152213) (lf 99517816152213)) (lf 761931) (lf 3359067)) (node (node (lf 10268893331) (lf 129756533588076) (lf 10268893331) (lf 10268893331)) (node (lf 4228341791) (lf 1098992666072973368) (lf 4228341791) (lf 4228341791)) (lf 7315693605) (lf 13422362691)) (node (node (lf 10805821584) (lf 855760899175546892) (lf 10805821584) (lf 10805821584)) (lf 8560226109437932765320) (lf 909393) (lf 98967321215004)))) (node (node (node (node (lf 1597579) (lf 11275583518) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 1044938477173276686) (lf 99517145063557) (lf 99517145063557)) (lf 44535388872717) (lf 16443547829)) (node (node (lf 7379454317793767399558) (lf 13690994764) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 909375) (lf 1071950180540858410) (lf 909375) (lf 909375)) (lf 1745107) (lf 3195173)) (node (node (lf 114909770817673) (lf 950363985986175012) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015642841255) (lf 1044938478783889446) (lf 105015642841255) (lf 105015642841255)) (lf 6510321741) (lf 3252619)) (node (node (lf 119307817394313) (lf 7674512142180183867400) (lf 119307817394313) (lf 119307817394313)) (node (lf 125907571875973) (lf 1071986466303623276) (lf 125907571875973) (lf 125907571875973)) (lf 16040911047) (lf 10604380190))) (node (node (node (lf 11074084997) (lf 918834390816620598) (lf 11074084997) (lf 11074084997)) (node (lf 1035920284480454790) (lf 6567779561946705330196) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 130306155323533) (lf 16846250171)) (node (node (lf 13624500363) (lf 950367282642059272) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 114361827065936) (lf 100617462112403) (lf 100617462112403)) (lf 9003002018649834406036) (lf 3359035)) (node (node (lf 29139004465171) (lf 116009885696042) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957843482) (lf 936846584397103154) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1585320401457348696) (lf 10201096216)) (node (node (lf 12550627475) (lf 882808890184990728) (lf 12550627475) (lf 12550627475)) (lf 15503843527) (lf 16846266603) (lf 113259362123854))) (node (node (node (lf 13355786375) (lf 14228488276) (lf 13355786375) (lf 13355786375)) (node (lf 102815948431499) (lf 846774596413046804) (lf 102815948431499) (lf 102815948431499)) (lf 131405666967751) (lf 3318163)) (node (node (lf 774698310208405636) (lf 950373880114577422) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579221) (lf 1071986464424575084) (lf 31339638579221) (lf 31339638579221)) (lf 6510288981) (lf 3391821)) (node (node (lf 117110136283269) (lf 1098994319501459506) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150620029082) (lf 9003074055346641010738) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1990887) (lf 12080021539)) (node (node (lf 105014166282391) (lf 9002677717688710758412) (lf 105014166282391) (lf 105014166282391)) (lf 128106595147973) (lf 130307833036972) (lf 100065759117336))) (node (node (node (lf 92918464454791) (lf 116560447045686) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739076749) (lf 9002947938064399990804) (lf 130303739076749) (lf 130303739076749)) (lf 6510223439) (lf 3277077)) (node (node (lf 113810124955787) (lf 116009886548010) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460757) (lf 103365099323428) (lf 134702859460757) (lf 134702859460757)) (lf 614427) (lf 3408225)) (node (node (lf 10671546515) (lf 1044951124778221630) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 1099008059235991608) (lf 12819325087) (lf 12819325087)) (lf 15906709733) (lf 13825064995)) (node (node (lf 319523) (lf 9002866868873060663308) (lf 319523) (lf 319523)) (lf 1663051) (lf 860241) (lf 112161460944924))))))
set_option maxRecDepth 524288 in
private def p26078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b04395869303a51ca6395872898931cb437684b08de31bfc5de46eb8de21c1c39786448daf0f6c375872b0dad1bb639086ec988f14a4622c49b09be12c45ee8bbc988712c40c98c418dd61cac3414c3f896230f637687210d16072261dc6450a7e2f4e5e98728987305f40d24c0f893e18742e2856a8d331c1c34c4c0b97aa0722344c72b0d112eee0be832493a307244d8c6910e661a1a4d7c4130a3126b60dd81e8842700e4109499b8a620e5c25e4569840e168c60741378aca15a409b82d68bc31ad434e42ab935a26bc10585e11776272418f8bf113a6302c136899b13620aac4e84c0b80c626ec12b823a97772eec14889b0977726bc105829f053a2eea4d7cc0b135d26ee2ce89ba81d302f428c40e581ca003c0744c3789e2136a228c5a10b9211441214c3589ea18b2618c20b186130ce03084da986304cc17c8bf8985f1a7c39286bc985b07841c14c2b89e230a62d9862c84d302e41344c27870a108c1ca46d38df61b4a612c3bb07f5308e099804302c1110e221851898430f1c2d44c1f877a0092600c38509560e4a5f8c20b0aba1594121801905b1274e10580170036090c2af82d8935b082c4d6829917e20a6c14b899b13a6272405c8c00983302940634c1589d6136a608c04b097205a2607c069048130262d184da97c7012c5f145e18bc226c460485e113620a544e8c64f13a5273e0e081bf004926ee03182428ce31c9433846558caa002a2f0cc150bc202cc05c81250f4917864dd89ad0bc2091c4e78c15040a17ec60389d0981b06fc1af49bb93760a5c32789c893ab07fc18982b6939b162c2ee49bb8536274a1d7c387088a0eba4d9c3850af212ac1ca499f840a012417d822e8cfb19f438f8672932b110421885188bc317844e046b58e461ad2460c513089920de1c383ae8e3701a426d470f8b3216d2368c7110e35178660689d51182304417d899f0bc209ec5fb89cd09561a0441b45e198220bc44d982fb133e30344ea870f132a00bc6078bf7139a0e142bc84ab0cb60e5420b89bb084627442c585c30bc1196e30186d10cb61c6c30a4c118e1e306c4e68c110b16274460c89950896108c607885298330814022827b044d30461028229181f09bc4dd4c0d840a163c4dd89c105fa09bc1144bc580c608fa5ddc9d3133602e45e449bb93622fc414989bb00c6266a4ddc9b1040a2fc414a823f0b42274a387c70f1376275460f8c0c93770b6c5dd8205137608b4024899f00221c3c6078bc5066a0b9c4d989c105a209bc60c49bb8b163042387cbbb05b60814114858b1375198e331870e8d531c8c3544c0f840226c460a82031366080460789b0978b0b6c5dd8205178a162c1148c1f84fa27025e2c2db1776306c4e68385040a274460689d50ae62f144dd8c15136230441168027008a01244ca899f0152108c36586ab04b930464e885851821306e102804d0b2208b22eac573070a00cc21183950c2617524ddcc0d13aa0b6c10282270092267c17689ba978b274416d82050b6e16ec4d88c15178a089a606c9d10bf6189c4e74bbb977626cc16d8205181a2fc412389bb139e0b7c17089c1133e2754024858f045e09f42fd89d0981b26ec16d820505be0b844e0899f13aa09bc024858f045d2fb61c4806508ce167c1e24bbb85b60814606899f009204cc60d8bbb045e155c5dc8c1904d22fb405c89c9053a266a4d7c9af1361306e60d8c151362302e60589c0983b176c2dfc5bf0b82146260ccc191361306e60a89b1181a267c09982db040a0b4460ccbf105220c7c4e442398ad6009411c8025182f061c1944c0d981a26c46078c1584de2702609c01b04be0b5a607c2db040a303c2aa855713820d2c16b801b04d5303e16d8205045e003c00889af05ae15941354c0d981a26ec17689c113aa09f44e88c0f048e30462fd89ce981f189c12a4c0d93760bb44e089d505b608142c7822f00222fe4605c34318130a444e44c078b8609a215ac12b05691ae632d86b88cdf1aac3374c05870e01342c883aa98070e1c0268591075930061a88bc88d0313b4260465f82a2197c34046ab8e461aaa5ffc32709a618b2228c01704d1112e228850708952ff6206844c8ceb1bec33a4bfb8ce61b3e38f86ce97f3181c16b4bf7840a01342c8822a8d431c7c35042178aee00d410b49af86962702365c66f0d9603340a78394935702e42f1c5c904d1177e2ef85550bc504263998690820f041c00b8108935326ac4d48297135d26ae14782911355266605f8518932f265c4d782931331265e14e8291132d2fd605d851897e702e42e1826c97e326b414789b087d70fac1ef84da97df17242f64bed84160d4416b856504cd2fae2ff85fd16f12fa631f863d0ad52f9e5e181ef17cb06ec01243fd87760ef412143f787fa13441fb4be3870e12e42c683ae8b8b171c2e2851897c313cc0d34bdf89e606a25eec6ff17b71cac3754bd9837603025ebc523038e14f45eac68917a71cac37f4bd18802109a5e7c3b9081212242354bcd877211ba5e5c63b0c120b5a5e4c5c904d92f1e27a81a886bb06d419e41ab8b9a14620d0c1ab09a606821adc35d0a2e0d6a5e2c00f04d12f0e0bf81b903dd2f062f48104977f06f40f44bbd8a6a137c28e853e816b05d40e940b1816202d428c4bbb8ad21554024822e977304cc16a4bb783fa084a5dac04301c1) (q (ReplayFast.packedGroup 6 0x1462646ccf110ae320c2f2845509fe072253dc86100da201c3e9885f028e14a4271849b106a14d468e81f50dfa1bfc3808bdb0d0a12bc1c68c5d10b20f2464680c301b2043c37081b510ae32dc42a817319321bcc18c837f1786058c53d4c8d900e1f4c0a384e30a52347437f8bdb095e20d4036838d18ba21641e488070fa614a468e86fd0dc607d463cc12518d703ac07e885d18cf179c22d4c5d8b660fda622c2330ce51be607986f8984f189c1f94c13827612fa607c53d10c12f5e31088508c831834320473380b6017a395c03d008212f202fc05f09b51c961d08c748e47174c56a471f87720fd238bc60d0e2304ec260470d8302009236ec4790ba6109422a86e30db91c2e1fb8d0f071a0e5c68647078a6e31e237dc617181d1b2e1c286ca8df314dc68846f78a6a323229cc53918d51bd62948c668cb70b8432d46e18a6a2f5a36fc4e718b91b6e28e8c448d9314bc64842138afa084a228c575184d0ad61048450803b0074609420384060ad210bc1fd042d075629c81d48a8714d42a142b984060ae215bc203056d0aee10182ba84bb080412e4391870a0e421c9c38507250e561c28394842307f410844578a6e115a258c49b096112b624d84ac8a8314d42a041d98a7207620e8c53903a1075e29c81d688b714dc22d44558a6e115222cc53708b108560fe8214841f07f4107412d8d9204b2362c6c90d89140e38385028d1b1c1c34642338e3e08ca334c71f0cd11b3639286cc8d3f1c9434f46d58e2e1b82363c72b0dbd196639986588d7f1ccc35f44078d8e101a33fc6c70e1919e636386d48cd71bec33546618e2219fa32ac7230ca9154638585508a071be428146598dee140a266c6f50999101e36d8406825b19e4096400b8cc2002a32bc659001508ce32b800a83ff07fc119453b8a6a14ea68fc17503a714e40e94d1d89ce14f629a853c897713ac29884ba9a3705e40f44c73841631ca4d9c037136526ee10389ba84d308241344bc5840e2f125f9c20917e52fe61058bf887fb081c1fe4d198b422fba5e5c20b17952f261048bc8845f0814117422d840a08b21d3c387074d0eb61c383ac8c17128c3054139894a04e2115c2050455089e10282268483081c1204243840e090a132c20904c908fe103823e847b081c11e423b840e08ea25ec49f0979130624f84c0882b0e2c20a43a9870e0ea21d5c38707550f161c483c484db082413642678412099a135c20904d50b5e10582d685b3082c16c42d584160b52168c20b05a10b4e10582d29773082c5dc4d1782fa2f1a65bc37b196d34562ef85d31569344e1dd84da9a23074427f84569a1f0ee424683fa9a1b216c42e85d31a1710042124d0988121132683cc590049341624783f49a070ee426d4d0185da0bbc57f4cff8d821a4a67ec3e509b533ee0c283249893184c6244cf98c1a18b267bc37910a933d62978cf3835e0722678c52f18e130fe3098c3e9893126c2978c4899df16142da4ced99ce339261dc535187533ae0be81a6989319140a78c48989b14d46264ce981ea03e401246918e661a4405a4c3f8a5e30fa673c179192914fe29a853e99cb2084671c1af0169338629c817103a5337e294814718e108a610282288e4304ec63d46d98e421b6266ec13b0611336e3848c710d1f1b2434746b78e3e1ada66cc50d08e1335e0dc8be498f3180422a85d118f131f61dc848d18f9335606c8024895f126c2574c3f829e30fa669c14f0391334617381c88cbb002c37d865c99870df46614ccf8a4606bc34dc5390d35178e10485e2999b15fc2b54ccb82760722664c0b510a9331e24d813b096102d629c80b48dc71ccc3714c078412301a662c50109f2072225dc49f0975266e24f899a8e2b1c5c38a4cc3857a2eea4d5c9ab190533060c283289933138c64c4cbf82f207c40f381a9034a03d40a98c9e997b051c0e44cbb8a5e05146488c6d032526ae31d837d037a26ac65b4cb982be055c0124cb7830a32d60de81ee996706d46484cb189b20c92657c4090a3132b634687070e5d32ae0be84ef034932a6284850b06bd329e2308106994b13bc25f4ca386fa3152650c09317bd327e043807d00491b0639586c0993b126c1c784ac99370ecc379c7330de61332373c7170dcd32660a38192816b0de405a49ab93560d8264bc2b106b932561bf8bbe99270af4183453b89ca121c29d4bcf81fa2f3a648c145039108a62c28228991f06e40124c4d8a46313234dcc4d02e21c240e986c90d35323629184e7189a064c645c7010d0b1c843424c5d8a6a06dc29e86fd0e6605c41bb8c5c98bf317c3484c8988c217b2643c6390c6e15aa642c4a30c6e182a340c49f0d01320e31d837f0ca532062458c7f881231f607e846a897f127c29884be98f7127c25f44bb872e12ea63cc3ff089d31de2e9864898eb127c25d47058e0e1c12639c13305a131c60da81c898df0724636c6890d0531ae0d7817113a2074a050c183077a136a04fc09f001a0282634c6190c3e15aa633c147187f126c61f4c65857a0d6a631c6350c89318627a81a498bf1ccc37e4c5d8d22074a62dc4f5187131660dd80f503cd310e271849b1885314e28e8c5298af061462ac2bd0649314e0a48c4498a306f45df835f02fe061416a4c47829e311a627c37b030a2efa626c4e70a7d312e0db86350a7205d41588375067a) (ReplayFast.packedGroup 6 0x1c441a848708fe216442e87d3812a13c42d98d0e8df32f6c37f853e8dc30e3c25784250daa1bba2efc0eb08b112d62578bdb0dfe14f2091c17f004901c63e9886109ce048c03888350eb21d7425a85df0e021a14370806d00fe022408a819102da05c44108c59191e079a370c861096a201c3e985df0dfe1a2403886e102e605c442a8821189e3432370c861096a1be442f88070fa6139c09185df0e021b6437f87290d1201c441a86e11042242c42d89a710c633c442b81bd092203f41bf81ea934f218463b8d209217148c485860d10c6269666286449217123c42c848b10ba0ecc391c53109da303a370c8070fa6177c37e810909ce01c40d781d10dc203ac06181208df31f4c2ef86ff100e148c34480710df205cc0b888551042313c63888568df320d43e984e70246177c37f8bdb100e148c258860d095e30ac42c838f10b6122c42e83b30d121bf437181090df2208442e83b310c6148c64645df89ce150a25ac123106a1f4c3ac875d0276201c0a3814510be21442768bd70c42141c2858531098212d403f8089012a045408d8c05061a0c241b6834b0586030401244b58fa6051c42f8bd70a6212d40c7807110b6218c2ef85d3134d12d63e98071100e051c42f8bd70a62216c68a886287971cb432241238e4601c451a8d3710be1f4c43084e7106a1d643ae88070a460f6437f87010d121a1409189a5032201fc0b6817302e221544108c4f18b2215c65c8cb310a1048e03888610fa6139c3918d311a6e217c51a8807031a0f6437e810900da048c41087010db21bfc34484ed121614d441a886319e2215c6278855065a21443108c2910b20f2c25a8ad1079234f437943cb89da1884614885918ea0e3469588590c4213b41e58c7f15a616c46924723906a01c43e98d31031e04ec4d28095011234dc42f84ed10c6201c5eb81450a62214442d862109820eac2c487229a6f218469f8d370a3a1f4c2738071106a1d643ae89a50a7a28d403f80890e021a140c8816d02e605c442a882118b200940988d41870207a269fcd3710c2147424d87d309ce14d46988071106a01b40c6853d0dfa1bfc084868917b612bc1c68c5d10b20f2437988070246208469ec86319e2215c627837f10aa0c645654123835e1b840e880c301d6048a69dc40908d134e61d9845a9a6f1f4c0a388069a6b13fc22b4d3397ba12c2698c071156134be0bf81388dd31bcc3744d2d8b42090a2a8c65d0aa1349e2c183aa9a3b14bc6314c79822602245f34c17846a305a635c5d30c0129ee0268591045d286620084548eaf0bdc123832680e301c4430416f8d121b22038c16f023e045c0388a7b100e1f4c27383d903ea1bfc38086890db21a143ab8c7903211d5e27688350fa604ec0a28bd710a214c431084c1071a348442c8c0507b6169c12b43d98a4634720b7c16f10c10aae15e832282df201c0b780710fa6139c68e81f50dfa1bfc38086e30d121a141558191099631ac63c42ab8fa6201c53d816f1a3a1c0436c84e700e213b441a813b028a2f5c42885070a621884260838d1852216460283d906120ec41d982ab10ba044c235407190c2201c53d875703ea01c43e985231a3a1bfc42d872918ee1d6c2d385231a3a1bfc42d87030e2a1a2450c4d2598ea31ec0af83aa9a4316cc3ad4c778a46183463b886298f334843e94071900e29ec03887570fa6139c2918d1d0e021a1436c86ff0d121bf437181f5022e13b4298848f0916216442e83b31a4e21540b9819318f23492695c3d71a53169c3164d2789da32dc42b8cb31a4b21443108c0f98ea18b41c685a707ad1d5e27687d3027605145eb88510a3614c43108861098234741c686ff0d8e1ca442d88630ba6109e21284fd0c8d01c63e9886109ce01c21d0c70b18e901c603887d3084e06341d0470b80960eaa213c80700e21f4c0b78d1d0eae1c043428193106a29ec036880702de1f4c68e86ff0d8e1c2c42c807103ea1d5c42d8c0f07620f241d9885d01fa11ac09283ff0186109a607ca7b100e05bc3e98d1d0dfe1c0c38a86890dfa1b8c0fa885b18f22144310875b0b4e28664318cf10ba6215c30085e519051d6e276862c8e1713b42d9870b10c51d5e3e9818f0743218c42d85df0ba62dd2038c80714f605bc03688350fa6303c42c84e900e105be297886280e321843e9883514f601b4607885900e201bc403853117ae105c3ad87571a3a07d437e86e318fe0e840c6817302de21546358cb71432215c0da86e1014a348e62280c8874320d453d8c0f10b2201c0fa8c7f0fa6347438086850db21bfc34486fd0dc614c45eb84ed032631e4428862118ea0e341d04c79865a32cc42a885718d632da1d0cc0f10b231fc1eb85a70dc614c427683a118f231d406c86211a231874117825698ff0ec41d98c7f10b93246204846a87430e841d18c0f10b213b41eb85a704ae08bc310862c981f0e5c62e4bd789da04ec0a28bd718f529ee4308a7b100e1f4c42f81470a52138c68e81f50dfa1bfc38086e30d121a140c884cb02e621546358d1094f7201c3e9885f0a52138c53d8c0f10b61f4c42f81470a52138c41a86ff17b612bc258838f0c1a30ac42c4a7b900e1f4c42f8a7b091e122c43081f510b221741d98c909a4305cc42a8d11996e343642b8cf110c532460a385291a3a1bfc34486fd0dc63234431442d885a))) (q (q (ReplayFast.packedGroup 6 0x5f45bac62d034e2dce020858307da0eaa56fcb750bf62dca56ecadf0bf62b72073c271008a039a702c119023e1122701c26d0505380638a87029bff0c3409982d89bfb003c00d81629bf7003400c816294970b9c5254cc997aa072a5a2c5c904cd2bf66c08cb294cf148c348c1af19e61a443434a5d803605a251fca5d14ce2bf41768a3e94cf0bac1748a6694bb2d1452e82ef15dd13ee0218168839b168466441c5838a13ec0e64df988b213dc29e40ff89b205fc0c180ff08d537de28f853c9beb147c242853c8203040407fc0ff004937ce0238df1815e03826f7c60d097537b6024804d097915862b085670bd937ae2aa85ec9bd3090c2d08652885310a437f4de78a4214f26f0cc751bc231ea6f2cc6d19e1378e63d8c750266378602581609bbf30241214ddd978637740f78be70a2a0f042354ddd89b2060c2358ddb882200924cdc4eb1335376614c8a9a9baf010c02384bc99d337046748be59b8207b40f5818317c93756044807f0049374e05781049ba3139c29f4dcf8aae0b4a6e6c1af1b97361c5de4dc9837a07aa6e3c10919c5371626984d907f135de6bb8d1e9b870f0407d846a9b8306e40bf81e89b7f184c36d46f98a3a1be26dec863072134be0dc8d2e9b7705c437b4db98dfe31326dbc1b90a3136d623084929b6700ec0704db188ee36be20084589b5b182416a41238306048a3f9c17302e21fca64dc537193533860d78ce09b57174c3234da98ba618d43234c078292301a6bfc0f31afe0762281c5030e5d1bae37584b09b4f18e43294da58d4219ca6d1c28317e60a326d0c12f03110fbe2c7822e87c30fbc1f084da9b3f166c26d46d789061b5a214c6c70851310e1c784ae980f149c621427984f2301a6cec2610ad5366e0da852f0395366604b817d17bd365e1968cba8def051437b4d95828a064a378c68d0d8505ae34486f082cb05ac00881649b27051c37b4d919aba116a621c1730c26310a6c7c59d048536363448cf09b17347439486928dc31384370400b8cf2002a06fc04501bd362605c80249b0f1a4437e49cd8b8627326c2c1470a5206bc605cc0b1899360e6788d8197aa31326bfcd3f08b5310e1968c4283270cb40c94d7d81e607426bdc16d064935e628e853c9aef317c5de4d758b3216042b54d73836e0ddc0ea4d118b0e33962de856a98ef0af45fdc63b06bd2a3e5fd8390934b06dc1bb8ce090c719e435348618bd617a42b5485d8b120eaa42dc1af03a521661e284da90af28bc54782e91555115e22b81d08d8b0cf4362873090ab1034227482199e62f5429f48078c76194a3d2c17d03511d761dc84688eb31bfc256c6890e522692038c86110c6148403884ad0eb204ec0ae880706de20d43ae88590a761bfc34487a519e6215441047a580e2201c09d84ef093e06540e48cf109b606b40d78857104218ec1bf8c8303de0d842cf846717dd1d760ad815d0b66025c6888c2a8eb32184431852100e212b427788071ae6216429d86fd02121d6462d8ce503491d6643088630a42201c6b988590a761c0c38a87010db21bfc39486c7090e139403884ad09de1d6442d85d318ee31ec260862d0a0e0e342d3842507ae180420083b10bca1e9442e8471022e11a23acc86110c614844038d7310b214ec37f872900e220d425684ef093e1d643ae8531097e18343138d1d10ae35d40fb8179190606f426d859f0df535d603884ef097e188430e8531097a0e8c117809104ad35ce038883510c2218c29084ad09de266c615885b090a31dc39787050a8135c6041817b1ac135be20086589adb011c1d44d6b876628626b4c51d09be12041c784b499eb03ec01246f98df212c2676c3ad0b121132664c063048516e62dc865890bf317c29e485181220682256c86110be1474256885910c614ec37f868919ea01c427a8851104205e440381a5027621566788ce710ad214643084ad10b233d4431885f0a3a14ec37e86ff09be01c43448109100e06bc61f8851199204ec6788857198633b442a4cc9835e01c462d8cc89acf02440d44cf78596182a67ac85f10c214742568859090e137c29e86ff19ee04ec03888070d12218c67a882103e21e926b2c4d109b2069a67bc83500e233dc04887a4880f101c0054cf7900e01c442f886109be1e940f88821035e12b442c84870a3a14f437e810919ee35826b1c5b10ad5358627a81a698cf0ecc6334d5f8b2220da6aec6e70e05356e0bc81a888af132c22b4d5988ee2862256c86110be12b441a4ce582f2339442a4cf782da05f467b81d2895b01c404b851d09be16cc29f86ff17b612b409d84b11aaf18346154d5586ea06dc68f44ad895a2f82038c0710f49354e2cc85ec8daf0e3c29286d7095d35463958256895b13c426c83f9095a18b26a7c5270292184c2584d4d830a352e1c083249a93144c2274d478702194a6a2c5b30b620eaa6a1c01902c134fe3738696998f18346634d3d808200ec2254d37881615aa698c2c10c1534ae1ce83f486b30d6428c4d25807a026a690c01b02c1178e05c85e28e430e3422544658c1a1c8220ac5c508ca105268ac3b908d512b630684ac9a1b10342244c8f8766115a646c4fd08ad31fe02083a89853161c2ee44ad871a12b2607c40b0a311c360c3870c97bb05c40d781d097af2f7425649a78a4614fc0d7890b8dfa04240e8407190c2) (ReplayFast.packedGroup 6 0x38e02280e29e9f10340604f4d833609527a5c4870f593d26227844b081212527a3c08517c13d162458f43881211b27a0c5211dde12f65e9864688af1b8c084850109fa115a1d1c3a309793cfe20484890eb937e634b81090dce1bf46fc48218a4620826c3cd870a793cf623f88929e770efc26d4f3997aa127279bc14709613cd61bb88769e670ddc6674f3191160dd443f4f2f802600840b04f2d890e1b7a795c0951de13ca62048dc29e4f121c24288909e4b162441b4f23805615dc10a4f2182663c7e0248168842315dc1084f1d8812193c2364f1b9d16048219dc04b06753c6624385428273054c09c4ef589e6056c77a4f17999631ea78ac20b040e0caa789c22305052b2e3278aca9e23082c104835a9de3123c7784f0f827633c2786cdc3139d3c2e1be8807065634641b24f098b12161c63a4f078086058a63bc37d18ed3c1610c828c9923122c648469b86ea1a6a781cd811b353b6e2938eda9e03123c1cb844898670194619469b8a421a6a67fccff067d3bfe02c80249dfb08641264139837e04e2676cced08913bee04881a904ae09340bd8d8e9df310e46b6467d8cfa032232fc12b0cbd3bde204848b0899151e15d85470429197e32f86ba9baf375c0704ef5873a1cac6eb8ded009d35ae23a8d6a98ef0af463b835b0412273a779c39709d6307c04083f49de3036c0944eef8a4214fa776c17d100e3bae22f84da9dd305c40e844278a56109a1dec17b07793b9e25184da81c709c40714ee586fa201a771c589074d3b860be8edf812e2f8260fc389183d3b7633886669db705243754bcd891a2f326d7c47901e636ba0ecc47901e6076469f8dae9db31b9c37744c988021b8c32c84c914313b5e57f8b3b05c629a2362c6c518c53ae62a98eb89dab09344dd82569da705ec1214103815e040a768c17d0651040e02c81029d9f0fa41f382571abf01346af4ecd87520e9c60280410b06095a765c04904593b2610c830c9bff37fc1824ec7815e040a762c13305ad3b0e11d823d00ce302205fc0bf04d90ef61de8c149d83081410482828473082c16482388b8317042c485190c7e176a693c3e71a4d3afe099835e8b8316242e085da9d7b162c1164ebb8b86176a75cc55d0bb53ade2e1826c9d6b134c1924b7d863e0b620c0c3230652060416b4b7996f217d45be4e97849e3a5c12b4eb38642136a758c5570aca176a757c4771bed038e05980e299eb03dc67a4ead84be0d82755c5d105113aa611b82549d4f163c1164ea5878211c2751c3b918293a8611a80249d3f2f4c6314e9d877210425ebc481071e2f5c29e4e9b8b0e3a6670f8da70bb53a5e02e82429d2b147c6e84daf8bce36ba749c00d001e040a4c5c98b0bea263a748c26b0aaa08ba747c3890942136a746c51f0a753a2e06880d7004904e616181389d13133c26b81a2827305dc09c4e2b8416081c1934e2989460b5c19347bf82fa0c9a03dc583106d01e624284790f7d000603c800100f5359e0be8d669a2b0c34181860705b1310e2468d1497d714946214adf97d62b7a6d4c52b1b5136560b98d948daf138436b49d585c22752679c2ed1c5531de1be8c76893b148c679412d893a04b219dc58d0675016e02d8e2881cf02cc0734265817209926a0c1851a81353e2718d4e842707f4109445180661142743c5650abe17b43048652896b137c28e84b49d0b0b146424e83855e0d0412c828905e20a1a6edc14f1cf511be237846d0782376a60ac49f1829118e23d83b308a9105623185ec8177146405d84148dbb100429586dc9d0330fc2808c489cff06f40f34e7d83e205e40d48c59193d39ee28e84df104139e6250838909ea136a73bc0910b691bae30986ea975f123c7394197832e136a5d6cbad0be22eba523ca3f14e20b745234e759b8a2f7a1a9c3530a3139ce1c38389012613cc1fa4cc98a3a33246bc4e7189da12f2737c4f509420e24736c17d09b5358e1ec8bd519652c8e5b4831316451bd61b382190609104607b841108d50cee25c83ac86730cec28083388c9316b46b1464389c61bd227cc64309f21922735c0971cd316cc12b4c5f8a82317c0ea4e6789f2140434d43af808e16241d74e65801a003c0854279816609e2731c5cf0ad517862f082ba8133017404c4e618b0a01141154e5f8b3a08f272ec6030575099e2e1834504cd396e17e862c9cb3189c1844e578b0a092c01f822a9ca709247294e558d4a19ac0394e538b3a394602e82409c9f168411e4e4d80ba08fa725c05d1c93167411f4e4780a601ca722c6a11c61390e68c82509c83139444a4da59b4a031a71fc3c7075615541364e3d8b4208fa71dc05503fd38e602c810a9c6f175c2b54e3581722f22703c6211c0d35e626f8d789c6716845e24e318062083a717c0b91c5b018c0854e2b85d22c2a714c1971b41389e18284b906053896034806308d532262de85a11911388e1f48c048cdb19e43364e218bce11fc22c4b3f8c0e0b52531ca6314da2c041718b3e9be300ec0868df094c7388453182e915e9388616e82df1489387e2de85da9c3b0fb42c180410759381e27a815d097e381c2604e1b89e218b270cc4e508f614f270bc131016e009270ac4e51bcd384e27285429c231f8c25d87e49c1f018c6f44e0d898a132c29e8c5f03a5382e133826d01660a32704c5b10c59275630189d49c0f)) (q (ReplayFast.packedGroup 6 0x11ec3a290210e9a1484757885f0a4214f46aa86ff0ed21a247878c5a9d5f14840f8901b0a7935be3c88745036a35bc757501ba06e1d326b7c6350f22130c6b7901a9d5f3abc810874c9d5f3abc81bc6fd021235547378768a04b07c481247498a461d2281ac60d0d0140ce2768e8ea0631584641502182f239e2582c62109de4082523ca3f148e0b7c1718b049f2b092c7ca502f830a3a3a816c4e1187d40ae28784da81cb047407250298b0e15aa3accc4d028a1d620c9c1730325409e3828bea9b9f373c1164d8f849a363c12b502582f234d270cce190766364260fc3fb07ee0e6c60f43df87be3012811c2cb064940860ae84c0a03f04ec41049ab86f60dbc4d5501d82ba0382650c1791941140e2818da8a0371c9c6d450198176201a80bc52919793e0e38d8f82a02b06bc32149b1835e12744d881d29b6f12946db41ab83560d9258dc2491c952b9658d8ae505ca2c4a7d2c6071f49404e28485ce98db31b40c84bb5815e2ed26c3c523035e361a7bec02d1ef9404604881f689631384258500f891e1132806c3790a85402e2738d948a8714bc2a150098d3235527bbc5291eed32ee0d7817119753e661708fac8cab10e469340ad840202b40298654980313bc63a4037806e300272ec12b1f31196e0958e5c88a312ac32d8450a00f0d3409b43ef85fa0fba69ac091178d32b66568cf090c71b943498d34872715f41c98863042540160318104a007350428b8d46a00307ec0fb817919693ffe09184da9ffb17c47fdc5fb13193fe60a384ae9f770ee4246835989e20fd20f5c37f0c763eec0f5435786ae0d6279bc5291e6d0f2e376850107953fde2768c7481c318847a8409b8076026c00b80e0838f14a40a381c699b716cc7f24cbf828e148c2738cdb0a7930be27a8cbe866330bc1984ff5811a069a7f9cd9f0b693fc637f8feb10b53fbe04881a69fdb183427c4feb898e3bba7f4c4f11a053f9e0bb8c609de7036428a850b091e266c7808d0d02623e040698ef31971036628a850b091e0e6c06c84489fcb13c41fd4ecb8b1e3b2a7f1c4db07ca06a27f0c20b040e0c8a7bec56f1ef915260de863b06fe0d8215cc009000a0c4c15c854903fd3f7e72786529fbb15fc2ed4fdb8a620e5c22346099eb22ee4304851897bf025c5ef4fd982ee054c6304fd7850601c27eaca17165a0a9458b4fd385ba2d7a680c4a305ad017e0bd805e98af05f40bc838286f70dec62b44cd8d1e133261bc4ed07592dae61b85b494d32dac5344aff95fe0b841758af095ff2bfc1728b3a96d734045b54fd1810a023c756c025139e3ab27e7c17d034e0ca403e80931f05334e2948cd29f9b07c46734fcb8ad62fa430c82c50c153f2624285409f8f316c68b803d02d13f162a9859d0c4618b27e1c3b31afd2f4e5e98df69b0705146c14fc182d2069a605c14518150d7631a835c9f7f347409d82af0c1a0c227dec2190c92093a607cc0f0ad53eee05d86529f730a2417d82869f6f01a411f4fb584b20a1a362c6350d893ece31a82b10d893ec60bd808517bd035606a80dd0049398e3298e3306551786788863b06c2305c4e745458a8a152c2f082149bb31284251850d0a1e398a563ca2f158e0bb455546b78b060eb21c8c41d079e0e42350c3e7074d151e35686a10d6e151a503c0a90ad316ec12e42418ad2090403384da940328046ec8a0694030a8414d8a009f5f04ac0a84fad8c060ae27d5c57b05de00d410a4f9986263e626f9cdf31be20fd27d4c1850ca6145c0f74ef582f607c407c81e69a1b024c2798531072e266c2478ef507ea055460f80d31a19398613d8e609f4f0eec1fc4fa585f22ee27d1c40f08e13d960078f64921706bc48585409ecb02e47b24fa1835e35da7cfc205040e09327cec6890dfe1502214c52b08513e6e60d822d0b0a0fe262fc1af18bd10a620084770ba610a42a04f998d521ad471d8549057119b62b783d3000219b41c84ebd9d7a0a241134bd597aa33c27cbcaad153a0cdc5514f95807e3e4e2c2822c9f23129424f81689f1f181c1694ecb86023b2a7c6c0531f1700a403a4f899b46012475e822d05121554707c0b904d937a60de863b1906178c1b04b4d9bd2383c0c181ee96172d3458582dd16d53e1e2938f769d2339c4311426b85e209bc1a5826b05ae006c7484f85814a0322520ca4105ce2c127c1cc0910b1150e0a28538898b1c4c38c86e30e0a15042a184f7098a11526b7c5370a3e35ba7c0c13102c13dfe24f84a30c4509ae008800f069609bc135856505ad1b2e2ba84230d953df61e98390863f0c7c0e64cbf997e06e473e4f7b8a4614fa7bcc18706493dde0a385389eeb1d9c6fcc17d1c552fc634b8df90dce131422d4beb8a421502392c61d09da1c922e6c4e117d502fe2e680be93a70c7c1a889d317e209b2365c0330d95365e0b98d9698a33c446284f738816173a74fc5211d3e3bba7b8c6070c453dbe29084bc9edb387402083ad0b1a18b27b5c5ab07760fca7b4c58f0c453d9e29d87e29ecb0a2475e82828dd7148426f86ea9917322c0c84f6386860ca27b0c5870c453d7e16483249ebb13fc710463f8c7a18fc7adc6490c5908e616582389eb3129425182d49eaf0efc2354ea588123a927aac47f01e6179c6fc81d69e7b121c79e4f538c92095a7a8c4ed097d34d60eb81d5099634d274ec48d1d39) (ReplayFast.packedGroup 6 0x2354089810300822514255894f05ea07f42fa894c83fb135c0e6832503c23a4a081c03100ae083c3528675007224a402e82070942129401280a3018d00d608188ef006a015c01c892903fa22e41d4849f049220ec0a387f6806b07f445c810311de00d402b80391252127c1d48e1d1ca62514187857d066208521d4c94903fe40fc1c8c5fb129507f608188ef00ae00e449482070946128424f84d7099e01b40c781a70f8e1f740fe894f1f5612ac35289450cd607fc2ce858306aa15ac1c880010f9e0f1c2eb8ecc8723083414387ce86ab127c02386b7078e00020ffc4cf0c5907f602b84cf0206135c03681a711de063c3e38035007224a4106903f12963c8c35286d30cd607f446481ff0573391c46a41ff929601b4103850f0a1a12842528063015e009402389450722251c7fc85cf094612847a941fda07e030c0fe858d1efd07f64a280571192083428685051296113c211828710a5040e02b849f02ca062c26b84cf094a05a401e81a91172012c4a2857d00ee232401882150d4a19ac33a8f3711aa127c0398001000a0f3c0648947071e0ea202bc2db05d20bac16e88ef129e24f403b88c9094a304415c894500ae22e203bc0431f21015e81f894b0c4e25241e98354807308c44a1803905b60b748248e2912820d0c49e4039893e411c352866b007215f42bb857b0ae225144a5894f12920ebc70e88c9117200c402a807500e60f1c0c7833b11dd00e64a18039062624f4251830f094a0b641a189408073015c464904700ee251401c86a50cd61a7435489430462083408188b900aa38ec2cb894d03fa0a6446a41fd917225140ff824d0bde07f465345ef9172251426a84cf128e0fd41e787a283ff044403a83cf128d040e14c88d5020607f60f088fe80af411c03b894500721a9434e86b50d52250c0fe805703fd0ae624f84a5007a0be40b44057928223fc1c286d30b2a23bc02b86550bde253a02bc23109ae0c9c49e8313057204ac101865d066a015c61688d48cab128c252834305ea0b5a2f7c49f136612ac20f85a98f66047c4a34595893e129401e904483ff411c03b894500721a94335869d0d52250c24f88b900aa395403988ef031625040b282f3127a0c4c0ff85970ca902ae4a3849f018e033c05280ab08461b8446a83a9822e1eca03bc6a50cd601dc46485951286127c1d485a9117238741f48c7f129210dc4a585ef0cab193c4a645a98062127c25280551caa01cc477818b02c50ea603b88c900620ea42cac041009622e447780551ca90ea6353867f0d4a19ac286849f0a0a19544a485950b520f1c67683a88cab127c70e86b711720f1c02a807480ef1a9c33f86a50cd6127c0238655128e412c4a48e1d0d6e22e41e3802b00aa01dc803818b1e0e23ba32ac047093e195421c894907521654610504b893e0ebc2fc894aa08f411c2bd8571129e189c4a45047842a009c0158035117223bc82388fea0930b6c16e8f591279250e14b89429dff00ec25084a5015e3bfa823c49f094a41160cd81629e0f127c2528f06a08723d40c788bca08322dc0c788ec9cab00ac174818f1caa08527e9c2eb1fa540fe2c38f7ea07b127c26d4cf38842260a64eca690686217a53cc4e1193929a65348cf314860bac53c503b8c2e21821aac4231b790d4e1aa8352a00b04cc0b14bfb837a2fea7fcc0af022211848024de986fe37a2336c02d0cd93d960578f649217148c4854dbd807236f279bc0291c8d1be626f86f8872700e41c9457589c63fe21c8c5750721290628f8a409c53129471443958afa0e524e6c2731399196e173865a820704340814efb89c63cda01bc579006d1c9629887249acf359c77d4f0b8c763c2a776c37d1dd9132629b84c89d9f3b3c7664e2989ae38a2370c5250dc13c662728f189e0314c4780503985f601240b0416782660bcc0b3439580720e526c5cd8b1aa91c6e12180670e3540de1248e4c8f2f148c3cb503182ea26c267bc63d19ed401e0c780769b7b15f46de821295bb401c2e249df873a0e6c29943a38a620e8a4eec209001e007c05c8be4937b2d5453f82df16ed26864de89a105be26d24edc9dd13be0b844ed4a9f95ba2a6e2f885f515b51d261718748952f2a7c54d8295152d2a7e14d828f153d406e1e383c498bf148c62f5001812235827e1c0c900de3112691c0a501e2348a624c4df18913ea629187588df3051c37c4f0fa00237220eac1af03a90f661ec87909d5f024c5f04d63835e1b223c2c4e51ac5158627883f887b315841ec87708ac340c42b0874c8e8f14c473845618e8e1e142b0880706e203cc23f8c5f0e8936060b786fe9afb05c40d78d7c9adf36a4281872f09861c146fa4cbd8a4632f26b5c13b0c1a32b2650c1f1194132b66568d1c99bf360466f4d639bea35746b545038c6a14dc2008502997f12841c484ef1cd92f5e0798d72975f179c7e14a4987023ea2523c1fb03d9290626f8bd6947f29541478a4890bf291c51f82e105ca29021ecc85f0e821e443c287450e8e0f643bc84f1189a1bfc34487290f2a0e1c6788d1d0276051c30684c10f190f661c3847b197e0f646b184ed0dfe1d943ca86890c422eba65fccbf0f192ebe78784c096172bfc585485f975e1cda3cbc85f10b51d261748aa28e8f1d243a3852f0f2d1d262908748975f1e143ca87911ade1df45d7877909ca)))) (q (q (ReplayFast.packedGroup 6 0xb6c11582490d3a38c415b802f02560d5432d82bb0406153c2a5830f06260974356823300a234b4081435584021aec35c86af0ad209742db854d051e0a4432e805105720cc632789308573128c25082070b4208fc2b582210612161c49142b785b602a411582490d3a38c425184a111ea23ac10282fd056e1ae4357856904ba23dc2db828f0b1623b42d0856a856f23ec30182db13aa0adc476830f039a0a4c46642498d561ad412e82930a960a3c15b82bb061e04ac46681cd11d908ae14a80a905b623e44bc812b04562494718869d0d561ad412e854b057508ae05482fd1326196c35c86af0ad2263c0fec27d00e1040e497893b05fa2452057c3c70b6900ae057838d01861614286849f0a0a040c22781fd0492230c211802b0456219402484ab116500ae4618423018614141c6850d089e3ee401588b28493030c282838d0a1a113c24f84d7099e20d47dc81a704920ae447b84ab031e1f3215cc423108d09260618505071a1434227896911e6108c015c4ab005507f6002824703fa08be147892c83fb00140578247043207f424f84d7099e08bc09d84ab031e069c3eb422f800a16141238219051e23b44cf892e83fb0a3c45b4103800a02bc102849f09ae133c0048103048e08640fe822f027612ac0d387d7051e4102117c247000a08bc17d88f9054e23b2117c151000907f64b582a71259040e1028009000a054413e8834815f040c05781fd000908a614a895c83fb08140c6c00902a30a544bc4103815e395c061828881cb066c48340af8496395c1c680c30a1a127c28282fb05e209f422780af12b623c421184ab109d02be26b80af064e030c282838d0a1a113c12580e5095623cc47b842311da0c4c41f40e5818614141c6850d089e092c24f884f0496127c26b842312d202bc193893706262102057c24b1c9500ae24f884e800b127c0028917128200ac0578e571f2a387413d827d05fa0bec17889451192252c4a7893f11de24f42bc8450815f001448b894103fe02ae251849f0b1e0bf4311402b805624fa03ac4230cd900ae45c8941000a245c26b84cf015623bc0d3818f00ea252405780e51192011413d803b00560fbc3ed82ed129d039605780751292001448b894101ca29ec13e839081cb22e405780751292001448b8941015623bc0c784cf09ae069c26a894507f219b41e984230fb6252c176903f129d02be03a8005122e2504053c4cf1cb501d645c8005122e250405588ef031e133c26b81a7040a143425184a1093e14142c280751192029c123859d0f9a15ac05782fd129e12ac4a28d5f18062fdc1f385d7089902be4648941000a245c28685050452306c13e8945089e252c21187ca8157127c252804905f605a2053c92900aa00a44a0818f00e6199405380ab127a0b7c72e40ab8946129426b82d71ec60b52053c941000a245c16d82f11cba24f203ac005122e161445c894109ae133c022827b1cc208bc4cf824705e223bc0d38929064e24f402bc18f06261f42029c313107900ee24f84d5099e0fe41fd84391abd00e624f84a51e3d00d62c7862c800b001449f40098b320022015c49f0069001600289408013128c250857f19c9001e2de85ec800b23fc0028007023200e4494803b00ba127c01580091292092470e8835013a251414083f11b7a252c20e8946801300241c9402b807224a402e803b02320f1c04e824912920cc44a283cd128e00260048390800f0014106849f1172001c4a48257005600d61e383d307aa251477c8946805700ac02b820f0d4a19ac01c89290bea00d44a68e3311a9001e45c802b00ae00e449482070942129410786a50cd6001c01a88d500c602bc012804311de00060c78000806b014c03a4007917200ac02b820f0d4a19ac01c8929093e0f1c00388ef1e0e010c0c586b7128a0f3c4a38009129617c44a68ff90571001e45c802b00ae083c352866b09ae133c09d818f034e0d54003894480130a0421f80e4800f0f3c4a3811d03f5001601a8057007224a424f88c90062083c34e86a50d6a19d4335810303fa22e41d483c7000e25142c186b7074e012c20b88ef0192063c0028072800f00c402b820f0d4a19ac33a86a30da2198434e86b5006a15f4004818f00e6001400380c9071e0542004c3cf115e126447780ab05fe0bcc4a7893d0c0618541e483d109520e3c06480050012029c0398fad0392063418a84cc87533e34000807511aa063c00388ef05fe0bcc4a7893d1f5a0c3c4dd41fd8b3a2324106849f0492387441a8945050e15fc2da83c707e236f420f8946820723240188057041e1a9433586d30cea00e449482070a1a14144a4810303fa165447783a9128a15dc2bd89b31b7a253c1e68947023e07dc2d4844f092d16a6287850d0946128426a8587092a2184238859783c2194a2bdc417083e251c08f84968aef25144a48031041e1a9436983c70bea36f401b894d082e108c4a7894b0ae3161c70f43a986620fa41c9c5ff128d0cc6020849f075a16241c841fd92922324018820d093e22e412b883500e600041438005078e0f4c0648945082e3b8a081c949006a133c08188b9031e23bc17f862c8207232401c8929040e144428684a1093e129402e810303fa251402080250182044c3d941fd893e0e4c1e685a882071654477803100ae083c3528675006a00e449481471832) (q (ReplayFast.packedGroup 6 0x17c447c405789ae0c9c10088bf12aa258c02b89328403127c21188650faa12ac100818f1189089626784d7034e030c056849f11ee230c4c1895b132225a401784ab031e3ebc3e6867b048e397449b42218206085e03a89770be225e210ac92502a317c449141038002273400240a58412128c25080a4818f0a7c48f40ad8a1a127c2828d5f18060f9c22640a58b86333203ac0a500ea23ca052c0750002001405285e31c6a0d9c4b040a580ea029414c88d8814b02b4081823300ea000400282db093e258413b8367123623644968969014a168410b8bc90d4a005c33a823f0192105c06384231d9e258a056c075000200140568961125a08540a840ad820601d400080050462258410a8e590159040e000800500ea128c4b0826f04d6178c0a888d9053224b203ac1030002001403a81ff84de01c20a8c4d7047501d60818001000a172410484a3094201d42d0856b044208942c78e4f19262d1203ac103000200142e482090946128403a856b0442089441a4075925e07fc2cc81030002001403a85e302a101d600080050412128425282730432088c12f802502a2016426784d7034e030c286849f0a0a25d44bb88bd2086241c03a879912e2045c2268d5e83ff00040ff800482a30a6446d41038002001410480c302a2040c186828d045616841178303000200141a8892f052e25ba117c001000a0824081830d02a2030c146822b0b4207fe71a88db053224ba081c15106ce040c18484a3094a0b6426b81ff02a20d9c000800502060c2411785c90412128c25084cf0b4238242b5422f845e168411f8017179108be25184a505b2135c0ffc64f0651040e000800502a20d9c71a82770466172410482db05ea040c0ff824f045e135c1938005041217240818e351c621a9433a8249014a032441e825d053224aa12ec417093e0c4c49b842312662f242c6800f106d092647185fb11c107fe00080050412172425085a118d1054600080050b92082426b81ff042a0c240a8823b856a0c941a28b44845f234414c8914842b0d2c5a241ff800200142e4820906060c345a282bd056a05460568103894612846ba40ad849e20d2015c36700e10006000802b02a202b4081828f05260a441988c89045e2372081c02b015a0bc412c80c3041902b6148802b02a20a3c149896f125e0c7c46d400180560b6c05682f105ea085411981ff020600044b285fd12d1040e49185fd1241000671886a50cea19ac00085fd051e24d4148822f12f90006054849f11ee261c06481030906387400088c2846700c401788ea842b00ac05682f50416054426780090c5902b605689730bfa25da081c41f19e5031e4b4842112c902b64b9802b02a2082c00485ff12e900ae0a8810311e2254c01780a904b200ac48c82330d4a19d4063802f04b202a4015891904661a9433a849f09aa133c056821512ae032420b842112b63c947718013008200241fd423385b638c210ac0ad04b202a401580c3042a08a42c48e1e84530964106421584b2030c21b820d850e01c2056c259015200ac48c802f05b625542be82150d3a1a9433a86d30cd602b44af80c9082e108c2b8895a815b0e14480802f093e12ac4d9841f0f66255c08f81171176235c056813d1e6d00ae26782fd12a2257c1068955005618b2106c02f093e357c6018417078e03243398669041a000445d420d893e38741f489590bfe255a101c92f054e25e2100c96d0956258a0a8c151052a08020a8c1030452080c0a882f5052a264a101c1030452081c12c84a30942127c106820305e225d42ce82470b0a00ac6ec856b12e2357c2eb8bf68407040c10682db052a080a117c4a3094a0d0c5be4203840e02a425184a1124a2634718859d0d3a1aac10185b70b7615ac2bf898e841b18342678d288407097419a8291094612944ae8b7d1301080614789388207040c19a8337055e08bc14a84d70526080419282b68403040c19a8337040208341578303061208bc103829504b2030c10182331221080e1498103066a0cdc100820d055e0c0c184822f040e0a5412c80c304062394119c5a1049208ae25184a11a21080e100820d055e0a5418481e10c9e189c4c681f7022e17fc4c44201840208ac10082af0206247419a82330612096406186270406017411d8249850e0db211dc5d10b7a0ae2101c2571c660a4c468420184060a5411d820502060cdc19a82af0152096410080c30a22143425084a50526092418782bb05fa0d5406088cd11ca239c017812b0b423e6435c8391043e3a821c8c8cd09ae133c11f8e4d00a2069c4588657031e1ce21aac35506da086413e8bc5131e16747fd435585fa133c71982470c590aee10284a309420c1c4bc88db0b1e1684719856b048e16f44ba85fb12ed092612482b791ba07344c042498492073461689108493193c472423b82060cdc19a822f855e135c193828f052624c44698c2d11f9080e117891b040e128c2508295052625ac46c85a11c660884123856b12ce16f42fd89688207040c101822e84570a3c48a4203820602a416d820311e6246c017812b045508ce14a8924845715142a3825c8407040c479820d02060abc054802f0256080c14a835512d5080e095802f0152080416d865b0576080c2a7854b04ba1ab4119822b0432087c4b083ef12d908ae18780510475040e15780a90402) (ReplayFast.packedGroup 6 0x2dbc1708baa8af7003c52e457985c224622bbcf810a3115c60db8cff1aa9089e01f82268a9f2d041728b7e8a9b05c42738796847b08f419142ab85563b9415e823d8b4208f22a5c1850652400c71981ec8a8f3024726454586b636b41b045178a2a06fc608844e847b08f47bc823e899b2a4c55882dd154d12b60da86c4895305ec7a344a18a623fda24cc11918c1119609d816b19e1114640f883d0ff6212c4218d5502121bf4349872906ea06bc2978da91e3235dc6318847108a37bc424441d8a6221521f7c3ab09810f462798d0e878b121463543a98c6616e432343a78c760d921c8c165200a0c121c2c38506e60de441343859e6a20921aac52f09590d161bf8bfa820b02e408242c7858e182a198c531195d0ade27684da854f14c4684426b8a463e740e242499bc2059211dcfeb03a508ae19f80c31f69085e0068d42842b1afc124420f86ee08ba100c37306b906062428bd31b51029e15b86370c760dac115864d014e0c3c15882d306a9029e326822b040213d431d836b04d6029c15b81b50a5e18dc31c850f1eea08ec0be8e6f1cda085410b820f030207c40d385a30442321c306861d18c61cbc3468cd30f6508ee3178881189221fc2978513018e1bfc2a0853b08e6121443c87a9047621ea115c2010c760dac13580a7056e08ac198886710e613d40da82a7104635541ba8d770d26031c4384331856e18ec1b582010456193410b82a783e21e9a115c2a70456219a153c5170c9a346c55d8375104508061a2820110ce1d843b287d90c760dac13580a7056e06d429786370c7221cc273833102ca21c40a38643197a28bc306868b0d120a9c61586ed0dfe192443584af1af20f3453a4331840221cc3ec826b014e0adc0da8330840309ac05382b7036a08043f583370fd213b429786390a26031c37f85410a7611cc24287e30f3608ec3f2433789be30fa100c26b014e0adc0da852f0d920804345868f0dda1cc46a78d830c5e22a43928dab113d080613582b7014e18ec1b58345028a0cdc31b86390a1206d4100856b070a22041c881f5054e06141c08393846e0ca21c8c1b50d921a1c08485171a8226944184385814e09ac6c182b684031e4410084e7187e1e3219bc20b04121d9c7978a59145e297c19b81f5070229ca1a2c2b7068a0ac431d8637061e0b4c1b5864d06ab0dcc5a3434584d6029c15b81b50fb221cc1898871066313b418fc0c71b710c4e0b58cbc8623053c0a287e88577003c69042b99dea341a15bc63b10d209ac05382b70c760ae43f084f5035e14bc289864b111a376c44580c70dfe14ec5f5888508e611fc3ae8888857306bc31d86c90d121bfc626888c856f0adc31d888c856f09ac31d836b104e0adc15c81f10f550ae6053826b0a5e18ec31785090fc205143ac8c4d0dd61834380888b0d0a13b46f1900b1bc221dc0bf8d4a856f18dc31d85171a82193443b82d31a362aec0f48aa50fc205b418886f6856b12f429e426b8ff609ac3e184f510121d1431d880f0e860dac05386370c721924316860d0c96193440d852118c61cbc382853b1026025c15a82d31d8a33aa15ac5211776202c1588b49169617cc2a042a78c760dac31c851703ea07ec1c0818519f607bc5e5810f1c1e0044139cebd1fad09ae404863b06d6029c407881b09ce1d143a1818b0c6e18e431785091d3e3b6c306881909da18b463a8de30c92306c57f42698292206212ec1b70d35029e40e825d014e05e428b864d03d207c43db40a7814e20ca133c4e5090e361a053c64d0c5e21d431d888f014e220c10b825d8fda21d4456863b0a4636e43448cb3111d09261b98c96814f0dd40538c96842f085c10a423b9e023f6c25d80db185108ce2918afc825704ac017865f1f5908c6604871a845f33c4378835c8347327c0d1422b8c9a0852112c59f078908863168f9514d1085e31d8637041e05f428784f50302069c0fb8c090122393210ac6370c76316c107cec5177508060118015070e058473841518c3a3822063c52f0c5e142434487290392119432240a7a0121b0a052c4a51a0101d67c1832880af078408b81f68003054403a821500ea05441008001000a015c052898f1316189c18489d3053624da052c0c7040201d40a88217000200141a282db00ae08cc052820f0d4a1b4c28784a3093e129426b8ffd0be2189c47c8993014e0c244d982d9130a351c70e8d6103e9085e10b85f10bfa262210bc98f0bee261a10ac90f0be22442100c0750a1e194a0a8c0c7000200142e1827704d2000400280c702a201d4100829d05422602100c8e5053e23720a8c27704cd031e02b80750002001410484a30942135410b85c3018e054418189d30b4a40a41864151818e01d40a889810bea25fa0a8c075053e25e2063c0570c4e0c32053c49f082e108c4c285830d41029602b80750002001405380a5123a24941b382a111a202e414d826d122a15745e240a5814e015c03a892500020014052827702a1029602b8075124a029400080050606093c4e980c6814f015c48e805700ea00040028925054223441328345018d029602b80a500ea0852052c05700ea24940008005014a167414d891480af088402b80a6820723dc4c884ab1305015e03a8001000a030c16d850d0946135c28284cf020602b4227822104de09ac17e8e57034e089441a824700ae))) (q (q (ReplayFast.packedGroup 6 0x25162988ef6926f2fa449b46a381861a8a45cc00d043622e247dc49f11f5250e2718e808e43030c39049418ba61f9249fc14714e524f63868ea292772f2414446f5857a1bd2468c4ef11a232aa095c12b0d2524e6719808f17cd1a9e60b81850d4e095c63c8c58926f36741b0446f8bc611ba49ac61f1c11152e1c0854a8fef18ec3fb45758a5215d2488c4ef122124ce7888fd0926313cc7f1492f8abe3f122f0c37d0bc124b67cf8f52925705ec26d44158b8a10520f5c1bd03d524a60af83a2924b1bfc5f54475880211d20d1c17903e231640d143ef9ea20fba491c187046a0c9a256c52f095906ae5f481ab0ad5248606d8124923f025462e491999ea2f32322c6890e52191424e89178c1a304a47fc4f50c42057480e8b0511fe06821d0c5cf1ee6141c1d08c7a88eb11d4647491589ca2082488c15b074501d6276849f02fa39b41be8ee5064a0ca437b82cb00d2190c0488ceb02b6273c03a84b70df501d62768329093e190c704886100e9240609d8665893a26c434484c70cc923f6276862102ba23f458248ff96e618b247ed01d16e901960328467020923ee60488f9893e1c9429888f797d2303a473c47711ce36c2478c39d098123be23f8d910a8123b628581ad1e2d01d6276849f185601d2475c49f1e123072473cd5d0a81239623583d88e230e3438848e3933635ac25d48e197f2378a46cc5d71c05235e2478f6a91ab3e0c41b48d381b603d4206825f17b1198607e8661190122ce29488b291a3404467548cd812233aa464c4f51fde23160fb8c609187190c19446f586ce1bd245fc51103dd22f667c86f88cfb05f433e48bb8c860c9a45cc0891b1d22de0bd807d03510e66429844b089a0e6469b46f584321bd466383028c87136c6048fb6879714a432183cb1df522c60a788b0916730f42e6463982fa315431c48b18c260d52457c64f1f9d219610c88558d261bae34486c10dd5214e2ec8e36909f05647fa45dd88fa1772420c60d0df11a9e78a83250d4e095a41fc529193231042ba483b97860b5241bc381198120d608782868fef0dfc0de83648fbb23f414c88ce885f10bc21e85188fb700640bb88588f8f157c3e347d78276030c3eac5d105651bae39486ea8fa301b46c747cf827636323e6c2af19b91f2e0a78dbe8f8f15942f647a38b5617b23acc0fd1e891ce60f785d10e3b045c22546f78b420ca205dc53301751bc62f384628dd70d747df8cf080d703e403546d186fe3c3a264c4c91b511aee09f855082571a24360812a8d7303644e746b7881e173a35ac17b03511abe2728d8689931c9c2f384c88d53144c28a835e8d4f0afc6ea46a384b23aaa15ac5210c6a0ad21e8c38102f23c540f883d103da03f41ec467d89ea18b40d38b1b06510f461c081f119d2021c68b414387a219f40a146a18c9e2b1233ec7b3204a21222b8cfb5067d0f461e881430ae222ac417817d061e0ddc0c5852304b614fc29d84c7112a26c43d9813b1d5d15c61e88143031621fc35082db036a148c19a882f11563cc46aa81750c6a1a4c4d885710d121b040e5835d005e02a433e8fae8d4320bc4388c4b115519fe284851308911856245844a8ae7024c73b42b39d060c220a1c3d102861fa462686ff0e521a2437e86bf021208cc0da8523134a20bc43888ab039618d432385d100e2030c31a8381030a06d4741832484b71bf437f86bf0d1204ae394812a82870f4443f87e9189a1bfc39486890dfa1afc33f82db036a148c1b988ab0c6a33c46cd86450c8e0d7419f81430ae60acc12d86150e3a19d4064467f8fd208cc43843d190320f4444545dd81e6319a1e8c5dd07a219fa34ecc2f0f6519fe4178fcd0f650f462ee83d1113900d62c2803487a319fc66183d08d373b2c31643d18cfe148c3c4878d10fe338c08486fd0a8214ec23f88950f66228c04983d11e7e16642d785e91f9519fe33f817d09ea073c772837d17760ca416485a11f8e07dc34d809119d604ec0b480490a46127434486ff0a76095c2d988948d3708fc726800d1f8119fe33f837910fd19fe0d7852310fe22ac68f81090dfa2fac29d847f112a1ecc45187d3109119ee032810a8cdb0374789465da04e1cba2eec81911161fa42ee865d189e32dc1bd81fb01d603f462686ff0d121bf437188ab10e2228c7ae86c88cbb17743f4889d0cda313437e8109057a139c417837d02e2269c65880eb1afa1974451466d8fd2313437f8689115621c46b1882e8ccb1bfc7bd465d99221eca2eec65d0fd2222c44e85dd10fd034e0698cd48bbb19941bf81bd0c762d3442487b319061e343c481bd0cda022404a8ce90226047c08c8bc3196a37746ea84d3081a03047b6825f0b922fbc22585530bb919b6126866b843201c2332c819189a1bf40848ce3105d198626c8cb48cbf10e4146465d90321fa443f8c4d0e021a1480588708cb7371c37e465786fe18ec0de84d909aa406465a465581260f42095c1b506ba14bc68e8cf11b36334409546399ebe3f1a188cded1aa10a0e141883484d30c4413487c28c5f292c5894603907a0cb43e445f3966e0a8450845ef8a0e142c06045e387120e2c23483d88a4b149453c448189021e5a2dcc299162106761768a94832f06747c881968b6f006400681688b5316a452b8b2f05ce2c9a2d4c5a914b60b7c59545a985da0b8452a4595969e) (ReplayFast.packedGroup 6 0x35a413584b50d12221c061838d202e214c4c981ad1a8e35040f78e3507ad0aa617e81b31a9a0bd41608c2b05e20afc1c08fe1182e061415485590d1a15641bd836d0c5a13b426e8fe1030a282c3b585930ba2176435381fb0f72125c15a8ad1146a25f456c476b8ab215540208f528d1b2f9c01280f503f626b2154c1b305fa353417a862d09da13741608c2b055e0e047f0818507261a343f687410f861f8c3b585210c6a321c2b581b50a76351c2f486fd0bca1f9c35f86e30766116c1ae82a906811a361bd836d0d1a1dbe40e8cdf11551a366a682f5030a0e0450581810c6a14846a682c1057e0e047f08c17030a0e4c77786fd0dfe1afc37186890e52191c2e885710e8a204c643856b1a8e17a42f2881708c61e7427f8e8b056515c63ea8142836706cc2b8868c8c331864698468d90621fac456881b00e20d9c10c888d06ee21544d241b3805615c42d9836d04321a343f087ed0f861f140d983770edd1a362d9868d101e2214413848702e2242c14e8cce8d1b08642d9868d0e591f364d287f48e5b207479988328d1b148438888131e5a1fd22b8c2fd1a9a0b0441b824707023f840c2839306f616cc2d8862b205e321c3248d470b7a17a42e48f830a2235040f783d786da20d40fd42fd87ae220417e88310056206c18cc8ad111a0db46aa837510c90bf61eb88ad103614bc3f583190c1a188417e88a91df61bb43968c630fa2223218cc02b07ae15c44548c2b112e206c44087eb115a22341b681b5028e05cc53988b3063201b444f88a50f6a03f42458920863306d431a8147093613a40b98a1119e21a1c35f8c9b062a0c6419e457180560f5c456881b09da2204446836d06e608642b887270e5e1afc346835d0f9a33c22b8c1b50c6a14bc6d48647113e174425f813b19e21a1c3da86bf01b615c23eac1b519790f5e1eb80708fa3320c31380ce8ed730ac24387e28e2318d40da8523189a1bf437f86bf0d121ca46788d9b1a3a191c09d80c30c1a1f521ebc3670e22207440789590f860f5c405817309ce18d42908eef0dfa1bfc38086bf0e521a1463186470c1a17440c088150f3a086406d828704b20ce41578309027637ec3e8819087af202c12e87f509ce148431084ed185618b440985a70a7606042438701102a1b64250838d07ae0ec41d9879d1902205a388c21906ce148c38887ed111e31340da86ff0d12072480b813b1156038424f862109da18b426085ad16e61c6c126471184320d9c0d887110ed61f7c3f483730faf2ef43b7c6eb0dfd1dae0da8c4d0dfe1a24375901706e621fa388c367036218846158219036a18d429181b30dfa1bfc35f86890e52366c67887d70c8d06ce6268eef09ca1f8a0d8c5230ede1f843b5887709ce31340b986ff0e021a245ed87290db21a14388888b0df232f40a385750c1a14040d881b3032207140168c2b0c8e22142118fc28e2321dc0b984e70432127c31084ed185618b444285a70b5a121c38d871100da0932388c3db0e22064253dc83306ee207466787ec895305e42798ee10952190c11f850f0b42351a159c219056523c627588f08a0714ac281408f82fa056404781a6928f06bc4a346598c6a06d432c483b996e20ea221c4a7028e110a53cc1b7101d29d62ee8d3f1ae51b860d7817114e505260a486e0899311e42978635036a1322539c4e3202e051c6364a5f8dc6177252ec44705021122370c52b0b9a1b8437684fd0e5a191a52dc72709f12966069844a94af06bc0ea81d106e235ea52ac1af104d25064a087ec949704143fb493d9d3a24f2521c4f91b8e1c9a511c171035e14a40a38c6f1931286e1488a9c9423051c6f28c988bbf3b9465b85e50bbd282e179832493830e34213c6c70e52109a4dfc17109ce269a152c2a51381194632889be85a304d416849c1972a27041e98b8c91cb0a3c14b8b3087170e241c588e493ab0044168459d848e1672031c10f00c516762c2859c93a3393c2f9406380c6078476349918b6e35c22cec59d1c9201a44c849c3823236ca06fc0b304e2037a240c4e5090126fe28c8353017a2f224b1c59912c5259e02a8f8a92cb00fc4b283f1092a02744b38ea4933f13b42788c029183142446049938a123522221c2690fb110ce21984429323019c5b5498f8b0a1c3a4b0d04312c10ab62048e24854b0ab45c783d5137d0a8e15182a4855b0f341e789c285470ab450582a314210ab615682a9162126364c68af105be290a4c6c2dd05d2297a152ca1b163a0a9459842b7893e0ada4c5c5c91aa5261e1dc8df2833f067c0cc84da854f30141538c02930b22b44408873180e22a24c1c12303dd260605c81e5021516e62dc8a11051e282a2dcc2930b71033e12785a11d2d026601f809881971c3419340038196000c067497f8002232a04fc09d013e13d402f497b92f625c425588f492fb12ac45545f38be60a541498a2287570f1c1d549758b3240da4b3c05912cd25961f8896492d70f9c60249698066107c54780ce92cf045404e49658b32092c67747b9890a121c3dc496388c22fba4aec89f11520e3c44b495b89e202824acc80f06e6202a2e5c5cb1c1d170e3cf80f30f6103a62e180bf01d209b24abc94f1159255641585d31065253e2e9889e929b05847c08ebe929714c46f045bf896e16fa4a4c48b08123c3465744fb826613ea4a3c9d117b9)) (q (ReplayFast.packedGroup 6 0x1fea03ec17d1ac231840fb809300fa3924194832706e20abc178823b10850cce7038e6f09ea05f47158cc30432213c184813b14160bfc179815306e230ac3168c8512460094327864d0c92104c13185cf0ba20c6418f8665101e204c24382b4861313d40be88cd1189084675781f6805700ac108884a805700ac184431f904e1fd43eb882e8633137c720430983660844000838508a2220c40e888f1066355429181af021235dc37e88ab0a82407424288a0847718d418481b7067a1b0c382869904750c263fa88290dd6121c37f8e14842300ac108425d9fda18b2108c211103600044188319110108461088070845720743328832842308440d9800106ce086443b880f104e39ac133888484230cd4000838304560cd40d9800103160b6c1b681f7043223fc1c28aad15220ccc35e869f1c62084c10889e515920ebc566422b836613d449a8335000202441b6821904ae09347cf8e6b0b5a3b4c73c9001190e0bfc1798653190a07344308f8317de0e14002829311b9000611580010ac908ae0d98001204a13d40bc884f204208ac31682ff05ea35c4697830905660972115c1b300024094115830986fe1eaa115c10309ea24d481085ad190e4094329862704560bcc64286490b9209763fb87aa845716cc2d684f502f2213c49a8d6118c235c4125822a8207082c1048102845740840bc8c8717ce194c5f6819f094a3bfc00482b30419040e3fb876c800300040d990210f1e30bc3da4001836640841158103109a05e447e825d09be0fac18f87fb06e2147426f833506da05e4184800105f61f5a000c3eb1ac231841f2819f1dde06d437f86890002072a184c1b509be18d41b881791e9635e466486fd0dfe030c35f8689067e33c415a8259027617441438d610446000404f41038456213411581b3204205e447e825d09be0cd41b683eb063e1fec23281b306120f6c23984df07d616bc28e8535093623f46b08c611c3a0f940cf85050a1a29743138e99177a040c37e86590832211a1edc1b509be0fac28e8535093623f46bc8cc90dfa1bfc06186590d1233c415a813b0ba2106c6b083f11c3a112c4234309836a137c1f586350a3a14d424d88fd1e9635e466486fd0dfe1c0406186bf0cb21a2436c8cf1056a04ec2e8841b1ac23a0c0368e1d1d3e04ec2d3860d09560c241ed898f1122264c329431f985e32842ad85630b6908ae0d9902102f223f412e9025063e1edc1b8833506da086426f81b307d616cc7a582b50ba218d419a836d0f3a35e437e86bf036a08ac664431f836640943db81b3204a40840bc88fd04ba0cd41b6831f0f390fae27a862d0c1a3a7a18fc1b50c6a13d40bc884f204a086426f8e6b1e9635e466486fd0dfe030c35f868919e204ec6b882b50ba20a1c7418d2f056708246c48be684bb1e2434e41b3856606cc18f888c836709740d982aa863f0acc3f588ad063e20c41bb881b0a5e09be6708f770a721a4c13788a8863f0acc4568635066a09743f581b3030a20dc6a6854b10360db40fd852f036a0dd445490170d0e1a3c35f87311b52191c44f85d101b63a0a17ec52118750ace12e82b30366210c155c37d05550ace17e8a7b03661f2412e81b305fa0cd41b682b309ce148429f82a90dfa04243e642b389ce18d4290849f0c4213b425a853f0dfa1bfc08486890e521f346788d9b0c8e06d4476813b01860c7c26080e1056631ec30c83870b06141c2c985ab11e20fac2b5870d02da098c06080eb134e25522c9c583180a16d438783091b3e0c8432942fd84ba06cc0c2883706ea0bf43b787ec85fb06141ba82fd0f910dd624f84ed0c8509be09d872901c236a444f425d8366212c0d987c904de0974441881d1066333c1ba802b111d097613781b30b26202c3fa825d0ac9164e13781b30aca139c77786ff0e521a24290863519e20aa4323813b01c2139c4aa818104ba21ea1ebc48708fe17343f1426f8b2609bc1eb46cd99f2318a345c53d0f3611fc2e6cbcf0fcd09be13781b3109a12d417e426f84de164e0d985658056210a137c26f07af06cc3e4432f8a420cbc6b78e10865f11fc29084e50a760ecc0c087010fca1b64391426f866a0db40d9884d04de0bf63fd82a989ce313437f8689055109be3fd84ed0c4218d429081b5189a3c0c18f86ff01861a243948cf10c8e04ec2e880e118f6130428383870b060acc07f83710c9e1bac178826f180a32142e785ab0ad503fe5b98583070e04ec72f849f0ca6166438783eb07ce23c40bf8335024603fc5f785ed17b215940ee82d91f2e063c4d442b38416081418442a9830215c20d9c2fd036612d415488a9115a149c15988310fd612d4454830f05b6206c0fa81471eee405451186e1035e07241b8860d065e1a2c3168c2b0d7a1bb426988970d9a15d42e68a0b1efa28da159c2a905fa06cc25a88a90702353415f82f5058230ac44b837b111a06145058393182e1fac3c8878f115a206c1b6868d028e06d431a87910f1e405c4598687113e1afc42980dd05650aa615481b307ae164c01587e08b2712d4015888b101e361441344b58c421d6a1ebc33506da08641eb87ed0f861f141bb86eb0d263fc21ebc21909ce1cb477786fd02121c443e642a983660bf46a682f50c5a13b41bd82c118560bc41c08fe1030a0e4c1b682a90fc21dc440788851116313424381470dfe) (ReplayFast.packedGroup 6 0x1fa4276849f036a1f9c06387e511c62352016c0150fb21d843b28c4d0e061c54070837f190621d42f2810500de21b41e285a7005a21bc07e8cb509a622f441c88710bd63a5c316858f207500b600a80e11906179443a87d9189a1c0c38a806f10da0f142d385d3090a0414433837f0dfe1b1c37e86e30a460bcc016878508022864075887110d610941d88dc9196a13b41c68dc5025b047c1f9406f802a041443380e11906179443a837f037a029c037866110dd01be3ec8c4d0dfa1b8c23f802d10e2127c27685310a320ffc231845510d60ec424784bb072e309a016c7d902e6313438086850dfe2f6c37e86e30e12139c3af87630a6a110c37c8d930aea184430781910c1a00b441c8c2b10d606cc231806f0c4a0c5427f8403080a04b42a8410581c2320c2f2801506fe06f43ec8c4d0dfa1b8c37f87610eca06144d58cb701d603e407e886f1e160bcc23f8e2105920b2c436845b09fe1a341d883b3056e21ac438839b038d038600a87d910d2313437f87290d1221d468e8cf11b520aa4306813b1ea221b2063c5030986060205dc47f090e1fba032c48508fe1fc200ac071018e00042a4825f068a0b1431d837b037a0dfc5a68335020607a400a81fb0da2320c64a8061020a0194269816d09ae11843d480e10176188410c84c10e6e32e210cc38702460e9443040e1989a1c0434286ff17b6139c0a385751b2606441c6806d06b23d2c5658317153100560638071000215241308345058a18ec1bd81bd06fe2d3419a810303d20d0407080150516213200ac2191f7a093400a83d9023e044c1ed428b866a040c64185e509da188462687030e2a1d5414588471a520f12070c071018e07a419a810306f618ec0de837f169a00041a282c50a920984641832f01c20f7c3c68fbd10910f7e0b98c4d0e021a142738147032201b477e8c4d028e1be430685e50e061c541ef8847078a35a42d38e1b10890f7e3aa8c4d0dfe2f6c2ba838d01b60f7c45e85990bda214c30a43df89a60f7a1a0c335020618ec0de837f000215246418c951b92134c26b80fd17de0f642cc8ce9117a02ec310828b02be23c42488f3d157d02ee05d841702850cbe3b48fbd10790a2e2768621093e06f44698f511252152c65c83c31ffd07a6063837b0e821cf40de807100020dfc31d83450a922d3416282611f7a1f220d8c0011e0903fe08981fa818f07a4063888f00e206c442140c7865e07a4063807101c2313437f8689036a188429181c902760e8442640e1910605cc62687010d0a139c45586f9028e18340c8884d00da08641868dfb1b1d031e0da8c4d0dfe1ca437e86bf09ce01c400085230c6a3c0c68e807d0c8e030c30682a90276174427680c701c231ec26085070836082c157835d06820dc412c828b043203fc316441b89ce01f409d8c4d0dfe1ca468e860d060d0f5e0f7865301ea24ea15fc41b08a107a619781e9111e06d415f83131155071e247836f10a6071a0f4c185065e0f5c1c082bf1116313437f8bdb0a46051c27384af071a1a246628729062607140d686470186108c0f481ef0ba2221c38e81fa857f20dc0c282bf06e90f7e62686ff0e522f6c34484e70a46051c18984af198a06b41c686470e7207a21ebcc4d0dfe1ca42738d1d00fa0aa4306813b09da12d415b84c1061a03841ef432f8f3612f43f687e10c6a148c29a832f12821f94323818109921c9c26184e50fce11443f183ff18f90cbe3f087df06e618d40da80710a46036c1eb832f04b202fc19f86c30e0a14ec6bc87e31e021fa2197c07101b6105c31a81b50a46158c3f486210a62384429d86ff0e52191c2e88ef7065e1f9a2b1c3d700e2036c31a80010a4635e437f87291d56191a25ec7e10a461fb431a85551a9a0abc25e879a8aab1fb44a087e50c8e121432e44bd80e2000429183d717d61bf437f86bf0d121ca425e402b8a7600aa2a5c621093e14c43928e8511ed0afe6a682bf106e08d41c081851c5640cc25a86210d1a091c0af830c8a7327442dc42c185820c9228ec21f0619071e5ed8689038e1c842ba45178c1a04ec1578306897b06d46cd86350c8e1a8c1a044658c1a04ec18644518a5e196203accbf00e910660008adc882700046ff43f1800234521f5c00118ed0f6e1c58ddc879301844c043a180023b221b7c4f111ad0db6000866c86d700047134099848a02621b4c00118c90c2e000830a860f0004183430d80020c32182c00106090c0e000830286cf00041b7433d80020da2199c00106d50c7e000903e80ef000403b43098aaa0e8217fc07f18f10bee285851684430b6c11040759bf201d217ac4a50fb5065e01e819685e7147c47342f19d0a3d6a11dc4bd0a7508ae04a8e68836f03cc53a408f89e6023a0d9c49b028e15d437983c9032100ae6fa802a80fb2f54777402b8fca1a2c3f1400180fa00ac0d98cc300020db4425881b1c0e22a44188cc3111a06dc27a879102fa38ac427830902760bfc1798153185618b464289230f6a225c2d686491d1600941318fb910a622cc44f407d80fa2134000807d106606cc0158cc3111e0c2409d8377045501f60d9802b19860db4000833300fa00ac0d984f502fa000431682ff05ea35846308bbb117607dc32784d50a1a024c08f811308e23cf446f82a1131101f61998e0702fa330c03e813b14160bec1b8831f0cca))))) (q (q (q (ReplayFast.packedGroup 6 0x119439e84e70f261d8410280210026082c3a18161002a05143a581f5144e28ac16e8cba88cb11943c987610f1e1d0c7ba8521040a082c00a874b02ea06bc1bc80b513621cd4084813b0dfa217c29d86270caa1dd2232cf750f1e1e0423f84650e9605d43a180f312150cae103820b0702061419544819d8201c2142c28500e10f662a98dea87171714184438982ea12020f3c73707b2079c245838b01d60e2464087910e8a1d3427f8e791ce605b43bc84871215079e2628e6f20421e443be87450f2a1d340f38768898b1cdc1ec84c5071603ac07e84ff8a061e42262c4c50f221cdc1ec8473091a13fc07580fd0a071d343a089bf0e8913fe3c885590ace176c3be87410ef21d143ca85d309d20054502874d053a05c43cb44c58f2207d400a874489870f344e54289851201c225ec6131481101e07980ef01da101a258c32d1b7512be69e8c1e885310a422c421182fa084462d4479913e11e445244a9911a0ddc41844678f1e119600a874288b708246ce4459975a17dc2fe8bb2885317d42ff8bb082030404516441b85ca2a32096c11f02260e2c6ea40bb825a0fe2032c065133602ea0b7c0db0a6205ba202c5311801100e2738de687ff12143ff43df8c2e33da1ebc60d0e450ede1cb848f123d0dbe1cb836e876b188425040238022008c09980ca874b2364146439992320f6424685e2870f16b475443758a4a11946b4435f849e24bc74b435b961631cc53441e98d5207a41ad435997d2273c012835f059e24da1a0c0830d690cf6297814f0c2612c2198c30d02660c12197c4f11a250c5618a8836862f16dc0d343159dca38cc65b42f999fa3fca15ccabf0bfe2b02154c9d51b9d0a2e28a850b089209fc2234287886e197a141cc070ff104160e0801b0209099601e894c803f007c00b800f00360862113cde3181a378210ccf111d590856273817119163742100c61b1d0907a622382790891079e242865b17d5072624283c51c022faa0e3c4f90c1a04ec4e084c0838b0ddc33241b395160b7c54641a580fa245c74f416f872e12ec1b7848f0c2e0e62081cd81189904061758a26818f056428e402b81c20f0466b4015802a00ac08080c702f2148c7e686d119060adc07585e508ce0ec447787b08203005427a81790056031c73c837f1f9a1b4431d8103190605bc3d987b70f961e9c0008139068a15246f4893304c22f840ac82f902021e8c316416f8632005401580c709ea05e42918e791f9a1b440818c830f661edc3d68f4b01d617945f6853f1d02136c37e87a7094a128c3718d390f62218408080350c3e056418640c78f564094421409d829e35a202fc17903e20ae2016c15d0c422c1480e8c05061900ae015805f013a06d400a81790f4e1edc01687b311c63a8c3d780c70f61027602f81a50a463d2c2a086fd0d7e1e9c3d487b70562080202fc01502f206d447e809d00be00540bc8edf0f41017e00a817911fa06d404e801502f223f40d2833500be18342918f4b063214f437f872902dd017e6b084f5061a18b4125805e834b00540bc8e7909ea0cd41c08bbb1bf220dc0d980a7014a194c7368069034a340c0e28e871d8907160bc8ee11272069a0d9c01502f220dc0da88fd034a027425441a5802a06d42918f4b0a821bfc344872919960e0433e860d02df34743db416b84160814182409d8276148c0e4816b0f65017e27a8d61061a0c1c01f809d00320b64251805e805700540bc81f11a6a1d4400a817903e234d427a8e8f066a30bc199801503e205e46ad81a51cfa06e40f3810d1f12099419e8227050500560d984e702de00540158c4d0e021a146ca87a8836700ac3cd416f802a00ac0fd8c4f1a8206b43cd8c4d04661bfc0b7888e802b005401587a683232f0c16b410584be1512070c49f066101be1ba8328805b053c291816b18e100ae037802d002a029c291802b09ce051462682330dfa1bfc38086e30d121ca43428d9510ee06f464188830bca3ea44a186c9198a183443f84ff0c8e127c2e9887b0a6212ec657887908c621f2015c06f005a148c3ef80e101fa00ac27687ed020a1f841bf8cb509b232043f289410aaa12142808beb0dfe1a243948427039213e41c68716820b148c31a8373192e1f2436187d30e0a3d9a070c73f0e7600b400a80a70a461f9c01587ed08fe03840de837f190617942628beb0dfa1bfc37186890e5204143f289410aaa10a41e28a19084e13e43198631198a00cc062856d076e0ed435d410589da127c3a0873d082e14c428c83ff081a116423180eb0fc638445e18983091e022c3138c1e81c301bc3f687e10c6a00b43ef87e708fe2fac10a86fc805700b429182690fd2137c3f686131a6600aa037c06f196e03f41ec8c4f0226043c07c811701d606f400a80a71a8e17941c081851e2a00b478589ab05920b2c34680e1020a13b415b86f717da17b45f7839d0b7a152414383f72072189c2604105989a1bfc5ed83d90bca04141798143128615d4450838d08961bdc4294105914e250c45140e18fce1fb423f8beb0dfa1bfc37188b108b61fa41d882b680df0e0400a80a7030a00b4291833300de051462682330dfe223c3448729198a1b240e28647035a030c03885d107ad01be1c08185005a00543f687e10c6a31243f484ed00de03f40f78bc3064a142c470406f830a00b43f686351892) (q (ReplayFast.packedGroup 6 0x36dc102802501a60134224466186fe086230fc0350c3e0c12038c8b900e1079e0f3807082df05bc03843a5874a01c21acc35900e10a2e14580708cbf368c03840d581aa01c2143c28700e104160828070803f007c0384219843201c20d8c1b100e1197637a807087430e8403845cd8b9a01c232cc8d300e117062e0807086db0db403845738ae601c2324cfb900e1190e7b280708c7f3cac038463d9de201c22b1c56300e118ce7418070803b007403845d78bae01c213fc27f00e1086e10d80708447088c038427b84f601c2138c27100e109d613a807081bb0374038426184c201c2131c26300e10a3614680708bb31764038421d843a01c2068c0d100e1035e06b807084bf097c03840db81b601c2318cb3f05aa155c2af85b51869189640882b11019186e15e83048a3b14745748aed05c22baa30ac5c904ed116e2ac832883cf079c22d416f83ce05ba1acc1e706b100ae0f3802a80bf079c02f40d583ce035210cc1e704310ace0f382b285e3079c178461183ce24f2307c1e71291032e0f380ca8bdb079c7ff45e383ce260a2f0c1e711f5173e0f386a68357079c0d541a383ce068a2e6c1e71e3517060f388528b7f079c47c40d383ce034a17fc1e705fd164e0f38dd48b0f079c67a457983ce3bca091c1e7024515ce0f38fbc8adb079c2f0456b83ce3f2a2b3c1e70c7d15960f3892c87d7079c1f5423983ce08e22b1c1e71d1515660f3870c8aab079c324450383ce385a260c1e7139d0f0e0f38ce886cf079c5f2434983ce21821a3c1e718d10c7e0f386fa8507079c643428183ce2fa213ec1e717cd09de0f3856a804b079c01241c1899e135c0d441bf83ce29620d9c4d909a634120cec65308ba3a1a096c1e709ae01844e78bf50049016e79e889708fa2292027c1e7025a161c027805b06ce09f419980010416185c0ce85bd1c3e15ac3a3899b086e16642d0824f014e21840d9834d14c63cf4425419d825a013c02d819d06660d1c1a4860d06ce09f42e88ee506fe189c0d987471d723a5c41e87fb109a290c40f41b3893e265425985c0833b201c199414983ce136c7ff81dd17b104b6027805b06ce09f41998c9d1ea213b426085891d31013e02d836704ee0ccc000820b0292013c096837f19ce1fdc7e68179063e3c3c0d3862d1906002467e8bed033d04b60f3804f02920004053805b06ce09f4199820b03660d0c1a6831f0c5a194c2bf85990b7a387c2b58cf7025a07dc080c101037e0ba40ce41bf95720bbc546412d83ce16642de857f0ad600242b9812d034d06ce0f3804f0292016c1b3827d04ee0ccc000820b10be3d8475880a103ee06cc1d381c1037e189c64f8257034e05ec35c85030ff506ce1b3827d00b6052442f80011ec23ac420b8627078504b60bd8558814304b43a481b2809f016c1b3827d009e07d40508269025b28ac51682dd144d02861b3827d00020c7c1ff404f8292016c1b3827d04ee0ccc00087f7063e0a0c1b3827706661fdc00080a704fa0a0410581fb06fe320c0f385bd037a18b42bf85991fba00242b5899511a633dc167812d0b6a0284012808b009d04b60f381bd025a013c12689bb130505260f3805b06ce09f419980010416134c27a86290c5632740a4825707fe325417f81fa87ff07d4141c2690203040451e414983ce0004053836704fa016c1998629193a194c27884f509a6082c2e8828319ee0c5437b88530a06200440288030f821ff43ff83ff0291140e0c4884b10920274422428385061f24425883d002a12c440f42839002201414187c0863f161c7b8405b8002016c0b284f503ce000402d85b7063e04ec1b3827d04ee0ccc105862d0c1a161c7b08f711d621fdc20b83c3074e273c01e82570312200436d880287870ccc000837d06be15520c4c5031095016e18f81e709da127c1b3827d04ee0a041998001041618b430b84b70aca029c4298189068e0df4327837f0a3232bc20683c304ae093c02d88fa8787127c0008ec30b4a0f0c085856d0ac605542b3456d82b6159e0fa8a0083130004053849f0ca616842cf85eb049e136c097856717721fdc1d381c10ac600340ad81888acf04bc00088371cda061c15d816103ea042c01e81210f410c8e19182370479159674d834711d5158e0f3820b02c200941e1892a863f079c18f85990002082c2bf85bd0ad6387c1998be900120d9c13e862719ee32141a681330c56265425085b702d200f42acc9950b3215fc3e38d8f195e16d421d871e8a973d2c3da431f8c4e0c7c199863d190a0d0c329431f83ce0d9c13e827706660004105854b17720c7c20b88530c4e154405387f70ca60d1c4ca85ad0942155642587fb0a07050c6ed881e863f15fc74c857f0bb600042a58bb906660d9c13e8277068e0c7c281855505ba0bac595829516c115562aa8afb052a2ba22aac2e115da0a5458745038a062bac14a8b028a0715541728503052a2d0a2aacb2f052a2e022a8c551123625b417289508aa315442bc89268aa30b74175895e863f000418f85bf1ec1152e77283328a8b370462782d50fed149629289f905ca27c2292c2dd05d627d228ec503165e0b74595450385d60b9459344ff89fe140c5a082e716fd140e27f82ed05be2d7a27fca8714ca0b8453744c580f21332232caf5161a0b84580407980f2119423f87bc88cb01e43dd420b8f1e) (ReplayFast.packedGroup 6 0xccc02186070686201c03287c3103620743fa84e718a614846e8817105fa206437e85010c3a04241a481d101e6205a032c60d0002082c09e806510621fac4569015028a22a41aa861d0d260d246be88a480cb1834000820b027a148c03287c50fda376c3f4861d06921f9c23f80f30a82242c37e84c708ae0bf2032c13d1f5205146268f391065010e313866d009e010c0ff821b00ca13d41a08a9f0002082c199864f09820e9a032c58f0002082c09e81ab05f6185c19982bb15362a7c1a4864f074e06b42608923062205143f587df0f8a1f9c032852306f205d47068d7e86231f0c40d881710161fd427387f306f23d5217dc13d04d20aee51b85fb147106ae0008f8106660e9c3278a9e8087189c3368001041604f4050835f0cf20aec10b849f0c2e13b430e84b70666010c12b824f0622164c7c0812f0356377a021c001041619b41af86790666189c09e80a1096e187430b8217009e010c17d832f1dca0d2424984c4865f13b424f813d0142368415b8ddf04a634941f18ea3098906ae1be8ee5064606aa17dc4b9096e13b430b849f042e0aec1058f4905f616fc1978fa71b4200f42ac404389da000415d820b0086375c12781611f0204bc2f0435f827a19b405086270002082c27a83410d1a359c2a584cd092e12541af840900ee035421e8131014e1462346cbdf012e05dc6088e7486bf19b427a813d0142189c027800106763d242258505096e0ccc24a8eed06bd19f626a84d718c2065c5e34679827a00040b280a08cdb189c0fb81f50cda024400082570b1e0ccc7bf84f500ea39b41be8f71196119b60fb81f5012213d402780010666189c12a82570b1e3dfc38d813d0b4230244038195068619b42f885fb15062d6416f8b7a8cdb2de433682df150217d4542466d96ae17d45ae466189de30043858c7a8cb3279c17089e885070a0c32945b797da17b22b7c2dd05d62d6a1e6c3cd0ade25a2034c01700d217b2255cda5176d0e2642587fb103e20f4423884506f20e2220dc84b0ff6207c533883c809f013c09e42ad8906225a0fcc13d03f20402121cab908362a8a066c2ad048500ce01989b3095619e433b80cd0287050c45444bb95b22ac41758a92885b10ec216445988b2291458682ed1601116622c8a7f05d629b222cc2e905de2dda1d1c50f1eb20d921c9c13d1bb6050a1b9c61709750c5e242847f11350c4e7b18326854713d40be800106fa3b9419485a100de393418b8e3c847705f419484f50c5a01bc33e85b71c9106ee0aa8024827b000443980010f4e08ec00a81bb000204f41898866827b08ec00a813d03ea13d40dd833300023b941be807502fa21c41948bbd0b421bfc344849d0276233472681a6827b08ec00a81bb035e0ccc000813d10e20dcc433837d0c720a8a1b9c23b002a06ec0008313827a3734438413d847600540dd8001027a219c533813b0476000409e887510ce13b400a81bb06660c4c4368485038e2492189c4ed093e18ec105816f0a620e8c307886b1e7a1aba09ec4ed093e0ccc31d823b002a06ec0d7852300021d7c3b1820b00ea21d43ec89bf189a1bfc344849d039604ec017813d038e21b469185310746183c43741c78e5212142e981c685470c4c3ec423b800220220ddc001104501ae091806b0049017e32781bb0436017c00a82050476205c24580fd07b508ee11d82050376086c1e181f10cd6017c00a8453054608941b98a1705322c5c68c829316590dce02f8015037619ac102821b078607c422982a3044a08ec06d84170226045c0e689f713722db458b800308f63b744b342a38f8e036c151423b80be08ec23f82050376086c02f801507260dca11dc20500be00540dd821b047611641b9c959037a19641b985e288b300541c9c185182e09f41b9c0fd102d08ee0dd821b01b6081422987c704760a8e0c283931a9a305c5f785c104fa0a2407a83330592009211dc20500be00540dd821b078607c433580a712b208940de8659169a178c08b8297163108963e18809065a202a0fec5210c6a08ea0ddc05f036700543fd405f840a017c000833301b607fc0fe81bd06fe3f3432c83a7036603e407e87c70a8a077408b844b009a306c01284a5059206ec11283b7037f26143f541bb933e136a0d9ccb7196a2f0c26c82d519021f1a0d1c3731119017e325864f00be11643e381bb040a06fc024804d0436004411182d7007e068c3a38f690546134c0d9898f0c590a8e731866c837f03d45e480db0c9e0f0c08982890b8216642d08255109506ee06d80f501f2193c32582050a9227345f7859f03760f0c0128123022e129426d899f089506ee07c82050022013411181bf022e314202fc64f08b21f1c1028bc300be145420681ef0bc6134c0bc818500920e8c111866d05aa0d1202fc64f08b21f1c102805f001a005c0c183670bc632d428585111792060c006820501b606ec15185c10b3e01ac0a4899f1c090a8e06d82888377003410285a100d217040a4899f089d017e3278bc308b21f1c102805f004a088c10d8e3d03760d1465b82d483772f24151405f840a193c5e1864b001e06ec13e805f09ae061428c85311bfa1984336c8811036223445487eb06e624fa22cc48b01fa10246408dc309b2192c32781ef0a1606ec33641a389ea068a214c4290bf61162345c1bb1e9d1a1e00a88ac8cdb))) (q (q (ReplayFast.packedGroup 6 0x21140358849071e06220f9c2130d4a1b4c25383950ba62132031c13d00a6154409d824115ca04f4257884b0ff620f4035831d2062207a029c551031a018c12082dd00a62b9a0dfcb7105ca2cf204fc5570b0a16040df8001027a217c1698f5905aa027c2bf834b041a04d42c1862b0d0207cc24c81a683e704f442f834b041a00047ac801100360004105813d01b60ffc29986570bd9027e2c2813d0b02217c09a8011100e18ac2d885af013e069c26d81f917da291a0dfc13d00023274169885e836700041058cf7062609dc26b84188067108c01941a981ae0d3a0c6c2eb05c212ba0b1c16313ea0b7c4fc416385da0b9c4f840e78686201a072c0bd1331038e5c485fb170d037e7eb80e9051902b610282090509026613a879f0f3a1ed43d48a6704ea1e743cf87a9015a1ecc1bc809881571ea43db879d04ea1e7c0d787b5066e1ecc05580ad827613b43da87b70a5e338c3498109038e1bf43d7853b13361eb2055c7b504ea1e7c533879c814b1e743d587b50f3609d4799879e813306bc6bb87b4810b00040df40818a0e404a035c1b31095015e4c68ed6808b00d41b9403b913a120c44a40358b9216f4142400d92a6247417188f4800b0014267805700760fb434d800500ae306c24f800d075e00d201dc005001a127c6af82050946170421b84d5099e16ac1fd400d80ae0014026849f1abe129402280db001a387401d816303f623a445a8903031e1e6201dc005093e003470e80451abe036c26b84cf098a06a2006c005008a09c424f8d5f040a129406a80db0b22144426b803b1dfe0174042806b001a1f72022c00500ae127c6af850d0a0a133c80780ad089a0fa434d84d717c20112035c4d500d5015e002849f0b22128c3358623185501160fd849f000a357c26a84cf07f610dc223400d83e6193c0f74005808a0014006866b01be174c4234045801a19ac4264005808a02040024045801a011417b800104b2135c02b83270092081426a84cf12ee09fc0c683f907e60d8c072809880af00340008081000a015c13f89768103003400089cd12ed015e10280df001a0114180866b00ae096432484d5099e397c1fc8eb91ca1015e267862d04b21924004800104050116006800100ae02040028045040a3bfc1b64081801a020401a405780ae133c26a862707f1015e022800d000225ec0528057023a241a02bc205094a1354267805707e9029624f87b28103037c073406b8b4a376202bc0810ac501160068035800225fa006c205008a003401f84d5099e3e541f9803503fe0d8c002804f015600e4288850f0a1a128c25284d706660294116855300d6021401280c101c6015c1b282d5178a0c4a071c04f01c50d8e288850d094a020408a80c10049029604b809500d707ec0714035899e003401f806b012e00d4116406b89aa133c0068f9507e6241c08f81fa801b00e4006804500d6013c0ff800501c6133c26a83f90b0a3dfa035c4cf09aa0fe43138039001a3a24035400d899e13541fc86270072135c5f0800d00d7127c4bd89610fd1003626784d507f216141fa8039008a07fc035822d001a04f426784d507ea0fe428884d717c207d40fd811703de02941b186031c920c9a1b1c49f04d223ca052c343014901ae10285110a1a129426a84d70436091c5f081f503f601ac08b80c081c7231c487890908460d8a022c04509aa133c07183f90b663e6a223c90f0bf62432071c4d5099e3e541f9811b01be038c00282051dfe09ec1b6c29311b5037e06f80390a1a141425b844f093e128c06f8f61099a2734002841706c7127c4638909122623a4054803281bf13342868505096e113c10284a30b822734223848f09aa135c267836d06c631842d580df07f10d8e24f84a509ae133c0b1830103520d8c61a44cd888e123c26244b7888e123c10284a501aa12dc7d884c584ea07da25bc27b088e123c0fd890681bf07ec10284b701be3bfc0028293119d12de2868505089e013c48344478a1a1414223827f089112be0318aee892b1294098899489272efc4ee812288ef11dc685446586fe372222dc7130e321b8c38286f109ee14ea21ec51f1f910bfe04482ff078503fe65b80ff189d05ae0b5856687df3f8422d43e389da0fba1d3c37f0a89008e00d802286b70b6c1ad43739c160a121b7c47d18cd0c46104831082d705ac1054363849625921afcee31abe35b41464281850226bc13b4013801e004c00884ae81bb03741a7c21b05190cbe26083628623166430a42fb86de0dcc2bc85be857705f427a88c28547220400a880a84eb1ed40d5c0150f39018e15181ab04522c2c13a851d051e2b8c149829114122a2c0318af285472c2c02780c3041a2c2c114804f15f217f42f885fb08ca2bec57b896314120a743278af284532c2c17582dd009e3f4c1518229165617f42f885fb16aa2d842b78963142a0a7415d42299616013c11442bb8c9e2d42151cb0b05ba0bac42f82750a3a0a8c15d8293142a043c55442bb976a0a4c50a42a396160ccc58582eb05ba036c15182750fed0a8e0fb8aa88357149432c41718a421912058c0f305e502360d78523181604f2032c3330546010e0278001041619b403284f50682010c199834306960d3c0b8817d0f4a30e416483290c7219f404684b7004a0914058820c82e32cfc7d28fe680cb1834000820b027a) (ReplayFast.packedGroup 6 0x36c4a2410d8136212a083c0270136207a073c47f063222546f38a5f0df9030632a889881530ccc013879d1f9a1fec04dc043186901960328c348103164c128407981ae0f0a022c05f0ca500d624282ac805719ac0008035008a0824015837b068a033c16285548057383c0154045800215247eb802b021e01e2015c66b000201140158001006a387c7ee8eb90ab6193c2e78e96805719ac0008035204a036c2408fd7074a005c007801b010220dc127857307e2262c31b8dfd00563202040cd2d0702061413e407980f238d40e68081040a087c32783c281030004126810d1fad01e619583811a9a06141e183331b820bfc0f680fd1d0e0b5c10f80350ac901de3e180150fd5018e03181b514a9018e53c87f480c3056c0dd4051826a01445e586528077046460d4033826e09b2014c295156d009e019803b026a00a42d9862b0c4e009c199804f02d60d2c1a6806109ae0004105820d00c601dc2b1807f00ce093203bc13d03ee01da031c13d01b610bc0fb854b097501861a581350002082c0bc8185030608346c7856301aa026a01dc033005216cc2d6862b0c4e009c01d800104160ccc027834b0686039c0308cb517da136c2518f590692305c02a8dd30419018619980e7009e16cc000820b00c2018c282807919ee0c4c1a48f8280f31414030823106660d2c0278001041a13ec6118531027a09340cd809100ef152c24b84ba80c70d342d6800100c63d64304841509b5018e1a58001041633dc2aa841900ee0832030c8c900c500ce014862b0c4e009c01d8033027a154442f85b30b5a00041058333009e05ac0308c850fee155403c81f5033609347c183490d6d00ce313813d004e217c01485ad0c5600ec000808100661424305833303ce1fda040c627027a009c42f8079032a07d203cc189027900a60148332806705fc0bc82488053189c013813d0066201c6418ee500523272019c62b0c4e009c01d864f0066063438781bd0002166403083a312b6013c04084730fee0004105820d0152158c06a8f0f130e01e2054c20b00360b3c5e1827700aa2f02040c1bd00020e8c3fb813d041a0204099813507c21162040c001041604f42b180d51e1e36d45da845880c3079c1a58c8480ab03f45f787c7041a043c1d340338c9e00ec0278627004e00040198cf70622083411d8061047900ce09e803303ee00a408040338e1e0004105803306963d641068055059e1f1c2b18fe902f60186611806280ab000416a8bb9026a3abc0314033827a217c014c13b0835009e0008f950052015460d8f9300220124013862b034e06840be817905520b540fb8343010218c2013c061004e07d4000805518363e4c00880291f2a00ec01982a905aa0d0c2af85b501033eec743403380aa0632013c6270002015460d8f9300921a04013827b03fe013c09e8081145a2a744f08ab5155e2ae40548032810302041348a3c81030bb44ec8a29147228cc05485bb0846032433986770d9e198c2ea40618f42015610d8247005209ec0ff80011f2a00ec10580550b32193c313862b0b660ccc1a6806101023d6408382cf0f8e3bac230845d018200940bd85e3027a07d409080aa820f3d64105834905aa006409a8858810316cc123813d059220dc194817d207207d41f1826900e728c41488a2880c30004105808100c20b2c41b83ef036605f41a485ef03ea04a40834061826a000416a84d90002082c0398061004a058c20887c682c702ac09e407380e604f2040c13d00020c4c7ac84db17da01ce09280aa80ab00a4073833280a30c841684029800201540248f930666091c01d827b009e07fc7ca820b0c4e18ac2d685b302d6182c0b185550052142c040864f06c900a63fb8001041605ac30583351f2204ec027813d031e062c0c8864f0692171c2e2805b05ea13040b48051068219840fb8417089a045c0df8997005209ac4408831114a0de407989d6805300a403986670ce203247c280a9141e284c1708a0c837f013c09e81bf03e6000c3398669135201ce014807283e70a444f589ed05c227ba0dfc5951faa06fc0f989ff05c227ca0f9c0030cde281a0dfcb2905c22ce20c8c3090d6e0bd40b4418f9f223e041c5816482c7000410587bf004640e202ac055066504662d98c0280ab0cd4313827b009e07fc0008f95027a014c27f85a9015216ec2b486ad0d621acc35586cf0cd219d433180550232267453880290baa03245358417084225ac5364119827a013c27f81ff0b5216ec13d8053015200047ca811905c217545308c1b048e28fa08cc9a10052032420b8421084626f44b58a7c80ab04f40ff85a904f6014c054804f09fe00047ca86cb005e046417682df136a2d4c0c78c1b00e6091c02a8b14823304f413d8053005e013c27f81ff0b5202a408c8b710192105c210896b13790466000813d05ce2cf460d8247051e18ba029c16313b500ee02985830b0215fc2c285a70c5616c42d7803b02761fec0c6884b108a245440f403b8076063409e806302fa316c0d381f7023e046422c844b1e4e206a01dc681027a0634031817d18b6069c0fb806d023e046422c844b00763c9c44f814f0dae225a0c6c31506650626121818d04522a5204fccb70321018e09e81f50201014e09e85810b0a00042ab809f1772160c2bf85530c5616c42d7805300c606fc2a781f30ff6)) (q (ReplayFast.packedGroup 6 0xbd6000865e84cb000413242278002089a143c001050d04160008104803f000400f421980020862177c0010a710bb6000894c85d700041c84273800209ca144c00105110886000822085d300041a242e780021522172c00115fd0b8e0008ac685c300042b642df8002190a146c00105190b760008f1080af000402b42d780022c8a16ac00118a10b4e0008ca885a3000446542c980022c7a162c001160d0ab60008b868553000458e42a78002287214fc00117050a6e0008abc852f00044b8428f80022e4a142c00112f109ee0008b9884e300044e2426b80022e82129c001173909260008b8a848700045b44241800229da11ec001158908ee0008b4a845b000448e422980022c2210fc0010509084e0008a2e840700044b941ff80022e120fdc001167507e60008aba83e7000448241eb8002241a0e6c00112dd072e0008fd6837f00041b041bb80022e520dbc00116cd06ce00089e2835300044d141a380022d920cec001155506560008a248327000450f419180022cca0c7c0011669063600089b6831300045b14183800227ea0bdc0010be505c644b8015102505be00a88a482d70244129416789e216ac612416388123d5a0adc1770049052e0008abe829300047eb843f050904fe1be9022827b0004534413790120054439412d92b200540d182a2823300042dc410f80022392086c63b0b95041e2ac832481e30dfc2f140c180022b0c06084c4818b0f1c19d40c18002030451080c500020304510864f053a2e22073c135025e0c1a060c001020e00045cb80e7021e27f40788b91083e112c14480b9051a02b42fb85ff173e2e6c4238e3501821664327858503520432078c00101ce044c0878289051a25dc08c812d173e0a6c590859d053e2e240f08e2f1e7e0ee468784d301e104b6000811901ce043c1468591009a0a2405c8113015a38d406080fb0772193c1ac85991fc90306000810f01820a2208cc00101ce043c144828d054e04645cf80c18c9e34640608b8882330004073810f05120a3460288c1054e179414d8b210b2e38ba086c0fb06b1041e08b8ac281e3301460a8d5e81cf000456140c585422e7a060c297164102f60008ac0817720c444b88a5036e2232054c9951e49026e6ae8e8c811b048c73f408582c210140b44031806212aa019c0bd006501ce0fa8856809f0b6416a825f04460092021cfe90a1a310a01bc733004900a601489c917460f4c5d340298052271c1ea8ba480530f3c26140278bfa17ec5ca401385ee3c82005c06109de0d02000c00b002607d4000804f027a07fc013802900e600dc1768a1b155900de5508291159d00a609e804f03fe00dc02182ed153a193c01440438002013c0ff8a290c9e0a5451d4037804e013c0ff8aa10c9e0a5457040018002009e01b801300850006005800102ca009c3ad404f809e00dc009800b004e095c01e8043027a06243ad8166810309b45e48da6809f04f4199804f06960282027c081027a02840278333068602141488a30810b04f417482911559013e01b8013027a010c027408181020ccc1a1834b15220a445444081814204f201bc013001600da032cab30bf62ad202ac3dd0921013e55082ef145100de40f884b0ff602343e4401380aa004c01b800b0002082c0138333014e0dfc65b8cb51786372411281830ac6019408f87fb06fe32d426c84d709a637240278cb70002082c04087f7041a20ec10d819d029102061bf81bd03fe2d341284065809e009c56f405580261b441994013806e002c000802700aa134c0ee818502fe060c0098333044a320c0328c830c5a2ac459f8461149501960e68001041603d407e87c7074e07fc04087fa802701540f2818503ba134c01b80010416009c09e881b009e11cc242847f015603f41e1805b0026226a02ac037001604f40008333009e320c64a81fb01fa17940758077103a206c40b84e70a420bcc29f88150dfe017c5ed80551a9e167c15b8818806f002c013813d0d0e0054199807706fe320c01b889709d201945f68085056e250c454408580160ccc1bf8077002a009c01b889709d20194641804f030a0734042809b113e255c24187b501fa124459282971751026e005833306fe01dc00a8027006e225c2748065190606140e6817f09a60004053820b0a6204b46f6872b04a601aa032c13d00ee0514343852f066600540008cb7196a2f0c15184d30326365c04286830a021ca41aa86470c1a252c4a74037827a01dc0a2804f06660dfc00a8001041613c401b8cb7196a3c3c5e18dc90546136419680bb010a05bc1ce895702c229ba01bc4f10666320c2f2801500ee1a1c000820b027a09d407e88a5006e325408b811312863f941fb88a907620e340b786dd113d00de07a83330002082c26b84d903ba048c04583f90c7a277c0f5400b81520ccc00580151f9a1ed2005c02700ca058c00580a9027a041c4568ddb1156009c01b8487018204da01bc52302b6220a005c0a9020e06bc013813d0a5e13d404d810d023205ac23f85410dfa1bfc344849d0396052c09f800b038e211c3a9874f02e2348c22b400b827a1a2424e813f02961ca423f8ddb0f0e1e2c1c9887f0ba603140ba80e7084e13e448583c7006e03c4005416b827a376c451887d026e056e32d8540826f0004105805b02de0c5a08cc13d1bb6195402788490712) (ReplayFast.packedGroup 6 0x5f4768816308d63d0c79482c1047e134449a834884b33b9415e83690b920c8c75a825905550b3640e88ad090e13941948d871065055e40e88ad005a121c2728329106622840ab8d871105055e40e88ad005a121c19488330f260b3403782d503ea1fb41908371182e18841d089bf01d6148c09d8157042a01b416bc5cd00b90b560ae88d0859b2074456802d0a46139429f86ff17b622ac1ba82b38cd601ba140c21d05ed032e01f801b059a032a126c4f30059056616e82f681af13d40ac8cea8167095c03740ad88da11bc2078347066100de14680d7006e095c126821f016602b414080678c560acc3138025061a0bac1e0806720790a067ec82808567189c1984037851a036c10f80b31386046c159803715aa17c456b42b3851a036c6f8811b043e02cc4e1803715aa280c2fd8ad312ea0aca01bc21f051a02cc06d89c301ae02b42fe890f0bfe2b6c313862b066200da159c2991531093e127806e805300a40d5423b85ae08ea138c27101810a6e1fc802c852b0c5c23c429180ee1f1213ac5fb018109c62f885fb04a506a60d480bd07a60a6a131c58700b90486090805c84c317f42f8827a843309c414783d304a504ce27a8c5709b502ae1468ebb039502961dc802c813302041318e0e80bb0174052879d0f6e09d43cf81af0f6a1cd402e879b01323b944df81030f4e328c15585c309a609e202ec27503ee1e7c3da879d035e01743d480ab0f4e23fc6e587b280bb1e743da827503ee1e7c0be8c5b1a2e1edc09d803d04c22eec768813300ba08643d58c3100fa07ac61a84e5126200b210cc63b043109861b886648473098412f8238850b2f5c44742798bd217ac12cc34705e10946128806e80c30554298806101aa2ff2124c4f1186d001624f80051805081e049802c83a30d1c3164001800206ae1fb802c82df06146814097812e00b209bc47b1c3104360d7852317e2074426384cb1b2214f204fc48d0772184402fc4eb011634aa022c4090eba00b201ac49b02e61ba42ba403380de0434194816f026e00cc2e885d3064e17c413a80db204a0a3403b805f1492090c19682a2806709d40d58335018204dc086832900660a8c09682b1006a09644e6833905fe1afc3068a5a806b05ec17785bd006a081a019c0a7030a0e046a681ef013e00cc75880db008a072a0b7c275065205bc13c80c082df06ac19a810d0056292409682910eb2016c0b785e704920a1413d864d087603a40bd42919d723ac433584130c4e3a5a13cc5d10ba606c406d8326821b04340dac0fd04e9043607581ab065218d4016805b02de0dbc37286e30d821ca437e8e15103614bc0da84c90c8e0c9c2e88275066a03d406d83090512017c12c810d1a8e04b419f41ab83560ca20b7c16f102d06ae13a81ab05220ba41bf863b005a206c329827901d603f45f688a51d0e0dbc3728bdb109600ac43982d5067a077415b88a884f30dfc65b8cb509a618ec1bf865304f201ba148c88d035700540d5880f06fe201c2f28521002a00b4243853b0dfa1b8c14a8cb705210a5607580fd1a72205a148c02d06fe201c290853b0dfe2f6c00a806f1f9a1f0c01588091a9e2064276827985d200ac7ac82e704be01c41bf82dd037a16dc078422f8b16176a103c1cb0512087402f85da83230acc007808082e3138c293865c829b19ac12b402d82e220a4409802d10f20de40c8402d861e00b40a687e28323225c3ba8191199e1f8a0a6c81302e220a40d788970eea22640a6837d1dca18ec4df810301e621ac4498c55057a18641a484d30c3d05360b888291026225c7998884805b225c409852302e220a443c818b029a225424f802d014e2264103888506ee096c33285410276152c79388d11ea214c448880db1d4e037a103c897102605c4414814d112a01d43d6414d8a4614d45de86fd0dfe1a24394814d10d61f2c44c414d8212126c0d787770ee6330c44c888519e236a46b98451075205040a684068323064408481711026338c41441918dfa225c0b888131052148c5de8541112a1eb402d8f27093e00b42988911113221ac6258885014e183a037c207107a06443e487fb00d6207c0d7884b00de212426f822f06ee210c4268cc3187e20e2117c06b109601bc4248bbd0dfe1ca434486fd0d7e137c0c887c9040e20f43fd881f035e213461f88391986210c6788d1d0a2e0d72037c1910f92081c41e84f502fa1fec035881f035e212c291849f1c0e01bc45d8839109a0dc41be82af108608bc36282218276183411081a6840f06443e487fb00d6207c0d7884b0a461d4405a83791aee042442486fd0a7e1394422843d108e34343d0419180d6207c3fd884b0223333c03cc29d137d00d613a80db00f209e4193803503220a4414a81ff0c9e09ea03cc279023a04440bd81190c9e081c03c43298d0e207216fc2df0cf50c9e40a8015113d0c9618684a105d50a0601284f5116d054e0bb8153034d04e661a85ad09ea24d43e9802d018e04e474282f10b0e3e8c23784d50782122c01284c10a660a02190c8ad0fda153441942a58aaa30d2000c00105490ae600082b8804f00040134073800201ca056c00101590036000800c81bf000406f40e38002038a06ec00101b90c76000835e86330004197431580021a82189c00109010c2600083a485ff00041ad42f780020d620f4c00103d1)))) (q (q (q (ReplayFast.packedGroup 6 0x19c3f588a9028e138c0b98537006602542d98cdb18ba059c1d883fd071a00d40158071063620fa015c165200a00ac11d4071949e294c52685f9000e2942033c0150fd622a402f88a5006613c4233800f0022022c03383b100e216cc62e8c1f071a0c9c14a85751db22862038c0151095019e66d806a80bf00cc00a87d3109500de03c809d06f2031c01b852304ce04346678fa100ba00b467181090dfa10f42a08f7b0fca226c44e877b08e6057426e83b9093e017c26d83bd02b500de4258079013a05d40d78379018e227c0ec88a500ba1e3c05687eb03ea338c34986950fa61ca4342802d09d23654439806d1b523e1c3358071111a22a401b84ed0402188475c862d126a09e40f380ab152e034403340ad89ea031c44f809d00f21e3c02e8175035e0de40ec88a519c61a4c394806d1b52223404889570a5a034c3e9807101ba21cc49a8153029a19ac13c80ab0b0e16b408e80ac81bb00b467186930e52227c29681af205a22a434880c109f204ec42e903481a7071c42840c780f202741bc84170362050c7d0878f00da05d46718693116221cc10a805d02d60374425848b1e5213d4048815301a6053431380c70b0e04920a6c091029905ae247809300de30ac2d98cdb07fa3594180816a842b3e847bb87ea836301b41bc81b10c1a188410580a7042a099c667805d005a362c68682fb0fc10856310820b0c1a14bc1bc8175035e21cc8068fb30fd6223402e89110a62127c686860f01b9071e09d869083633d4409d806d0a5e1a4206ec02d035e229402d8bae813b01bc03680dd01d6017404e883103621f140fa8c4d0c7e1bf401686e3090e0dbc416848b029506c6075874b09ea02440388ed50cd6029c41187cb105e127c1db8531005a139478c81a50dfa209c371860f06de20b206ec05d013a105c41880dd03ea024403680db038e0494298843b028606c43e58822838f024429180db00e20494239848b091e1504416802d0dfa179c22d83b30dc6115427e81391046407433581b1042a095c2d387068273148c2a087010db213943e582fd07ae20ba06ec05d013a01e441880db0c7e0374090802d01223c643e2870102721a1480588228273105c3358071050e0ed419288410285037606d8126813b0174418882b087a1c0434286ff0e522f6c3a58079013a1f14805882300da36a4413806f0cd620ac038822b005a07541ba882d105e13b4310893504f20cc417880ab0b0e158c1e08fa2813b20c406e82310bca20c4415802d03aa20b4037802d105620c421e86ff0e5201b46d4882712aa1a24291874b09ea09743138139104602744178647038e3312118c82b087a1bfc394806d12aa07242d384f504b907562f3878481bb024c06e882d039f179c4158831087a1bf43718d5907621bfc3638523039e169c2b0838d12aa11da0e7c1c900d903763e9806e80f30a8c02e80dd00f220940e787df1102043443e82310dfa04240ea885b01d605b402142318ece2ef421e887f1a1a21ea0e7cccf11010376412888100f2333c3ef802d090e13943cb816d00ba01bc80f900080f320941c283711102201c02e81cf0b4e037403c87de81bb0174086887d0caa00b427280dc839f179403687671102072443d81cf09ca137c01682fb10fd073e44080dd853a148c29f86fd02120174036810d10fa1d9c0e789bf134e07543ef816d06e20e1440385eb01ba11cc2438485005a21ec279809307723a7432a8f2907ea0e6c2c182f681bb17ac2f2863b0a4614fc38187150ece01bc00f82310392180443d85d101b6102424580dd051a370c14042318122169c27a8d61178e09e47a68257007208c2086c47f0bce03cc0864027804e030212ccb790be217ec5bd423f824a01720aec15d1d3a0a5210ac4371e49058e26b88be82bb00b47938483113d055e1be8fe104b101b640e8329106606bc456852300da00b4272853f0dfa042405a88830dc6055c05388750f261774453815d06e20ddc329888f00de058c3f681451041058e27a817d027e0d24704860d0c3a311c455415d903a22b4291806d005a139429f86fd065220cc0ab8487035e042405a888310ea0c8402e815d00ea376c455415d903a0ca441988ad0a4601b401684e50a7e1bf408481af016a220c0ab848706421bfc3448875111e31c46ed813b11562344037406d903a055c43a8329106622b43c9806d06e2333c3f6815d11062404108406d903a055c43a8329106622b429184f102c61fb40a289bf00de085407985b300da017468788a682c720743c988ad065220cc0ab887502ba220c05386531da2058c0fb8d991f6238f20b1c81d0f2622b4194883302ae21d40ae8883042204ec79c8bbd087a22ac68688a082bb06bc2588379016a1fb46bb810900ba22ac37e8d0d02c5055e40e815d11060ca441988ad0f26055c3f68ccf06e20ddc12c888e82af05744418cc3111e05f40ab8329106622b470388ab177a1bf408482851ae6017445380eb008505760ab881d065220cc0d788ad06f202d46678d7702121fb445586fd02ba266c0b1c43d1141055e40e88ad0a4600b4272853f0dfa04241948833090e055c166888302c60dc41be8c5f050a03ac453805d09163c720b1c81d005a055c1668883115a121c29184e50a7e1bf4084832910661e4c12c888f050a1b7c6b988a70fda017407584090916) (ReplayFast.packedGroup 6 0xb204fc3f3005902761fa802c812b0f9c016409387d200b2048c3970059023e1cd802c8117123c016407d891a00b203cc08b005901de04a802c80eb0e7c01640678b5600b2031c3e5005900de1dd802c805f13c4016402b841609da00ac2d303d100460338015002220b4418802f1046018c0368037104e00ac14884e7020606b42808f410c7603844aa402b8056018c0088015006e209c1ef84ed093e019c416874b06fa016c0a882ba806f018c0088015005e208c41882330f8a13bc015817d00da127c033882d1fd200b42728181034a00da031c011002a00bc411882f029e20c46df806c80b70d24772402f80da00540088831005e0a4462686ff0e521a2437e84e703ea14d4015805b104e18d46cd807700e9016e0158063030e004400a805b105e188415e830702be0faa031c011002a016c417849f00da20c40178291189a1bfc34486fd09ce07d429a802b09da188425a8063104e069431a8d9b00eb00dc7a081f3057d018e15e861b060e1d5c45d405b80da00540088831005e0a44273802b094e1be40a3860d00fa209c15e861b060e37ec02483ea805f00540158cc300c600444138831005e20bc26f8bbd0dfa1bfc35f86890e5201b431a807d1b3634747a0813b018618342e88633060d00be703802a802300540158011005e016c16a806e80b701e4439807900560044017806d00ba13bc24f817d00ea223402d82af0f7e22ec800813b195a183417282471869016e03c8015002200bc02e802b00ea12a4446806d09de05f42568221041d00be02e802b002205f40178d3500dd00be03c88a900b600ac3c7801102fa00bc00a84f500da3a044398cc30952023c7f48e6d1e760f04048809d0126044c07b80d702a6009204ec17d09ea3cec2f4864f068e0b0415282ba81271e3c2368f43081e253c0e88fdd0181024624581171dd60c744ae82a705420a3a047c4d50a1a07343278469022e01aa02dc02b00f200440be802f002a016c04788a909c200b41dc8fe90422065c7c88093178d023e015801100f2005402e8075095201e4008802b00ba01d444684a700da131c0c5830f0256216a02dc079002a00440158cc309521e3c0be802f1c0e22a4270802d1fd2023c25281cd0c9e016a03cc011005601e401684e5002a407c27a817d18c2069c0fb809100dd01e6017802b002205f42798d03094a3a8c1dc8015042201e40b481971f8e024e0258fbb03ed01e6008802b198605f40178ea3002a084409d8e7b038a222a02dc39900b90046015801500b61fac036852f0022055c44684a904dd004629787eb0f1e00540fa8873014e05142a18213128e0dc425482ed042e0994075801105ad016e036811100b600540fa802f00561f8439e83770cca07e409d807900ba07ac049802d09ca121c0c0814b09161f92049c3b91fd23a742788eb30ab2088c18140798e7a148c015830f0fb2110c134825b0a7601e402e405b805600bc0d7837d1dca055c16e85e502221f6419b87e907be0d24392861d0fca07242d3875a805f06bc033802b114a01b401787e7199e040c1bb886f02ae2222017c05b0dfa0424017405b80ce22942918781177a150402e88a3062e343402d402f80ce01b4015818b0efe1e0c0d7830f0dfe1a24394805d013a03bc076809311120ddc6cd8cf104b636a401780c902823112049c067005601b44528157012502760158067114a01b40d78d7314ae222415e809380ea21bc19b88a280f3027c016403382de00ca035c4d519b1010e0c2803307020ee42788d030912123481581631b6a351a00ac02b00ce0054452818500ba03f4021803280cf017422985e700ce0054086806b07b201e441582f30126387c4aa829d0c9e2b32049c067002a043403c882b03aa00b40fa8093039d01e6229806b0056019c086847f0a4600542f385410dfe1a24394806d00f207d427a809d015a209c6788203027622ba056c06d002a055c03a88230f9620ba04ec01503ea11fc27a817d00da148c2a086fd0dc6123c08f802d034e0ecc2728463027613f403e8139104e055c4114079802a01b4325864f00ee209c0ab88230f9620bc03a84ed0a620a44113860d1f5101de20b8d1d19e2183409d8f5118b615c4148406b80ce043400a802b1dca209c23f85230bce150437f8689047a07d40be806d19e204ec800806e80cf1e3c015806700d6313c446806d0992227c01983811a8203641e1406b80da01ac44684c9113e019c01583d100ee00cc47188a907961834615806e80d700ac03383d108a632dc07f81171dca00cc173816717dd019e0158453106206bc0798067111a01ac0be806d02ae3b941be8075027e21cc1ec8ed11152184c31185a1205a30d40ca8bc500e316cc016406b906203cc0d7802b0fd62f74349806d02ae1a24364887280cf01b401585e710620ddc02f817d066a03cc2298d7301761a4c04987cf17c1017e0fa831503f100de193882a806b024402e402b80ba00dc015902500d500ae01b80150056212c0368037002a017c4528033012a16cc1db8327099222340de837f0c762d3412a402b806e00543f5805f114a179c01988a9005611cc2478327006a02542d980670ac20ec450c86e517b6355c77d4067880214a41c68d5f0aea1bbc36a8bd1084a030c2e8828c806b01ac01b402b806e00544258079006e005402f88a50bce)) (q (ReplayFast.packedGroup 6 0x176404a802d0cfe00bc0348627094200dc13b80450156027405080ff00f2018c17c80910bda07944e6868a814308fc0f0805c813b02a41c180a101fe02746b286190af502ae01b831306fe02a42b580ff013a0b7c11f40a18152042c07f823e811f002c016c0db00aa176418980a1021a102405280ef036a0364054824d01fe027401680050252023c220859900120bd43288158815307d4096806e8143036c046806f00ee06ac0028e43025102361ec87c70b320c44003808d0895027612680ff01390256282850d0891024e1898273004a0b1c2e080e71b3d0246175803a80ab0154225408d800a0832041c47d090e229201ece65007a08fa039c599049602ba034c733186608fa01bc02f006d015e0018e450ce5012e6418116808f179c0ae402b989e045a013c027000a025404980b2804f001401580f9050e009a01dc13d061a0492015c0050056011c01d821e808f00ac0028047039500ae00282870056011c0028027851a1624013402b81220824034804b000a00ac012805701e2023202bc0050096024401580570106049202bc05700e60b6c62d8b3f020100ae054802b058604d40928c6100e500ae050812500560c2a054c02306a234ba048c091008e01a40028eb7051902460348005050e38fa034c005001e00ec034408380560c32034c0d10519012e02580691a4e00ec002828d01e602ca034c005050d0156002828c8077162409d402b8c420452013c3ab008e02aa010c28d043e09c40798d1904a1002e0a285ff0bee094a002c04d0b220014013800b0566306c102802b0c4e008404b816715be09fc4e6817300b900ae026859104920acc60d80a7000a002c3168d45007614c47a88de11bc6036c24a8c8500550086159859118360014013800b040a189c01081f50571008605380211f1e3dc45fc8837046e351c25981b9063d008608b81251a9a059c0c681a3036e07ec1ea82b102d6044423f887c800b0acc00580210122081400282b31836002c0138021009a164412480550c4e020c0b38255015201a40128ddf03be04140ba40a9803205fc6ef409182ce0672041c1670121015602685910492002c1598c1b000a029c3168d4500e210d42158577009a16441d584bf015900860268591056609240138c1b000a00840c280330106015426d409785c2097c069837d020d008600581f5009a164415982491836008431380bd0bf617d4060813f047900860fa81250c5a0b8c123802102c1020e0c2808b01fa09241c381410299009e159800b183601340028205049609140138e23086e10e421a842b0512020c0b3883703ea09d405e4083810602460fa819c810703d407b83670ca20962013c2b318360914005802700c220dc0b381a280c307d40a540278566306c03b84870255002e1598c1b009a00141028147004e10dc21c84350016022c01a80c5051235c46b08177004a029c072400b8566306c0a38027085610d421c8437009a16440028205186a16b401d8f9505123d440aa80a701ca146400580dd0236070c0f383530f8e201a013c0270566306c0a182b31836051c04880270b2201340a78205015a32940308083000a30cc06d823e8123009c0a382b30b2201340a78c1b000a081413f84410862050c0568ca5186a3e5411f8c33014e140c28c40278b2201340a782b318360014102802704fe0244056803b13223da404b802d0c0a08fc6b28503015102460a38027086211042eb827f009a0acc60d8005040a12e430b8555014e146401a82051ac208fc12a817902ee02dc08d8e2c804f0acc0a3804d0b22009c05685310c2e036c01540278566306c0a380270b2201340a780050122025c0388f69022200b43028d6502d204c4219842917de0a22015c027089a102c01541478566306c2c8804d0756025c6af806d029e0014102818700e230d43068be3096635846b8816d02f205dc0a3802508e603e405380e50512174460e8e9909f206b41b887270e5e042438281d317d620c20c3c2b31836164402683ab012e01c461a8be3034105d6061818882e70b9c0fa403186fa045a008c011006105be00883cc82d700443124167802208920afc0110e85000e008800282bb004440b415b8022202a0abc0111031054e00887c282a300443fa4145837617d413d41378a4204da013c1450b32009a006c01110123e44006414f849a13bc056414da036136a0a3c4d9033200b20a2c2610181050e0388c34828308d441b413f8b1610dc70f413b886e0eaa09cc599015d04b603b805c8257004440d4129843e11140e5412780222052092c0111011047e772811680cf029403e809c806f019c01b411d869211a2086c4090219046e07e8263047d045e008880e822b16340564113806a2f1a01bc037013d044601780a5005901ee016807b01390436052846a80bb04a402e4103824e0172045c08b00b901f603e805c80f301e402e407780ee017207fc20700b9036e06d805c81fb122c02e40fb822e017207cc11d00b903de08a805c81eb047c02e40f382360172044c08900b901fe03f805c81e303e402e40ef81f60172076c0f500b90346068805c81bb07c402e4087810e017206cc0f700b9035e089805c81a70d4411c404f8412013a064c2450a8d031e0de80f0818704b41c240bb8a3e11da011c209092500860108022815b0f1c1d6402d87f6) (ReplayFast.packedGroup 6 0x3e00985d302ba04ac37f86c701760e3438187150e52147c01780150c5a027c14d860d18c603dc07a800e802b004c2d380470789002e0058023002e007c00a817909ea136c3278162802b004c00585e90bca04ac242815309ce37dc381871500da174c1e285a700de033c00a80c08017004c011801f002e04ac025847100d6144c329800b00da006c0a94023836a007a010c01300421b9200bc013076204ac21e86fd0dc6005c0ae80471ab1005e009812b087a1c0c38a84d509b2134400f815f078206d46ef806f002e004c2f284d900da0f1432785a704fa022412a401780261bfc3948017009500863948016803f004c095843d0dfe1ca437e81090a3e05440ad80b50a0236ac036401d822601ba00dc4e7030100666d7815c802f36a40364001800201ea00ac001045d004e00081268023026c23a400f88ca045a006c05b022d002e19a8132801305c408b4007a046045a002c5df022d000e6518116800301bc000808b0006001c00480fd0292008421b843f035210ec20b800b1d6e028c00280e9014e0b6c00680570365003616285f50c9608a2002c22d052e0014168400b841218ec12f800100fe02242608025094a10b2004c06f0cd601b40038003000203f4045800b01b6002409080eb153e17940ae813702550026005800101b60a2410d821d00120814003800301fa09140078531001a09c43e386230c9e004400e8bc880232ffc06180e2801f036c00080270512001c001844f017e003604b816700c9002e0038001087e27340058121048a0462005c0010b1610dc0928009040a086c00584a102ca001c171400b800203dc21d8437014e000c07e8f7f085a02dc7c08e910abe1f1c14181e31c5a0952004c205000e000c000808b006a2f1c61a81c109ea0d040d08177018a012418080d502d200940538121083a02dc21640078006000407e808b08e6001c004806d04ea17444e685f502ba04ac1d984e51c26148415a86fd0dfe045c371872905ce11540fa84fd0c8230d2004c007000203ec00180fd03260024149818e801327341388d1905320b22003c001004e03ec07a800301fa022c12881491a32001c10c82a10325001e2fa8218800b15f40084003800203f400185d10b4e11cc045806d025638543818715008e1802001c0050002009c06d899301fa022c14682890b0a262c001866b015e15742af859b0c4e18ac183865306a202fc136844f002e006c2828eb3009d000e00080fd01b600140138993082e0a347ca82891316194c313862b000617c4060400386e2000c1a88051034e017c1218d4702cd000e0928053000619cc367826b051e26cc1204005800a001c0248f930072000401380fd011616b4313862b010a0064097814c800f0acc002c0db0519000606d80010626001c004810300ba03b40208123192a001417a400981b60004003802d001202840ed80410c9a002a004c0db0002001c0168009001a01542ec8005088202b40e582f50612127c5e1801701ca06440538637030a0b641b5400d8c7606f4005c0550bb2265424f80ac8013036c003802d001e01040268309001208fa003c0db089600b400381cb0bb219fc0058001001a003c0408013006e0022009c1cb001e0204329823f196e02247ef8139049d003606d8313000e072c33f800b0ca60004006809907b6023468c824e801b002c06d802d000e072c33f80010626008c00f80c701ae0022005c64f01b60004003837f0612003c17a810301ba025433f80df0a62002c3138090800f036c04a844b0b162734003800d01b6000405081e50c9e002c125862b05f10036327817a800f036c145844b139a00041898007007e00347a785e2801b016406b80ed1b820092003c00105ce036c33f844b047e01740da81dd0ca6001c04686f7018600a2000c0db005a0034009823f0012000408b400980aa176431d88070012005401d828b139a06fa01dc1cb016604e418882cb1da9002631d831300aa17644038441086200140e580b300120c441ab86270c15000619a809905ea001404a8001021e16740a883770551004e06d80550bb20034016801303960014145867f037e194c08b807302a20ddc0c182ad03fe05bc14f401381b6003402a85d90026040c04c80590172201c71c85eb02b200de044806e802707d401a806e801b193c32683710026003400580db0396001404a80550ba201b401686270c561284034803701d6042c20684490a3601bc041815d049619ac03083b30af635840b6815110c6075c39486970c8e1b9c646403781b6072c002809500d20a2c02a823f1e9e00fc1258092801b036c02a89cd006e189c315803b001a08fc081819b03e9003601d803d01722fcc085835100d20c14006403781b6011402a89cd062600b401b85c100c6168c127406381b6011401685a5056e38bc11f810303ea30d40cf8087022a025201bc4a3006e136c314860b13a6093a022c3c9047e040c0cc81f4806f128c2af84d100d2406a009c0db00aa193c32683131e8634ec1df85c1002627345f983511dca182c0668627049d004e06d8055062634ec1df85c109aa13642688f4301b203bc0e580050516038401b805d03ea002c313860b0026359201bc03f019200940658383059e0c62016c06f005a001403b807104ad00b6047807101b619fc016865301b60154189808f0bae))) (q (q (ReplayFast.packedGroup 3 0x179428a878502ba00cc268804308d5001600980eb036a00440ae400380260004005815f02fa04ac21e87030e2a01b40028003023e00c400381250bca12f41e2878502ae169c0ae8c350c3a0032002c001025601b40fe80130ba601b2000c01300da002c0af812b087a1bf437f87030dc61ca438a800502a207d400c817d005e029415b8000800b00bc095800b070200140078032800b004c01784850a56002c0ae801508021b34002400f836a058a000c17d01fe029403e80671cda3b9c00080750a1a0472005c013003e04ac2428017001601b400d800f1af2100c0ab815302f20ada00dc0130016057409580470f09) (ReplayFast.packedGroup 2 0x3dbc2808e67053a3ba2003c01302561214000845f0295001615b815700da004c09584851af21bfc5ed86fd0212000c0a88001001601bc08981531a9e269400481248007004c0958001001600ac1c09003030a07b401085e501d636c40da815c800304ac00980030002002c0fa8381030a0014524816303de)) (q (ReplayFast.packedGroup 1 0x11c05840018026000c0a8812b090a147c000800b000a047c36f815302fa0072002c01300060544095800b000e00140be81531d2a1bf4084806d0ba6) (ReplayFast.packedGroup 0 0x130256000c0a8800102ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26078 : (runProg 6 (evenMask 217) (s26078,get4 s26078 0) p26078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h64 h78 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u22 := (R u56 (R u24 (R u23 Z1205 23) 24) 56)
  have u20 := (R u56 (R u24 (R u23 Z1208 23) 24) 56)
  have u32 := (R u56 (R u24 (R u23 Z1210 23) 24) 56)
  have u8 := (R u56 (R u24 (R u23 Z1211 23) 24) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s26078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5082 u20 20) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z7054 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 Z1892 45),(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z174,(R (R (R Z5667 u32 32) u96 96) u112 112),Z174,Z174⟩,⟨Z1141,Z7283,Z1141,Z1141⟩,Z2060,Z3418⟩,⟨⟨Z344,(R Z6250 u16 16),Z344,Z344⟩,⟨Z1353,(R Z7447 u92 92),Z1353,Z1353⟩,(R u45 Z2311 45),Z3760⟩,⟨⟨(R u107 Z554 107),Z6618,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u127 Z1617 127),(R Z7766 u92 92),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2550 113),(R (R Z4562 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5212 u22 22) u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z7141 u30 30),Z924,Z924⟩,Z1959,(R u124 Z2988 124)⟩,⟨⟨Z193,(R (R (R Z5766 u32 32) u96 96) u126 126),Z193,Z193⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z7330 u16 16),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,(R u109 (R u107 Z2139 107) 109),Z3491⟩,⟨⟨(R Z400 u88 88),Z6326,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1398,(R Z7535 u30 30),Z1398,Z1398⟩,(R u45 Z2332 45),Z3861⟩,⟨⟨(R Z612 u92 92),Z6762,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1774,(R Z7794 u30 30),Z1774,Z1774⟩,(R u113 Z2614 113),(R (R (R (R Z4789 u8 8) u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5357 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z7192 u92 92),Z986,Z986⟩,Z1986,(R Z3179 u64 64)⟩,⟨⟨Z244,Z6006,Z244,Z244⟩,⟨Z1284,(R (R Z7365 u16 16) u30 30),Z1284,Z1284⟩,Z2205,Z3591⟩,⟨⟨Z466,(R Z6414 u30 30),Z466,Z466⟩,⟨(R Z1491 u30 30),(R Z7693 u92 92),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4084 u32 32) u96 96)⟩,⟨⟨(R u109 Z664 109),(R Z6850 u30 30),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u107 Z1828 107),(R u113 Z2713 113),(R (R Z4905 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z5468 u22 22) u32 32) u96 96) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1077,Z7241,Z1077,Z1077⟩,Z2032,Z3327⟩,⟨⟨(R Z295 u78 78),Z6150,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1311,(R Z7395 u16 16),Z1311,Z1311⟩,(R u43 Z2244 43),Z3675⟩,⟨⟨(R Z506 u78 78),(R (R Z6534 u30 30) u92 92),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1516,Z7730,Z1516,Z1516⟩,(R u113 Z2513 113),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z758,(R (R Z6922 u16 16) u92 92),Z758,Z758⟩,Z1869,(R Z2785 u126 126),(R (R Z5002 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z7071,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z1918 109),(R u113 Z2937 113)⟩,⟨⟨Z179,(R (R Z5710 u32 32) u96 96),Z179,Z179⟩,⟨(R Z1145 u88 88),(R Z7294 u16 16),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2076,Z3452⟩,⟨⟨(R Z351 u87 87),(R Z6266 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1357 u92 92),(R Z7458 u30 30),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2316 109),Z3764⟩,⟨⟨Z559,Z6662,Z559,Z559⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7772 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2554 113),(R (R Z4566 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5268 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z931,(R Z7175 u16 16),Z931,Z931⟩,Z1967,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1162 23),(R Z7351 u16 16),(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2172,Z3498⟩,⟨⟨(R Z405 u88 88),Z6350,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1411 u92 92) u123 123),Z7580,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,(R u45 Z2336 45),Z3874⟩,⟨⟨(R Z616 u92 92),Z6793,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1779,Z7804,Z1779,Z1779⟩,(R (R Z2652 u20 20) u60 60),(R (R (R Z4839 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5376 u20 20) u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z7204,Z1025,Z1025⟩,Z1991,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z6050,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1292,(R Z7370 u16 16),Z1292,Z1292⟩,(R u43 Z2216 43),Z3620⟩,⟨⟨Z475,Z6430,Z475,Z475⟩,⟨Z1496,(R Z7700 u30 30),Z1496,Z1496⟩,(R u49 Z2496 49),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6857,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1841,(R u113 Z2720 113),(R (R (R Z4942 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5598 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1091 u87 87),(R (R Z7248 u30 30) u92 92),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z2043 u111 111),Z3353⟩,⟨⟨(R Z299 u78 78),(R Z6170 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,Z7412,Z1321,Z1321⟩,(R u43 Z2251 43),Z3707⟩,⟨⟨(R Z510 u78 78),(R Z6554 u92 92),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z7738 u30 30) u92 92),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,(R u113 Z2517 113),(R (R Z4476 u32 32) u96 96)⟩,⟨⟨(R Z773 u111 111),Z6944,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1876,(R u127 Z2827 127),(R (R Z5015 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5143 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z7098 u30 30),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,(R u109 Z1931 109),Z2963⟩,⟨⟨Z184,(R (R Z5753 u32 32) u96 96),Z184,Z184⟩,⟨(R u24 (R u23 Z1150 23) 24),(R Z7299 u16 16),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,(R (R Z2096 u112 112) u120 120),Z3460⟩,⟨⟨Z383,(R Z6282 u16 16),Z383,Z383⟩,⟨Z1361,(R Z7492 u30 30),Z1361,Z1361⟩,(R u109 Z2324 109),Z3823⟩,⟨⟨(R Z587 u16 16),Z6694,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,(R Z7778 u30 30),Z1754,Z1754⟩,(R u113 Z2558 113),(R (R (R Z4572 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5272 u32 32) u96 96) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R Z7180 u16 16),Z936,Z936⟩,Z1975,(R u45 Z3111 45)⟩,⟨⟨(R u65 Z225 65),Z5958,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1255,(R (R Z7356 u16 16) u92 92),Z1255,Z1255⟩,Z2178,Z3524⟩,⟨⟨(R u65 Z437 65),Z6370,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z7597 u30 30),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2360 109),Z3879⟩,⟨⟨(R u45 Z625 45),Z6812,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1784,Z7837,Z1784,Z1784⟩,(R u124 Z2669 124),(R (R (R Z4861 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5433 u22 22) u32 32) u96 96),Z88,Z88⟩,⟨(R Z1038 u88 88),Z7211,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1995,(R u127 Z3252 127)⟩,⟨⟨Z276,Z6110,Z276,Z276⟩,⟨Z1301,(R Z7377 u16 16),Z1301,Z1301⟩,(R u107 Z2228 107),Z3637⟩,⟨⟨Z483,(R Z6494 u92 92),Z483,Z483⟩,⟨Z1503,Z7710,Z1503,Z1503⟩,(R u49 Z2505 49),(R (R (R Z4274 u20 20) u32 32) u96 96)⟩,⟨⟨(R Z746 u16 16),Z6870,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1852,Z2734,(R Z4954 u22 22)⟩⟩,⟨⟨⟨Z156,(R (R Z5611 u32 32) u96 96),Z156,Z156⟩,⟨Z1127,(R Z7255 u92 92),Z1127,Z1127⟩,(R Z2048 u111 111),Z3373⟩,⟨⟨Z318,Z6190,Z318,Z318⟩,⟨Z1338,(R Z7435 u30 30),Z1338,Z1338⟩,(R u124 (R u107 Z2276 107) 124),Z3713⟩,⟨⟨(R u43 Z519 43),(R Z6574 u30 30),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,(R Z7752 u92 92),Z1572,Z1572⟩,(R u49 Z2526 49),(R (R Z4516 u32 32) u96 96)⟩,⟨⟨Z808,(R Z6982 u92 92),Z808,Z808⟩,Z1882,(R u56 (R u24 Z2844 24) 56),Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R Z7131 u92 92),Z920,Z920⟩,Z1946,(R u124 Z2976 124)⟩,⟨⟨Z188,(R (R (R Z5759 u32 32) u96 96) u126 126),Z188,Z188⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z7314 u16 16),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,Z2102,Z3465⟩,⟨⟨Z390,Z6306,Z390,Z390⟩,⟨Z1367,(R Z7525 u92 92),Z1367,Z1367⟩,(R (R u109 Z2328 109) u111 111),Z3831⟩,⟨⟨Z596,Z6740,Z596,Z596⟩,⟨Z1769,(R Z7784 u30 30),Z1769,Z1769⟩,(R u113 Z2602 113),(R (R Z4735 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5342 u20 20) u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z7184 u16 16),Z982,Z982⟩,Z1982,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u65 Z232 65),Z5978,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,(R (R Z7360 u16 16) u92 92),Z1278,Z1278⟩,Z2201,Z3559⟩,⟨⟨Z455,Z6390,Z455,Z455⟩,⟨(R Z1487 u30 30),Z7610,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 (R u43 Z2395 43) 45),(R Z4059 u20 20)⟩,⟨⟨(R u109 Z657 109),(R Z6840 u92 92),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u107 Z1815 107),(R u49 Z2687 49),(R Z4868 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5464 u22 22) u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R Z7218 u30 30),Z1042,Z1042⟩,Z2020,Z3323⟩,⟨⟨Z286,(R Z6130 u92 92),Z286,Z286⟩,⟨Z1306,(R Z7386 u16 16),Z1306,Z1306⟩,(R u107 Z2239 107),Z3654⟩,⟨⟨Z499,Z6514,Z499,Z499⟩,⟨Z1510,Z7724,Z1510,Z1510⟩,(R u113 Z2509 113),(R (R (R Z4330 u22 22) u32 32) u96 96)⟩,⟨⟨Z750,(R Z6901 u16 16),Z750,Z750⟩,Z1859,Z2779,(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5663 u32 32) u96 96),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1131,(R Z7263 u30 30),Z1131,Z1131⟩,(R u56 Z2052 56),Z3410⟩,⟨⟨Z331,Z6222,Z331,Z331⟩,⟨Z1343,Z7440,Z1343,Z1343⟩,(R u45 Z2300 45),Z3739⟩,⟨⟨(R u107 Z545 107),(R Z6590 u30 30),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u23 Z1589 23),(R Z7759 u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2530 49),(R (R Z4556 u32 32) u96 96)⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z6999 u92 92),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,Z1887,(R u56 Z2852 56),(R (R Z5076 u20 20) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5083 u20 20) u78 78) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z7062 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 Z1904 45),(R u49 Z2902 49)⟩,⟨⟨Z175,(R (R (R Z5670 u32 32) u96 96) u126 126),Z175,Z175⟩,⟨(R Z1142 u88 88),Z7284,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u56 Z2061 56),Z3433⟩,⟨⟨(R Z347 u87 87),(R (R Z6254 u16 16) u92 92),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1354 u92 92),(R Z7450 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2312 45),Z3761⟩,⟨⟨(R u107 Z556 107),Z6638,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7769 u30 30),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2551 113),(R (R Z4563 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5237 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z7142 u30 30),Z926,Z926⟩,Z1962,(R Z2997 u126 126)⟩,⟨⟨Z194,(R (R Z5768 u32 32) u96 96),Z194,Z194⟩,⟨(R u23 Z1159 23),(R (R Z7343 u16 16) u92 92),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3493⟩,⟨⟨Z401,Z6334,Z401,Z401⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z7536 u30 30),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,(R u45 Z2333 45),Z3866⟩,⟨⟨Z613,(R (R Z6770 u16 16) u30 30),Z613,Z613⟩,⟨Z1775,Z7797,Z1775,Z1775⟩,(R u113 Z2617 113),(R (R Z4790 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5363 u20 20) u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u87 87),(R Z7193 u30 30),(R Z988 u87 87),(R Z988 u87 87)⟩,Z1987,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z247,Z6014,Z247,Z247⟩,⟨Z1286,(R (R Z7366 u16 16) u30 30),Z1286,Z1286⟩,(R u43 Z2210 43),Z3595⟩,⟨⟨Z470,Z6418,Z470,Z470⟩,⟨Z1493,(R Z7694 u92 92),Z1493,Z1493⟩,(R (R Z2460 u16 16) u64 64),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z665 u78 78),(R Z6851 u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u107 Z1830 107),(R u113 Z2714 113),(R (R (R Z4911 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5471 u22 22) u32 32) u96 96) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1078,Z7242,Z1078,Z1078⟩,Z2034,Z3328⟩,⟨⟨Z296,Z6154,Z296,Z296⟩,⟨Z1315,Z7400,Z1315,Z1315⟩,(R u43 Z2246 43),Z3680⟩,⟨⟨(R Z507 u78 78),(R Z6542 u92 92),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1517,(R (R Z7733 u30 30) u92 92),Z1517,Z1517⟩,(R u113 Z2514 113),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z764,(R (R Z6923 u16 16) u30 30),Z764,Z764⟩,Z1870,(R (R Z2786 u120 120) u126 126),(R (R Z5012 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z7086 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z1924 109),(R Z2942 u123 123)⟩,⟨⟨Z180,(R (R Z5711 u32 32) u96 96),Z180,Z180⟩,⟨Z1146,(R Z7296 u16 16),Z1146,Z1146⟩,Z2079,Z3454⟩,⟨⟨(R Z352 u87 87),(R Z6269 u16 16),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1358,(R Z7459 u30 30),Z1358,Z1358⟩,(R u109 Z2317 109),Z3773⟩,⟨⟨Z565,Z6674,Z565,Z565⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7773 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2555 113),(R (R Z4567 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5269 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z7177 u16 16),Z932,Z932⟩,Z1970,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5777 u32 32) u96 96) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1164 23),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2175,Z3517⟩,⟨⟨(R u1 Z414 1),Z6358,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1412 u123 123),Z7586,(R Z1412 u123 123),(R Z1412 u123 123)⟩,(R u45 Z2337 45),Z3875⟩,⟨⟨(R Z617 u92 92),Z6798,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1780,Z7813,Z1780,Z1780⟩,(R u124 Z2662 124),(R (R (R Z4849 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5377 u20 20) u32 32) u96 96) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R Z7205 u92 92),Z1031,Z1031⟩,Z1992,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R Z6066 u30 30),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1293,(R Z7371 u16 16),Z1293,Z1293⟩,(R u43 Z2223 43),Z3632⟩,⟨⟨Z476,Z6434,Z476,Z476⟩,⟨Z1497,(R Z7702 u30 30),Z1497,Z1497⟩,(R u49 Z2499 49),(R (R Z4214 u32 32) u96 96)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z6858,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1847,(R u113 Z2725 113),(R Z4944 u20 20)⟩⟩,⟨⟨⟨Z139,(R (R Z5608 u32 32) u96 96),Z139,Z139⟩,⟨Z1093,(R Z7250 u92 92),Z1093,Z1093⟩,(R Z2044 u111 111),Z3357⟩,⟨⟨Z300,Z6174,Z300,Z300⟩,⟨Z1322,(R Z7413 u92 92),Z1322,Z1322⟩,(R u107 Z2270 107),Z3708⟩,⟨⟨(R Z511 u78 78),(R Z6558 u92 92),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z7739 u30 30) u92 92),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R u113 Z2521 113),(R (R Z4513 u32 32) u96 96)⟩,⟨⟨(R Z774 u111 111),Z6960,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1877,(R u127 Z2830 127),(R (R (R Z5016 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z7105,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R u109 Z1936 109),Z2965⟩,⟨⟨Z185,(R (R Z5754 u32 32) u96 96),Z185,Z185⟩,⟨(R u24 (R u23 Z1151 23) 24),(R Z7301 u16 16),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,(R (R Z2099 u112 112) u120 120),Z3462⟩,⟨⟨Z384,(R Z6286 u16 16),Z384,Z384⟩,⟨Z1362,(R Z7512 u92 92),Z1362,Z1362⟩,(R u109 Z2325 109),Z3826⟩,⟨⟨(R Z588 u16 16),Z6702,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1755,(R Z7779 u30 30),Z1755,Z1755⟩,Z2574,(R (R (R Z4582 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5275 u32 32) u96 96) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R Z7181 u16 16),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1976,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z226 65),Z5962,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,(R (R Z7357 u16 16) u92 92),Z1267,Z1267⟩,Z2198,Z3525⟩,⟨⟨(R u65 Z440 65),Z6374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R Z7599 u30 30),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3881⟩,⟨⟨(R u45 Z627 45),Z6833,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u43 Z1789 43),Z7843,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 Z2674 124),(R (R (R Z4862 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5435 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),Z7212,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1996,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z277,Z6114,Z277,Z277⟩,⟨Z1302,(R Z7383 u16 16),Z1302,Z1302⟩,(R u107 Z2230 107),Z3639⟩,⟨⟨Z488,(R Z6498 u30 30),Z488,Z488⟩,⟨Z1506,Z7716,Z1506,Z1506⟩,(R u113 Z2506 113),(R (R (R Z4275 u20 20) u32 32) u96 96)⟩,⟨⟨(R Z747 u16 16),Z6871,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1853,(R u56 Z2748 56),(R (R (R Z4956 u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z5612 u32 32) u96 96) u112 112),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1128,(R Z7257 u30 30),Z1128,Z1128⟩,Z2049,Z3375⟩,⟨⟨(R u23 Z320 23),(R Z6194 u92 92),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1339,Z7436,Z1339,Z1339⟩,(R u107 Z2277 107),Z3716⟩,⟨⟨(R u43 Z522 43),(R Z6578 u30 30),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1583 23),(R Z7754 u92 92),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2527 49),(R (R Z4553 u32 32) u96 96)⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z6984,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z1884,(R u56 Z2846 56),(R Z5061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R Z7137 u30 30),Z921,Z921⟩,Z1953,Z2982⟩,⟨⟨Z189,(R (R Z5761 u32 32) u96 96),Z189,Z189⟩,⟨(R u24 (R u23 Z1155 23) 24),(R Z7317 u16 16),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,(R u45 (R u43 Z2103 43) 45),Z3467⟩,⟨⟨Z392,(R Z6310 u92 92),Z392,Z392⟩,⟨Z1369,(R Z7529 u92 92),Z1369,Z1369⟩,Z2329,Z3847⟩,⟨⟨Z602,Z6742,Z602,Z602⟩,⟨Z1770,(R Z7787 u30 30),Z1770,Z1770⟩,(R u113 Z2604 113),(R (R (R Z4741 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5346 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u87 87),(R Z7185 u16 16),(R Z983 u87 87),(R Z983 u87 87)⟩,Z1983,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u65 Z233 65),Z5986,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1279,(R (R Z7362 u16 16) u30 30),Z1279,Z1279⟩,Z2202,Z3560⟩,⟨⟨Z459,Z6394,Z459,Z459⟩,⟨(R Z1488 u30 30),(R (R Z7688 u30 30) u92 92),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R Z2456 u64 64),(R (R Z4081 u32 32) u96 96)⟩,⟨⟨(R u109 Z659 109),(R Z6842 u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z1818 107),(R u49 Z2688 49),(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5465 u22 22) u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1056 23),Z7225,(R u23 Z1056 23),(R u23 Z1056 23)⟩,Z2021,Z3324⟩,⟨⟨Z289,(R Z6134 u30 30),Z289,Z289⟩,⟨Z1307,(R Z7388 u16 16),Z1307,Z1307⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),Z3670⟩,⟨⟨Z500,Z6518,Z500,Z500⟩,⟨Z1513,Z7725,Z1513,Z1513⟩,(R u113 Z2510 113),(R (R (R Z4331 u22 22) u32 32) u96 96)⟩,⟨⟨Z753,Z6906,Z753,Z753⟩,Z1863,(R (R Z2781 u120 120) u126 126),Z4982⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5664 u32 32) u96 96),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1138,Z7266,Z1138,Z1138⟩,Z2054,Z3412⟩,⟨⟨Z333,Z6226,Z333,Z333⟩,⟨Z1350,Z7441,Z1350,Z1350⟩,(R u45 Z2301 45),Z3756⟩,⟨⟨(R u107 Z547 107),(R Z6594 u30 30),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1610,(R Z7760 u92 92),Z1610,Z1610⟩,(R u49 Z2531 49),(R (R Z4558 u32 32) u96 96)⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z7001 u30 30),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,Z1888,(R u56 (R u24 Z2853 24) 56),(R (R (R (R Z5078 u20 20) u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5086 u20 20) u78 78) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z7064 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z1905 45),(R u113 Z2924 113)⟩,⟨⟨Z176,(R (R Z5708 u32 32) u96 96),Z176,Z176⟩,⟨(R Z1143 u88 88),Z7287,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u56 Z2063 56),Z3434⟩,⟨⟨(R Z349 u87 87),(R (R Z6257 u16 16) u30 30),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1355 u92 92),(R Z7451 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2314 109),Z3762⟩,⟨⟨(R u107 Z557 107),Z6642,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7770 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2552 113),(R (R Z4564 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5248 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R Z7143 u30 30),Z927,Z927⟩,Z1964,(R u43 Z3019 43)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5769 u32 32) u96 96) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1160 23),(R (R Z7344 u16 16) u30 30),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3495⟩,⟨⟨(R Z402 u88 88),Z6338,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1409 u92 92) u123 123),Z7553,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,(R u45 Z2334 45),Z3868⟩,⟨⟨(R Z614 u92 92),(R Z6773 u16 16),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1777,Z7798,Z1777,Z1777⟩,(R Z2626 u123 123),(R (R (R (R Z4803 u8 8) u22 22) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5373 u20 20) u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z7196,Z1018,Z1018⟩,Z1988,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z256,Z6022,Z256,Z256⟩,⟨Z1287,(R (R Z7367 u16 16) u30 30),Z1287,Z1287⟩,(R u43 Z2212 43),Z3596⟩,⟨⟨Z471,Z6422,Z471,Z471⟩,⟨Z1494,(R Z7695 u92 92),Z1494,Z1494⟩,(R u49 Z2491 49),(R (R (R Z4152 u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z6853 u30 30),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1833,(R u113 Z2718 113),(R (R Z4927 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5482 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1089 u87 87),Z7244,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2038,Z3351⟩,⟨⟨(R Z297 u78 78),Z6158,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1316,(R Z7401 u92 92),Z1316,Z1316⟩,(R u43 Z2247 43),Z3682⟩,⟨⟨(R Z508 u78 78),(R Z6546 u92 92),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1518,(R (R Z7735 u30 30) u92 92),Z1518,Z1518⟩,(R u113 Z2515 113),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨Z767,(R Z6924 u16 16),Z767,Z767⟩,Z1873,Z2787,(R (R Z5013 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5133 u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z7096,Z883,Z883⟩,(R u109 Z1925 109),Z2946⟩,⟨⟨Z181,(R (R (R Z5712 u32 32) u96 96) u112 112),Z181,Z181⟩,⟨(R Z1147 u88 88),(R (R Z7297 u16 16) u92 92),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2082,Z3456⟩,⟨⟨Z380,(R Z6274 u16 16),Z380,Z380⟩,⟨(R Z1359 u92 92),Z7477,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2322 109),Z3800⟩,⟨⟨Z573,Z6678,Z573,Z573⟩,⟨Z1731,(R Z7776 u30 30),Z1731,Z1731⟩,(R u113 Z2556 113),(R (R Z4568 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5270 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R (R Z7178 u16 16) u92 92),Z933,Z933⟩,Z1972,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨(R u1 Z206 1),(R (R (R (R Z5781 u32 32) u96 96) u112 112) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1165 23),(R (R Z7354 u16 16) u92 92),(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2176,Z3521⟩,⟨⟨Z429,(R Z6362 u92 92),Z429,Z429⟩,⟨Z1416,(R Z7589 u92 92),Z1416,Z1416⟩,(R u45 Z2338 45),Z3876⟩,⟨⟨Z618,Z6800,Z618,Z618⟩,⟨Z1781,Z7833,Z1781,Z1781⟩,(R u124 Z2663 124),(R (R (R Z4859 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5380 u20 20) u32 32) u96 96) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z7209,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z1993,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R Z272 u22 22),Z6102,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1296,(R Z7373 u16 16),Z1296,Z1296⟩,(R u43 Z2225 43),Z3633⟩,⟨⟨Z477,Z6438,Z477,Z477⟩,⟨Z1498,(R Z7703 u30 30),Z1498,Z1498⟩,(R u49 Z2500 49),(R (R Z4216 u32 32) u96 96)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z6863,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1849,(R u113 Z2726 113),(R Z4946 u20 20)⟩⟩,⟨⟨⟨Z141,(R (R Z5609 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1094 u87 87),(R Z7251 u92 92),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R Z2046 u111 111),Z3359⟩,⟨⟨(R u23 Z314 23),Z6178,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1323,Z7421,Z1323,Z1323⟩,(R u124 (R u107 Z2271 107) 124),Z3710⟩,⟨⟨Z512,(R Z6562 u92 92),Z512,Z512⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z7742 u92 92),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R u49 Z2524 49),(R (R Z4514 u32 32) u96 96)⟩,⟨⟨(R Z775 u111 111),(R Z6961 u92 92),(R Z775 u111 111),(R Z775 u111 111)⟩,Z1879,(R (R Z2836 u87 87) u120 120),(R (R (R Z5019 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),Z7126,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1939,(R Z2970 u60 60)⟩,⟨⟨Z186,(R (R Z5755 u32 32) u96 96),Z186,Z186⟩,⟨(R u24 (R u23 Z1152 23) 24),(R Z7305 u16 16),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,(R (R Z2100 u112 112) u120 120),Z3463⟩,⟨⟨Z386,Z6294,Z386,Z386⟩,⟨Z1364,Z7520,Z1364,Z1364⟩,(R u109 Z2326 109),Z3829⟩,⟨⟨Z592,Z6725,Z592,Z592⟩,⟨Z1756,(R Z7782 u30 30),Z1756,Z1756⟩,(R u49 Z2579 49),(R (R (R Z4584 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5317 u20 20) u22 22) u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R Z7182 u16 16),Z970,Z970⟩,Z1980,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z227 65),(R Z5966 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1275,(R (R Z7358 u16 16) u92 92),Z1275,Z1275⟩,Z2199,Z3553⟩,⟨⟨(R u65 Z446 65),Z6378,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1466,(R Z7600 u30 30),Z1466,Z1466⟩,(R u45 (R u43 Z2383 43) 45),(R (R (R Z4010 u8 8) u32 32) u96 96)⟩,⟨⟨(R u45 Z628 45),Z6837,(R u45 Z628 45),(R u45 Z628 45)⟩,(R u43 Z1801 43),(R Z2677 u120 120),(R (R (R (R Z4863 u8 8) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5444 u22 22) u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z7216,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,Z2017,Z3317⟩,⟨⟨Z283,Z6118,Z283,Z283⟩,⟨Z1304,(R Z7384 u16 16),Z1304,Z1304⟩,(R u107 Z2232 107),Z3641⟩,⟨⟨Z489,Z6506,Z489,Z489⟩,⟨Z1507,Z7721,Z1507,Z1507⟩,(R u113 Z2507 113),(R (R (R Z4276 u20 20) u32 32) u96 96)⟩,⟨⟨(R Z748 u16 16),Z6872,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1856,(R Z2759 u22 22),(R Z4958 u22 22)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z5615 u32 32) u96 96) u126 126),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1129,(R Z7260 u30 30),Z1129,Z1129⟩,Z2050,Z3378⟩,⟨⟨Z328,(R Z6198 u30 30),Z328,Z328⟩,⟨Z1340,Z7438,Z1340,Z1340⟩,(R u124 (R u107 Z2278 107) 124),Z3724⟩,⟨⟨(R u43 Z531 43),(R Z6582 u30 30),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,(R Z7755 u92 92),Z1584,Z1584⟩,(R u49 Z2528 49),(R (R Z4554 u32 32) u96 96)⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z6990,(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,Z1885,(R u56 (R u24 Z2847 24) 56),(R (R (R Z5063 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5155 u32 32) u78 78) u96 96) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z7138 u30 30),Z922,Z922⟩,Z1955,(R u124 Z2986 124)⟩,⟨⟨Z190,(R (R Z5762 u32 32) u96 96),Z190,Z190⟩,⟨(R u24 (R u23 Z1156 23) 24),(R (R Z7322 u16 16) u92 92),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,(R u45 (R u43 Z2115 43) 45),Z3488⟩,⟨⟨Z394,(R Z6314 u30 30),Z394,Z394⟩,⟨Z1371,(R Z7531 u30 30),Z1371,Z1371⟩,(R u45 Z2330 45),Z3848⟩,⟨⟨Z606,(R Z6754 u92 92),Z606,Z606⟩,⟨Z1772,(R Z7788 u30 30),Z1772,Z1772⟩,(R u113 Z2605 113),(R (R (R (R Z4758 u8 8) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5353 u20 20) u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u87 87),(R Z7186 u16 16),(R Z984 u87 87),(R Z984 u87 87)⟩,Z1984,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z237 65),(R Z5994 u30 30),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1281,(R (R Z7363 u16 16) u30 30),Z1281,Z1281⟩,Z2203,Z3582⟩,⟨⟨Z460,Z6406,Z460,Z460⟩,⟨(R Z1489 u30 30),(R Z7690 u92 92),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R Z2457 u16 16),(R (R Z4082 u32 32) u96 96)⟩,⟨⟨(R u109 Z660 109),(R Z6846 u92 92),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u107 Z1819 107),(R u113 Z2708 113),(R (R Z4878 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5466 u22 22) u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1067 u22 22),(R Z7238 u92 92),(R Z1067 u22 22),(R Z1067 u22 22)⟩,Z2025,Z3325⟩,⟨⟨Z292,Z6138,Z292,Z292⟩,⟨Z1309,(R Z7389 u16 16),Z1309,Z1309⟩,Z2242,Z3671⟩,⟨⟨Z501,Z6522,Z501,Z501⟩,⟨Z1514,Z7727,Z1514,Z1514⟩,(R u113 Z2511 113),(R (R (R Z4332 u22 22) u32 32) u96 96)⟩,⟨⟨Z755,(R Z6907 u92 92),Z755,Z755⟩,Z1864,(R (R Z2782 u120 120) u126 126),Z4985⟩⟩,⟨⟨⟨Z172,(R (R Z5665 u32 32) u96 96),Z172,Z172⟩,⟨Z1139,Z7276,Z1139,Z1139⟩,(R u56 Z2055 56),Z3415⟩,⟨⟨Z335,(R Z6238 u16 16),Z335,Z335⟩,⟨Z1351,Z7442,Z1351,Z1351⟩,(R u45 Z2309 45),Z3758⟩,⟨⟨(R u107 Z548 107),Z6606,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u127 Z1611 127),(R Z7763 u92 92),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2532 49),(R (R Z4560 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7005 u30 30),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1889,(R u56 (R u24 Z2856 24) 56),(R (R Z5079 u20 20) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5092 u22 22) u32 32) u78 78) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z7065 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1913,(R u113 Z2928 113)⟩,⟨⟨Z178,(R (R Z5709 u32 32) u96 96),Z178,Z178⟩,⟨(R Z1144 u88 88),Z7288,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u56 Z2066 56),Z3451⟩,⟨⟨(R Z350 u87 87),(R (R Z6258 u16 16) u30 30),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1356 u92 92),(R Z7456 u30 30),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 Z2315 109),Z3763⟩,⟨⟨(R u107 Z558 107),Z6658,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7771 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2553 113),(R (R Z4565 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5258 u32 32) u96 96),Z35,Z35⟩,⟨Z930,(R Z7173 u16 16),Z930,Z930⟩,Z1965,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u1 Z199 1),(R (R (R Z5772 u32 32) u96 96) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u23 Z1161 23),(R Z7347 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2155,Z3496⟩,⟨⟨(R Z403 u88 88),Z6342,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z7578 u92 92),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,(R u45 Z2335 45),Z3873⟩,⟨⟨(R Z615 u92 92),(R Z6775 u16 16),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1778,Z7803,Z1778,Z1778⟩,Z2628,(R (R (R Z4828 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5374 u20 20) u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,Z7200,Z1019,Z1019⟩,Z1990,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z6038 u16 16),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1290,(R (R Z7368 u16 16) u30 30),Z1290,Z1290⟩,(R u43 Z2214 43),Z3613⟩,⟨⟨Z472,Z6426,Z472,Z472⟩,⟨Z1495,(R Z7697 u30 30),Z1495,Z1495⟩,(R u49 Z2492 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R Z693 u16 16),Z6856,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1837,(R u113 Z2719 113),(R Z4939 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5588 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1090 u87 87),Z7246,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2041,Z3352⟩,⟨⟨(R Z298 u78 78),Z6162,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1317,Z7409,Z1317,Z1317⟩,(R u43 Z2249 43),Z3684⟩,⟨⟨Z509,(R Z6550 u92 92),Z509,Z509⟩,⟨Z1550,(R (R Z7736 u30 30) u92 92),Z1550,Z1550⟩,(R u113 Z2516 113),(R (R Z4474 u32 32) u96 96)⟩,⟨⟨(R Z772 u111 111),Z6935,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1875,(R u56 (R u23 Z2797 23) 56),(R (R Z5014 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R Z7097 u92 92),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,(R u109 Z1930 109),Z2952⟩,⟨⟨Z182,(R (R (R Z5715 u32 32) u96 96) u126 126),Z182,Z182⟩,⟨(R u24 (R u23 Z1149 23) 24),(R (R Z7298 u16 16) u30 30),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,Z2088,Z3458⟩,⟨⟨Z381,(R Z6278 u16 16),Z381,Z381⟩,⟨Z1360,Z7486,Z1360,Z1360⟩,(R u109 Z2323 109),Z3817⟩,⟨⟨Z579,Z6690,Z579,Z579⟩,⟨Z1742,(R Z7777 u30 30),Z1742,Z1742⟩,(R u113 Z2557 113),(R (R (R Z4570 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5271 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R (R Z7179 u16 16) u30 30),Z934,Z934⟩,Z1973,Z3105⟩,⟨⟨(R u65 Z221 65),Z5903,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z7355 u16 16) u92 92),Z1254,Z1254⟩,Z2177,Z3522⟩,⟨⟨(R u65 Z434 65),(R Z6366 u30 30),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),(R Z7595 u92 92),(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,(R u45 Z2339 45),Z3878⟩,⟨⟨(R u45 Z622 45),Z6810,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1782,Z7834,Z1782,Z1782⟩,(R u124 Z2668 124),(R (R (R Z4860 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z5391 u20 20),Z87,Z87⟩,⟨(R (R Z1037 u88 88) u92 92),Z7210,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,Z1994,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z6106 u16 16),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1299,(R Z7375 u16 16),Z1299,Z1299⟩,(R u107 Z2226 107),Z3635⟩,⟨⟨Z478,Z6442,Z478,Z478⟩,⟨Z1499,Z7708,Z1499,Z1499⟩,(R u49 Z2502 49),(R (R (R Z4273 u20 20) u32 32) u96 96)⟩,⟨⟨Z724,Z6869,Z724,Z724⟩,Z1850,Z2731,(R Z4953 u22 22)⟩⟩,⟨⟨⟨Z150,(R (R Z5610 u32 32) u96 96),Z150,Z150⟩,⟨Z1126,(R Z7253 u92 92),Z1126,Z1126⟩,(R Z2047 u111 111),Z3372⟩,⟨⟨(R u23 Z317 23),Z6182,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1327,(R Z7434 u92 92),Z1327,Z1327⟩,(R u107 Z2272 107),Z3712⟩,⟨⟨(R u43 Z516 43),(R Z6570 u30 30),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z7744 u92 92),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u49 Z2525 49),(R (R Z4515 u32 32) u96 96)⟩,⟨⟨(R Z776 u111 111),Z6969,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1880,(R u56 Z2841 56),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z908 u22 22),(R Z7129 u92 92),(R Z908 u22 22),(R Z908 u22 22)⟩,Z1943,(R u124 Z2975 124)⟩,⟨⟨Z187,(R (R (R Z5756 u32 32) u96 96) u112 112),Z187,Z187⟩,⟨(R u24 (R u23 Z1153 23) 24),(R Z7307 u16 16),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,(R (R Z2101 u112 112) u120 120),Z3464⟩,⟨⟨Z388,Z6298,Z388,Z388⟩,⟨Z1365,(R Z7523 u92 92),Z1365,Z1365⟩,(R u109 Z2327 109),Z3830⟩,⟨⟨Z593,Z6735,Z593,Z593⟩,⟨Z1768,(R Z7783 u30 30),Z1768,Z1768⟩,(R u49 Z2588 49),(R (R Z4704 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5321 u20 20) u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z7183 u16 16),Z971,Z971⟩,Z1981,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u65 Z231 65),Z5974,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1276,(R (R Z7359 u16 16) u92 92),Z1276,Z1276⟩,Z2200,Z3557⟩,⟨⟨(R u65 Z449 65),Z6386,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,(R Z7602 u30 30),Z1477,Z1477⟩,(R u45 (R u43 Z2393 43) 45),(R (R (R Z4012 u8 8) u32 32) u96 96)⟩,⟨⟨(R u45 Z634 45),(R (R Z6839 u30 30) u92 92),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u43 Z1802 43),Z2681,(R (R (R (R Z4866 u8 8) u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5454 u22 22) u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z7217 u92 92),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,Z2018,Z3321⟩,⟨⟨Z285,Z6126,Z285,Z285⟩,⟨Z1305,(R Z7385 u16 16),Z1305,Z1305⟩,(R u107 Z2234 107),Z3653⟩,⟨⟨Z495,Z6510,Z495,Z495⟩,⟨Z1509,Z7723,Z1509,Z1509⟩,(R u113 Z2508 113),(R (R (R Z4329 u22 22) u32 32) u96 96)⟩,⟨⟨(R Z749 u16 16),Z6893,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1858,Z2770,(R Z4960 u22 22)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5653 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1130,(R Z7262 u30 30),Z1130,Z1130⟩,Z2051,Z3380⟩,⟨⟨Z330,Z6218,Z330,Z330⟩,⟨Z1341,Z7439,Z1341,Z1341⟩,(R u45 Z2299 45),Z3733⟩,⟨⟨(R u107 Z542 107),(R Z6586 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u23 Z1586 23),(R Z7757 u92 92),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u49 Z2529 49),(R (R Z4555 u32 32) u96 96)⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z6993 u92 92),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,Z1886,(R u56 (R u24 Z2850 24) 56),(R (R Z5075 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5198 u20 20) u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z923,(R Z7140 u30 30),Z923,Z923⟩,Z1956,(R u124 Z2987 124)⟩,⟨⟨Z192,(R (R (R Z5763 u32 32) u96 96) u112 112),Z192,Z192⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z7329 u16 16),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,(R u109 (R u107 Z2129 107) 109),Z3489⟩,⟨⟨Z397,Z6318,Z397,Z397⟩,⟨Z1397,(R Z7534 u30 30),Z1397,Z1397⟩,(R u45 Z2331 45),Z3854⟩,⟨⟨Z609,Z6758,Z609,Z609⟩,⟨Z1773,(R Z7791 u30 30),Z1773,Z1773⟩,(R u113 Z2613 113),(R (R (R Z4774 u8 8) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5355 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u87 87),Z7191,(R Z985 u87 87),(R Z985 u87 87)⟩,Z1985,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z239 65),Z6002,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R (R Z7364 u16 16) u30 30),Z1283,Z1283⟩,Z2204,Z3589⟩,⟨⟨Z465,(R Z6410 u92 92),Z465,Z465⟩,⟨(R Z1490 u30 30),(R Z7691 u92 92),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R (R Z2458 u16 16) u64 64),(R (R Z4083 u32 32) u96 96)⟩,⟨⟨(R u109 Z663 109),(R Z6849 u30 30),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u107 Z1827 107),(R u113 Z2712 113),(R (R Z4884 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5467 u22 22) u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1076,(R Z7239 u30 30),Z1076,Z1076⟩,Z2028,Z3326⟩,⟨⟨(R Z294 u78 78),Z6146,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1310,(R Z7392 u16 16),Z1310,Z1310⟩,(R u43 Z2243 43),Z3672⟩,⟨⟨Z505,Z6526,Z505,Z505⟩,⟨Z1515,Z7728,Z1515,Z1515⟩,(R u113 Z2512 113),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z756,Z6915,Z756,Z756⟩,Z1866,(R (R Z2784 u120 120) u126 126),(R (R Z4992 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R (R Z5666 u32 32) u96 96),Z173,Z173⟩,⟨Z1140,Z7281,Z1140,Z1140⟩,(R u56 Z2057 56),Z3417⟩,⟨⟨Z341,(R Z6242 u16 16),Z341,Z341⟩,⟨Z1352,(R (R Z7444 u30 30) u92 92),Z1352,Z1352⟩,(R u45 Z2310 45),Z3759⟩,⟨⟨(R u107 Z551 107),Z6610,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u127 Z1614 127),(R Z7764 u92 92),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2549 113),(R (R Z4561 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1890,(R u56 (R u24 Z2859 24) 56),(R (R Z5080 u20 20) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26078 ok26078)
