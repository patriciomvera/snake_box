import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s42085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808609) (lf 9445579732637779984420) (lf 57349)) (node (lf 6509813785) (lf 6198790635077291409424) (lf 6509813785) (lf 6509813785)) (node (lf 12819292319) (lf 136353133035596) (lf 12819292319) (lf 12819292319)) (node (lf 8657838169) (lf 8707628889501600137224) (lf 8657838169) (lf 8657838169))) (node (node (lf 40134926082057) (lf 3309867) (lf 1153014971685601322) (lf 40134926082057)) (node (lf 10994466657705893576714) (lf 94568200896536) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 972891882211803272) (lf 1098994316951322636) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726091) (lf 7231862344203410636812) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891648401540) (lf 3424599) (lf 855787290273235004) (lf 918828891648401540)) (node (lf 11289920813158069854242) (lf 954875276826345500) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 44535523123217) (lf 116009885696042) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306159701) (lf 9445804899425009385484) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 117110136283269) (lf 878285499884830736) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 112161729380396) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 1062972121565462608) (lf 1630359) (lf 1630359)) (node (lf 140754200477912) (lf 936830091722686484) (lf 140754200477912) (lf 140754200477912)))) (node (node (node (lf 1597575) (lf 3350935) (lf 1153011673151111204) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1143993478645252112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 139654620758136) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 7010609499510527197192) (lf 1990887) (lf 1990887))) (node (node (lf 92919001391241) (lf 3408183) (lf 1062942977796407338) (lf 92919001391241)) (node (lf 33538124849165) (lf 138548666662936) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 1004392886789505044) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 7010528436916257636364) (lf 15906726093) (lf 15906726093))) (node (node (lf 711647915559436422) (lf 3309923) (lf 1153024867290644540) (lf 711647915559436422)) (node (lf 33538661834789) (lf 98966650126366) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 950367285460631602) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 6936741461720796839950) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546503) (lf 286748) (lf 10671546503) (lf 10671546503)) (node (lf 11511025036863824265240) (lf 13422362670) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564270233) (lf 6051162634893771505672) (lf 14564270233) (lf 14564270233)) (node (lf 70926889558125) (lf 9003074038853966594068) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 91266444886054) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 98965710602256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503794375) (lf 122604673761288) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 8781587002582412951560) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3178821) (lf 8707709977384637136946) (lf 10403029131)) (node (lf 11611185293) (lf 1134999473395925020) (lf 11611185293) (lf 11611185293)) (node (lf 130306960629957) (lf 1004400584444756004) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438094895) (lf 936825693676175372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5435957257) (lf 3244399) (lf 9445795923012080205892) (lf 5435957257)) (node (lf 93091568025198314593222676) (lf 92365419561000) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 129756532932664) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040562678857908) (lf 8707800029585975410702) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118757524668552) (lf 107214597963822) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819259547) (lf 109963242962996) (lf 12819259547) (lf 12819259547)) (node (lf 2056415) (lf 639585920856735752) (lf 2056415) (lf 2056415)) (node (lf 141304224719037) (lf 7674611236765148987428) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 8781587019075087368230) (lf 2617368583)) (node (lf 31338833174537) (lf 711652306021744664) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 950357387305697292) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 9445372553860781031436) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3408207) (lf 882808885621522488) (lf 80999653353768227677749252)) (node (lf 61027123585063) (lf 1135006070465789980) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 1062972118612672548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958097) (lf 7674728317161321299980) (lf 1958097) (lf 1958097))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930803) (lf 900812290893873192) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 1153024867290472508) (lf 974919) (lf 974919)) (node (lf 70926621122665) (lf 6936723450620822208532) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 2080563215) (lf 786467) (lf 2080563215) (lf 2080563215)) (node (lf 68723570745373) (lf 138550679928886) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241820701) (lf 7674584199774221926408) (lf 6241820701) (lf 6241820701)) (node (lf 70927023726655) (lf 846766893926121508) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 155655) (lf 17249067261) (lf 9445588739837034741796) (lf 155655)) (node (lf 6509797393) (lf 9150269686876188377104) (lf 6509797393) (lf 6509797393)) (node (lf 139650796011678) (lf 13825212494) (lf 139650796011678) (lf 139650796011678)) (node (lf 876645) (lf 6936777487219280986120) (lf 876645) (lf 876645))) (node (node (lf 79791760605869319544422404) (lf 3440943) (lf 846770195413827626) (lf 79791760605869319544422404)) (node (lf 10994736874783047434250) (lf 7379508360984463310872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893214411) (lf 1004392886386851854) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 8781388846397831544844) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 3318163) (lf 7674728343549600366652) (lf 43432789811215)) (node (lf 100617462112403) (lf 113256140750876) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395921) (lf 950367284923760682) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867061) (lf 6567779558648170446862) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822230218758660702340) (lf 878288798419763216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 136350985551916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 134154579509352) (lf 5973385289) (lf 5973385289)) (node (lf 8523833451) (lf 1153002877057695764) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1335443) (lf 3227913) (lf 9445804912619148918820) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 756683905322778640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 1117009263874277460) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 8707709954294892953608) (lf 1925315) (lf 1925315))) (node (node (lf 6198790635083801870468) (lf 3178809) (lf 9003074050948594499626) (lf 6198790635083801870468)) (node (lf 11068532865973856059404) (lf 1116976278525444120) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 950362885400789012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 8781415867995595816972) (lf 15906676941) (lf 15906676941))) (node (node (lf 927828394321764486) (lf 3228009) (lf 9445804925813288452156) (lf 927828394321764486)) (node (lf 64324987412517) (lf 113260301500446) (lf 64324987412517) (lf 64324987412517)) (node (lf 941365585509941392) (lf 1062972119552196658) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104933028021) (lf 846754799298215950) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1677893641) (lf 112155286593564) (lf 1677893641) (lf 1677893641)) (node (lf 11511308765289750265880) (lf 786478) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1007699) (lf 7674476113383164837896) (lf 1007699) (lf 1007699)) (node (lf 114852675792889672658419804) (lf 6567788577942053109796) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074084997) (lf 3293467) (lf 1153012772662345766) (lf 11074084997)) (node (lf 100616656707719) (lf 112159850332176) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 950373879711924232) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 1152996279988322312) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3342661) (lf 8707746006181656166450) (lf 11476787339)) (node (lf 15906218125) (lf 927836086473162780) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132676) (lf 950362886474530852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538449985582) (lf 1152998479011184652) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9731956873) (lf 3482023) (lf 1098992666073170000) (lf 9731956873)) (node (lf 134702322573477) (lf 100066832859176) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 134155384815672) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 1071934784022577166) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 12080930868) (lf 10671579283) (lf 10671579283)) (node (lf 12013887643) (lf 136351522422836) (lf 12013887643) (lf 12013887643)) (node (lf 1728667) (lf 666607515399782408) (lf 1728667) (lf 1728667)) (node (lf 139104664527069) (lf 9002776810074652622884) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 8781713119864653971494) (lf 13355786375)) (node (lf 57728185999397) (lf 819738698689249304) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 950362884863918092) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757368004680) (lf 666609714423037964) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000834017453136398098436) (lf 3178833) (lf 1071960072789655608) (lf 81000834017453136398098436)) (node (lf 11142328850567594819598) (lf 918834384642424860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 1153037514090479652) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105553) (lf 936825695286984716) (lf 2105553) (lf 2105553))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 9371873823335123632168) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777875) (lf 1004417078864248894) (lf 1777875) (lf 1777875)) (node (lf 113643749955258445950943320) (lf 765693304271880212) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 87421577519247) (lf 16644333688) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658900734476825231388) (lf 9298077847537477845046) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 14832804045) (lf 747672308692598792) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711701987074490430) (lf 90166933258276) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 936838889426518052) (lf 1106053)) (node (lf 352291) (lf 774698303697944592) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 14227865684) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 846751500763332616) (lf 942147) (lf 942147))) (node (node (lf 110510650499207) (lf 3162419) (lf 8707718980185845383210) (lf 110510650499207)) (node (lf 1053936882281627786) (lf 7379517368183718068248) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 950362884998135822) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 6936723446222775697420) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 3473761) (lf 9445615774628938547260) (lf 81605370723237347941498886)) (node (lf 12282388627) (lf 139646433230876) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502259728) (lf 1062972119015325738) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727329300565) (lf 8707601871202370748430) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3691192343) (lf 13087408144) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 7600959372857044434988) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 1153051261139943532) (lf 8120967257) (lf 8120967257)) (node (lf 2072827) (lf 8707709960891962720276) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3178765) (lf 8707628905994274553894) (lf 872488965)) (node (lf 99517413499013) (lf 7600815242275805528080) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 1004380791356112904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 7231979435594699227144) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399558) (lf 3178813) (lf 846774590507515954) (lf 7379454317793767399558)) (node (lf 11611234445) (lf 927828389891653660) (lf 11611234445) (lf 11611234445)) (node (lf 130305886871749) (lf 1062965520469164052) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 6936777489418304241676) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 3178861) (lf 936853183077679166) (lf 1140973581)) (node (lf 64325524332597) (lf 138549069316126) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990867) (lf 1153044112099770418) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 7674692289463813898254) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84628054252196339615170568) (lf 138551552344092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819341467) (lf 927851479636181038) (lf 12819341467) (lf 12819341467)) (node (lf 104576584825608356753915930) (lf 6051171642093026263048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792886373586534460) (lf 747687705076613156) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 846767996390572070) (lf 13221601413)) (node (lf 1035927981128999074) (lf 136349106503696) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535120453641) (lf 1062972116733624328) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 9445831918823750402056) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 1062947375842918450) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 100059182383132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 950367284521107492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 846753702739410956) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697043081) (lf 3277173) (lf 9445804936808404729936) (lf 114908697043081)) (node (lf 134702859460757) (lf 113260972589096) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 950367286131720252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 738671706507608084) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269899) (lf 13423108168) (lf 1269899) (lf 1269899)) (node (lf 1126004373065187482) (lf 9150503893848021368884) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 9224371956932425629850) (lf 9445399573259522048008) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131228) (lf 7010564478907416199204) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208417415) (lf 3260711) (lf 8707664936990316838954) (lf 11208417415)) (node (lf 11342766245) (lf 1116976278524887064) (lf 11342766245) (lf 11342766245)) (node (lf 114912455598217) (lf 1004407179904008204) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757367775272) (lf 9002677717688710758412) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 112709673787525) (lf 3375445) (lf 1062957271447273528) (lf 112709673787525)) (node (lf 1417361) (lf 13825064988) (lf 1417361) (lf 1417361)) (node (lf 8781650092566125297806) (lf 950362886608748582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 9445669791436188024844) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 9372062974519473537064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 1153044112905076798) (lf 1777815) (lf 1777815)) (node (lf 113643749955258445145505848) (lf 801722101290909716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581552459926) (lf 17046986878) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 116561655005256) (lf 139100905971885) (lf 139100905971885)) (node (lf 794719) (lf 8707610875103090622472) (lf 794719) (lf 794719)) (node (lf 9445881521099734106334) (lf 1153011673150717988) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 9445669804630327558180) (lf 1597573)) (node (lf 1400995) (lf 918813493921284112) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 16643981408) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1062924286098341896) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3326259) (lf 936842187961401386) (lf 84122371432581)) (node (lf 59926403964965) (lf 113259898847256) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 1062972117136277518) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590572) (lf 9445480640251838119948) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113809185431687) (lf 3162467) (lf 9445669817824467091516) (lf 113809185431687)) (node (lf 33538930286643) (lf 92369580261406) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858316945) (lf 1153044111562899498) (lf 114912858316945) (lf 114912858316945)) (node (lf 112434676557187076642734132) (lf 7231871352502177021966) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10268893319) (lf 878301993096364056) (lf 10268893319) (lf 10268893319)) (node (lf 31339638497305) (lf 9150503889449974857772) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368585) (lf 1153052361456877678) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 9445588731040941719572) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3293455) (lf 846767993437749286) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 9371702673355143708688) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1004393985495842824) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 7674728314962298044424) (lf 7047258149) (lf 7047258149))) (node (node (lf 1812045835) (lf 3326269) (lf 1062947375842525234) (lf 1812045835)) (node (lf 130303739125925) (lf 900812289282998300) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 1004393987374891044) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 9445534683447366664204) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5435957263) (lf 3309933) (lf 8707800059272789360708) (lf 5435957263)) (node (lf 33538661720085) (lf 94569274638376) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 122608297689144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618513076) (lf 9445579720543152078862) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 972861642219094152) (lf 11275624488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845873331) (lf 139646433230894) (lf 16845873331) (lf 16845873331)) (node (lf 2056413) (lf 6936615357632695353352) (lf 2056413) (lf 2056413)) (node (lf 139105067245757) (lf 6567806592340562624548) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 8781505954281794551846) (lf 7231862348606289805445)) (node (lf 1384489) (lf 900799096754339856) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 950349690724188172) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 7674485122781442850828) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 3440973) (lf 9445795913116475555890) (lf 42333143965709)) (node (lf 34637770743823) (lf 6442827804) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806735) (lf 1004417077119418404) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936173) (lf 9445579719443640451084) (lf 17248936173) (lf 17248936173))) (node (node (lf 1204243) (lf 3424633) (lf 1153051255569743976) (lf 1204243)) (node (lf 1098981675319574676) (lf 138549740404776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729159) (lf 1062972120223285308) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 8707601874500905631764) (lf 17114783927) (lf 17114783927))) (node (node (lf 4093878285) (lf 13825761358) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 113261912113206) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 738665109437841416) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 8707664933691781955620) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40133315338245) (lf 3162411) (lf 882798990016839722) (lf 40133315338245)) (node (lf 92919873962120) (lf 92369177608216) (lf 92919873962120) (lf 92919873962120)) (node (lf 7969930299079227113608) (lf 116007872823308) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 6567779557548658819084) (lf 7315742763) (lf 7315742763))) (node (node (lf 918813498284261508) (lf 3490133) (lf 140746079141944) (lf 918813498284261508)) (node (lf 30240126951443) (lf 16912449564) (lf 30240126951443) (lf 30240126951443)) (node (lf 44535523156041) (lf 1062972118746890278) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 1152998479011577868) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322675) (lf 9297969755648862617644) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 1098994320709419076) (lf 1827015) (lf 1827015)) (node (lf 1153058410315284696) (lf 9002812830075578630164) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2080612377) (lf 1135017070347386952) (lf 2080612377) (lf 2080612377)) (node (lf 69823216672815) (lf 139651399532616) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827023) (lf 7010528434717234380808) (lf 1827023) (lf 1827023)) (node (lf 9408965512754617893054) (lf 846766896878944292) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 70926889590881) (lf 7231979450987862016036) (lf 90117)) (node (lf 6509813777) (lf 6641512492847125954576) (lf 6509813777) (lf 6509813777)) (node (lf 17114325175) (lf 138552156323916) (lf 17114325175) (lf 17114325175)) (node (lf 8657838161) (lf 8781415865796572561416) (lf 8657838161) (lf 8657838161))) (node (node (lf 79790579942186610048679940) (lf 3326251) (lf 7010609518202224869418) (lf 79790579942186610048679940)) (node (lf 10994736874783114616866) (lf 7527046284777389129752) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1663051) (lf 1153037512479866892) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 7674584201973245181964) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3490135) (lf 8707718990081450033212) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 112156629106716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412305) (lf 950362886877184042) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306159669) (lf 9445831921022773657612) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 810731505810817156) (lf 79169333723152) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855784546461073558) (lf 113261241024556) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023575) (lf 1153037517043269712) (lf 2023575) (lf 2023575)) (node (lf 140754200461528) (lf 1062930883168108564) (lf 140754200461528) (lf 140754200461528)))) (node (node (node (lf 1204363) (lf 3514795) (lf 8781713118765142343716) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 6198817656675055681552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 7231970428395444469768) (lf 1892547) (lf 1892547))) (node (node (lf 110511187435657) (lf 3424567) (lf 1098971775352242218) (lf 110511187435657)) (node (lf 59927477723173) (lf 139648178307096) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947140) (lf 950350790772703252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 7674611223571009454092) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600770206283894702214) (lf 3342691) (lf 8781713131959281877052) (lf 7600770206283894702214)) (node (lf 33538661834773) (lf 100066161770526) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912724066449) (lf 116010422960178) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576181) (lf 8707628892800135020558) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282224791) (lf 1335324) (lf 12282224791) (lf 12282224791)) (node (lf 11511308765289750364200) (lf 13690830894) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16711884953) (lf 630578718380752904) (lf 16711884953) (lf 16711884953)) (node (lf 70926889558077) (lf 9445795896623801139220) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 1062940778772758566) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 100065222246416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 950362884595482632) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 9002947931467330224136) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3195205) (lf 8781496953679609561138) (lf 11476770955)) (node (lf 15906218149) (lf 94561087356956) (lf 15906218149) (lf 15906218149)) (node (lf 121509793800333) (lf 90165523972132) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538450182222) (lf 76972793724940) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10035389073414974177288) (lf 3285391) (lf 9445804930211334963268) (lf 10035389073414974177288)) (node (lf 103915996995749) (lf 1116985074618056744) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307415701) (lf 129757338239032) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 8781587005880947834894) (lf 2023543) (lf 2023543))) (node (node (lf 2080612379) (lf 1335342) (lf 2080612379) (lf 2080612379)) (node (lf 16845889715) (lf 113261777895476) (lf 16845889715) (lf 16845889715)) (node (lf 1826971) (lf 8781289765007005958152) (lf 1826971) (lf 1826971)) (node (lf 141304224653533) (lf 765702103586127908) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9445669805729839185958) (lf 9597689991)) (node (lf 57728185999399) (lf 756688302966538264) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527523827993837576) (lf 116007872430092) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15503777959) (lf 6051198665889813790732) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 3457359) (lf 936852081955274808) (lf 81000833945388945089052676)) (node (lf 61026049777679) (lf 1144013269854748700) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 1071979317867429924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248919761) (lf 882782499758440460) (lf 17248919761) (lf 17248919761))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9150485872852442087464) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 1153037515701092412) (lf 581655) (lf 581655)) (node (lf 70926621122617) (lf 8781397857995132813332) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 4228112407) (lf 1335392) (lf 4228112407) (lf 4228112407)) (node (lf 1423171020843745308) (lf 139650191573046) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 8389369933) (lf 738665112659066888) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634747998) (lf 855774093315080228) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 155659) (lf 17249067257) (lf 7674728330355460833316) (lf 155659)) (node (lf 6509764625) (lf 9297843639466133225488) (lf 6509764625) (lf 6509764625)) (node (lf 565315) (lf 136353267253326) (lf 565315) (lf 565315)) (node (lf 876647) (lf 7674647250169005228040) (lf 876647) (lf 876647))) (node (node (lf 79791760605869320014209030) (lf 3457327) (lf 8707709972986590625834) (lf 79791760605869320014209030)) (node (lf 11611234443) (lf 810731502253277208) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1004393985898496014) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 9002749775282748817420) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863553039) (lf 3375457) (lf 882808888037507132) (lf 43433863553039)) (node (lf 133602945179827) (lf 1117005965339246620) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750363153) (lf 950373881993625642) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528306045013) (lf 738668407972724750) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 954862087049461892) (lf 9663963152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220062870) (lf 138550008840236) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 140751649374312) (lf 8120901717) (lf 8120901717)) (node (lf 17114833147) (lf 7231970434992514236436) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597587) (lf 3260681) (lf 9445831934216913190948) (lf 1597587)) (node (lf 99517413531813) (lf 92368640737296) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 1144050653250650208) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 8781496930589865377800) (lf 1925283) (lf 1925283))) (node (node (lf 7379382255801213173892) (lf 3211577) (lf 9445795908718429044778) (lf 7379382255801213173892)) (node (lf 11068532865973856010252) (lf 756691601501437980) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114897932) (lf 950367283447365652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676909) (lf 9002776796880513089548) (lf 15906676909) (lf 15906676909))) (node (node (lf 927828394254614662) (lf 3260777) (lf 9445831947411052724284) (lf 927828394254614662)) (node (lf 64324987412501) (lf 116558836432926) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 1098994319501459506) (lf 696403) (lf 696403)) (node (lf 136905641205973) (lf 1152999578522812430) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3825410069) (lf 116559171977244) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 16643981358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1007691) (lf 630578721601978376) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658419772) (lf 747687701855387684) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 7010609516003201613862) (lf 13221568645)) (node (lf 127005875314855) (lf 113259361976336) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 1004417075240370184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 9003074032256896827400) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3375433) (lf 9002893911361545863218) (lf 13624270987)) (node (lf 103915460010125) (lf 94564442800156) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1004406082002976804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538181550126) (lf 7010609501709550452748) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 114908697059465) (lf 3178869) (lf 1153035862406922320) (lf 114908697059465)) (node (lf 134702322573461) (lf 9150404808059149271080) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206549) (lf 140751649374264) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 1152999578523205646) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579275) (lf 13087703092) (lf 10671579275) (lf 10671579275)) (node (lf 16845791403) (lf 138550545711156) (lf 16845791403) (lf 16845791403)) (node (lf 2056395) (lf 6936642379230459625480) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 9445498667844487168036) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 9445795906519405789222) (lf 10134610055)) (node (lf 57727112224777) (lf 10200776728) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 846753702135431180) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004648) (lf 6936642381429482881036) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112709673787531) (lf 3211601) (lf 1098981670956531768) (lf 112709673787531)) (node (lf 91277957943849737030778894) (lf 100062001020956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 1153044111160246308) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753462198480) (lf 8707800028486463782924) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258023) (lf 9150539916047970631720) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827033) (lf 1062972120357503038) (lf 1827033) (lf 1827033)) (node (lf 113643749955258445950943288) (lf 6936741465019331723284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 105014032031887) (lf 16644595832) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685058221) (lf 9298276005921082507318) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 6936723444023752441864) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 1062939679261130788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 8707800041680603316260) (lf 1138821)) (node (lf 417827) (lf 79167924437008) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 136353669906516) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 882780298319167496) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 3195187) (lf 7674728333653995716650) (lf 92919001325703)) (node (lf 1417261) (lf 7527091320773662916632) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 1004406080526581774) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 7674593209172499939340) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 87420906365067) (lf 3490145) (lf 936852083566051388) (lf 87420906365067)) (node (lf 16308953267) (lf 1135043453861691420) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632368042000) (lf 1071972721200316458) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329169461) (lf 8781388847497343172622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 79171280199696) (lf 3691241495) (lf 3691241495)) (node (lf 31339772715033) (lf 900814489917128748) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 1153051261945249900) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 9002857866071852417044) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 801731996895559718) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 7822176171160722800656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 950340894362599432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 7674701293364533772296) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399556) (lf 3195197) (lf 882803388063350834) (lf 7379454317793767399556)) (node (lf 15906218155) (lf 1116979577059786780) (lf 15906218155) (lf 15906218155)) (node (lf 112713566560397) (lf 1098994317488193556) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 801717706465624076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898509) (lf 3195245) (lf 9445795919713545322558) (lf 44531361898509)) (node (lf 31339638464533) (lf 139648580960286) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 116011093688376) (lf 1728659) (lf 1728659)) (node (lf 139104664461493) (lf 846754802251038734) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84122774184073) (lf 10940039198) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845889725) (lf 109957605818414) (lf 16845889725) (lf 16845889725)) (node (lf 1827037) (lf 6124958618387998687240) (lf 1827037) (lf 1827037)) (node (lf 141304224768245) (lf 8707610890496253411364) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 8707709970787567370278) (lf 11074183301)) (node (lf 1035920284480454790) (lf 138548129792016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259986953) (lf 1153037512211431432) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 6051171644292049518604) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3244363) (lf 1098976173398753330) (lf 1155085)) (node (lf 34637770743847) (lf 376860) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898083468) (lf 1004410480049553444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 8707709956493916209164) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 3252619) (lf 9445831958406169002064) (lf 14026940557)) (node (lf 134702322458773) (lf 116559507521576) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 116011094048828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 6936714443421567451156) (lf 17114783987) (lf 17114783987))) (node (node (lf 4093878299) (lf 13423370312) (lf 4093878299) (lf 4093878299)) (node (lf 1126004373065121946) (lf 9298077846437966217268) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810525) (lf 6125057697579801018376) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 7231925407792333471780) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 9002812842170206535722) (lf 13356032135)) (node (lf 92919941079177) (lf 86871619387416) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 950367282910494732) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196222757233557544) (lf 9445399575458545303564) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 112711552868493) (lf 3391829) (lf 1098986069003108408) (lf 112711552868493)) (node (lf 1384593) (lf 14227767324) (lf 1384593) (lf 1384593)) (node (lf 8781650092566125265038) (lf 1004406082137194534) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 1062926485121990668) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 11543101484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 950373883738456132) (lf 1728711) (lf 1728711)) (node (lf 113643749955257345633878072) (lf 6936777493816350752788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 999903581552459918) (lf 17047249022) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138551150149804) (lf 13422559304) (lf 138551150149804) (lf 138551150149804)) (node (lf 778319) (lf 9445480638052814864392) (lf 778319) (lf 778319)) (node (lf 9445881521099733975230) (lf 7010609514903689986084) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1062939679261524004) (lf 1138823)) (node (lf 1466531) (lf 79171279880208) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 16912449632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1071931485487300616) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499205) (lf 3424565) (lf 8707800044979138199594) (lf 110510650499205)) (node (lf 33538124898317) (lf 116558433779736) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162629) (lf 1099000914155307022) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 6567806579146423091212) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113810124972175) (lf 3195235) (lf 1062952873401057340) (lf 113810124972175)) (node (lf 31339638579237) (lf 756691605259616286) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 122607492333618) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028083) (lf 8707610878401625505806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282175639) (lf 10939990040) (lf 12282175639) (lf 12282175639)) (node (lf 66524279119913) (lf 927836087681400876) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 1153055659186454644) (lf 16711885013) (lf 16711885013)) (node (lf 2056427) (lf 9445615752638705991700) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3326223) (lf 855775192826708006) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 94567664025616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302198343) (lf 950352988990685192) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 8707745983091911983112) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3162431) (lf 1098976173398360114) (lf 2885787659)) (node (lf 103915460059277) (lf 918826688060915740) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 950352990869733412) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 846753699786588172) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 3342701) (lf 9445669822222513602628) (lf 1140957193)) (node (lf 64325524299813) (lf 7527046293573482151976) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 116011630624824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618382004) (lf 7674728318260832927758) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118757524684948) (lf 927833893154439208) (lf 118757524684948) (lf 118757524684948)) (node (lf 12684976283) (lf 1144050653250650158) (lf 12684976283) (lf 12684976283)) (node (lf 1810587) (lf 7010402333927667777544) (lf 1810587) (lf 1810587)) (node (lf 139105067180221) (lf 765702100364902436) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1105927) (lf 3473695) (lf 9445588740936546369574) (lf 1105927)) (node (lf 31338833174565) (lf 9150503874056812068880) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 1004392886252634124) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 639588119879991308) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3457357) (lf 9003083062545895768114) (lf 42334217707533)) (node (lf 61027123585067) (lf 136347495284764) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465414) (lf 116009483436068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 855760901994168332) (lf 1958125) (lf 1958125))) (node (node (lf 3422724115) (lf 3449251) (lf 1153052355081388136) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 139649252048936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974937) (lf 1071979319478042684) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 9002749779680795328532) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 116560447045686) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321693) (lf 6936714436824497684488) (lf 6510321693) (lf 6510321693)) (node (lf 9445872510601273245884) (lf 8781451909986754379812) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 22541666230281) (lf 3195179) (lf 93465468141610) (lf 22541666230281)) (node (lf 1400875) (lf 7822176175558769311768) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 122604942589964) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960491) (lf 738667308461096972) (lf 7449960491) (lf 7449960491))) (node (node (lf 7527046280383705464964) (lf 3539285) (lf 1099008059235991608) (lf 7527046280383705464964)) (node (lf 63225610018867) (lf 17046683676) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750412365) (lf 1153037514224697382) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 8781713105571002810380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 1153037516237963332) (lf 2023647) (lf 2023647)) (node (lf 140754200477940) (lf 9445534687845413175316) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 2080612369) (lf 116561319559252) (lf 2080612369) (lf 2080612369)) (node (lf 69823216672799) (lf 113263388508236) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 7231889363602151653384) (lf 2089183) (lf 2089183)) (node (lf 2105473) (lf 8707709969688055742500) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 1729453183732744288) (lf 855774096133701668) (lf 155653)) (node (lf 1946361873) (lf 83572547584016) (lf 1946361873) (lf 1946361873)) (node (lf 17114325151) (lf 139651667968076) (lf 17114325151) (lf 17114325151)) (node (lf 106390194929471084095537232) (lf 9445498652451324379144) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 7231970447087142141994) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 10200924184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 1153044109549633548) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 738667311682322444) (lf 16846282987) (lf 16846282987))) (node (node (lf 25839664226315) (lf 3359067) (lf 8781505966376422457404) (lf 25839664226315)) (node (lf 11289920812058490978322) (lf 1117004865827602460) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750395977) (lf 1004406082405629994) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415253) (lf 6125057700878335901710) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954846693886673028) (lf 107212047613968) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161190) (lf 116559775957036) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002143725928598) (lf 129756532932712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523849851) (lf 1071938082557067284) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1335435) (lf 3178761) (lf 9003074047650059616292) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 86871082516496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 918844281589432392) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 7674692286165279014920) (lf 1892515) (lf 1892515))) (node (node (lf 110512261177481) (lf 3506487) (lf 1153014971685994538) (lf 110512261177481)) (node (lf 59926403915789) (lf 7527172385566955733016) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 950352989795991572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 765688909446594572) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927820697673220230) (lf 3178857) (lf 9003074060844199149628) (lf 927820697673220230)) (node (lf 64325524299827) (lf 109961766567966) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 122607492726834) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028069) (lf 6936777490517815869454) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 548892) (lf 12282159239) (lf 12282159239)) (node (lf 11511308765289750364184) (lf 13825065006) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 761931) (lf 6936606350433440595976) (lf 761931) (lf 761931)) (node (lf 70926889492541) (lf 9445831925420820168724) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 1071947978161717286) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 819734303461523472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 1004406080123928584) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 9445669789237164769288) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3227973) (lf 9002857882564526833714) (lf 13624254603)) (node (lf 12684992653) (lf 11543085084) (lf 12684992653) (lf 12684992653)) (node (lf 130305886822541) (lf 116009483042852) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538450182190) (lf 1062926485121597452) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 79724190736521) (lf 3309935) (lf 9445831951809099235396) (lf 79724190736521)) (node (lf 103915996995733) (lf 1134999473395974184) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704738771093) (lf 130856849883192) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 9445669792535699652622) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946378251) (lf 1597486) (lf 1946378251) (lf 1946378251)) (node (lf 12819194011) (lf 116560312827956) (lf 12819194011) (lf 12819194011)) (node (lf 1728715) (lf 9445372551661757775880) (lf 1728715) (lf 1728715)) (node (lf 141304224653501) (lf 8707628904894762926116) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 1062940778773151782) (lf 10134560903)) (node (lf 57727112241161) (lf 774702701744455704) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 122604942196748) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108016365720617126) (lf 6124985642184786214924) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 3490127) (lf 103361072824376) (lf 81000834017446539126980612)) (node (lf 61027123585039) (lf 12214255644) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 1098994318561935396) (lf 131405666967695) (lf 131405666967695)) (node (lf 2105581) (lf 8707745985290935238668) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 9371846801737359360040) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 1153024867290570812) (lf 974871) (lf 974871)) (node (lf 66528306077753) (lf 9445480644649884631060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 4228112399) (lf 786499) (lf 4228112399) (lf 4228112399)) (node (lf 1423205656064065580) (lf 7527172402059630149686) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 6241755165) (lf 8707601867903835865096) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 882795691481956388) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548883) (lf 17249050873) (lf 882795693897973796) (lf 548883)) (node (lf 303139) (lf 9371630615761105649680) (lf 303139) (lf 303139)) (node (lf 581699) (lf 138552290541646) (lf 581699) (lf 581699)) (node (lf 942183) (lf 8707664918298619166728) (lf 942183) (lf 942183))) (node (node (lf 79791760605869320014209028) (lf 3506479) (lf 8781496949281563050026) (lf 79791760605869320014209028)) (node (lf 15772000427) (lf 9150395792063801491480) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 950352989393338382) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 9445471633052583362572) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603750411) (lf 3408225) (lf 8707746011679214305340) (lf 25840603750411)) (node (lf 12148170899) (lf 136347495694364) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 116009886089258) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 66528306044981) (lf 6936714440123032567822) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954862087250813060) (lf 10939924496) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772813353) (lf 139649520484396) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 1099008065611399276) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 7674692292762348781588) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 765703199876530214) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 7379454313390888255504) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 950336496316022792) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 9002857859474782650376) (lf 1990851) (lf 1990851))) (node (node (lf 7379454313395251101828) (lf 3277113) (lf 9445804915917683802154) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 86864505847836) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 950373880517230612) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 9445498654650347634700) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 3309929) (lf 7674728344649111994430) (lf 1187857)) (node (lf 33538930286629) (lf 10603986974) (lf 33538930286629) (lf 33538930286629)) (node (lf 1745107) (lf 1099000916571226162) (lf 1745107) (lf 1745107)) (node (lf 136905641205941) (lf 7010609502809062080526) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759285257) (lf 116561319460892) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819341491) (lf 16912449582) (lf 12819341491) (lf 12819341491)) (node (lf 614427) (lf 8707493781512778776584) (lf 614427) (lf 614427)) (node (lf 114852675792889672658288700) (lf 6936723459416915230756) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 7231970444888118886438) (lf 10000375941)) (node (lf 127005875298439) (lf 116557896908816) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 116007604387848) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 9445795890026731372552) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3408201) (lf 9002947954557074407474) (lf 11476885643)) (node (lf 130303739076749) (lf 1116987273641295900) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 950363985986175012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718443) (lf 7231970430594467725324) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940559) (lf 3195253) (lf 8781713142954398154832) (lf 14026940559)) (node (lf 103915996881045) (lf 109962437656616) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 140752454680632) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114800375) (lf 6272631656766815633428) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302683) (lf 12215148598) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 139650057355316) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 7674512142180183867400) (lf 1663131) (lf 1663131)) (node (lf 139104664395965) (lf 801730897383931940) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 9003083055948826001446) (lf 11208351879)) (node (lf 57728185999369) (lf 900803493189877784) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 1004406080392364044) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 7231790286609372577804) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835723) (lf 3244369) (lf 1153024867290284088) (lf 112711552835723)) (node (lf 11611218065) (lf 13422362652) (lf 11611218065) (lf 11611218065)) (node (lf 8781650092566125297862) (lf 950352991003951142) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 8781587004781436207116) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 1144006672785342504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777863) (lf 1071979319612260414) (lf 1777863) (lf 1777863)) (node (lf 113643749955258445950812216) (lf 9002776801278559600660) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014031999119) (lf 16912769148) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 112163608428616) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 7674593206973476683784) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887615) (lf 1071946878650089508) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 8781587017975575740452) (lf 1204357)) (node (lf 1351843) (lf 9663905808) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 138552693194836) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 936823494652919816) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3227955) (lf 882798992432857130) (lf 110511187370119)) (node (lf 33538124898341) (lf 109961363914776) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634004080183119200394) (lf 122605076807694) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 747674510937079820) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113809185431691) (lf 3514795) (lf 8707800054874742849596) (lf 113809185431691)) (node (lf 8929043885775664726162) (lf 1144050653250650140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858317001) (lf 1098994318964588586) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434676557187077582389300) (lf 9445471634152094990350) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268893331) (lf 107212048171024) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 7600977387255553949740) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 1099009165928333422) (lf 8120901705) (lf 8120901705)) (node (lf 17114816747) (lf 9445579723841686962196) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 6936777503711955402790) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 756683908678221840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 950349690455752712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 855758702970912776) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3244349) (lf 936846584397103154) (lf 1138699)) (node (lf 103915460059301) (lf 819747494782369820) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 1153037513016737812) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 8707664920497642422284) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973577) (lf 3244397) (lf 9445831948510564352062) (lf 1140973577)) (node (lf 64325255864357) (lf 7600959365160463040542) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 122608163455032) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 8707709957593427836942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119307280490633) (lf 13087522846) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685041835) (lf 927853678659469358) (lf 12685041835) (lf 12685041835)) (node (lf 1810643) (lf 6272532570977943535624) (lf 1810643) (lf 1810643)) (node (lf 141304224768189) (lf 8781397866791225835556) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 8781496947082539794470) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 139647641436176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 1153044109281198088) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 6272532573176966791180) (lf 7449944167) (lf 7449944167))) (node (node (lf 42332338626571) (lf 3375437) (lf 1153019369732505650) (lf 42332338626571)) (node (lf 25841409253391) (lf 112155286683676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 936838888017231908) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 8781496932788888633356) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940553) (lf 3375481) (lf 1071986461069115496) (lf 14026940553)) (node (lf 846776247694688404) (lf 11275075624) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9002984002601856041108) (lf 122608163815484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880247) (lf 7231862348601457147924) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329101) (lf 13691543628) (lf 1946329101) (lf 1946329101)) (node (lf 1126003272882405530) (lf 109963377180726) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321749) (lf 6272631650169745866760) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 7674647265562168016932) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 9445534699940041080874) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 9150296712871999160344) (lf 11342766217) (lf 11342766217)) (node (lf 119311039013001) (lf 950373879980359692) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 6125057699778824273932) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 3424597) (lf 114356189265976) (lf 112711552835717)) (node (lf 11544101008) (lf 786460) (lf 11544101008) (lf 11544101008)) (node (lf 8781650092016033906830) (lf 1004407181648838694) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 1071933684510949388) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 3408255) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642841255) (lf 98967589650476) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 116011630919748) (lf 2023635) (lf 2023635)) (node (lf 141303956300021) (lf 7674647256766074994708) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 999903581552427150) (lf 918844280247222307) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 765686707202113544) (lf 1040479) (lf 1040479)) (node (lf 9445881521099197104318) (lf 7231970443788607258660) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1071946878650482724) (lf 1204359)) (node (lf 1351717) (lf 1116971880478375952) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 17046683744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1098953083654176776) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325701) (lf 3522869) (lf 8781587021274110623786) (lf 92919001325701)) (node (lf 59927477723179) (lf 10201333784) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388872717) (lf 1153044109683851278) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 765688906225369100) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 113810124955787) (lf 3228003) (lf 1071960072790016060) (lf 113810124955787)) (node (lf 31339638579221) (lf 94568603549726) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858284177) (lf 950362887414054962) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905641320661) (lf 9445480641351349747726) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546515) (lf 13087473688) (lf 10671546515) (lf 10671546515)) (node (lf 66524279119897) (lf 12080021550) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368537) (lf 1153055659991761012) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 9445669795834234535956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 882796790993584166) (lf 4630618117)) (node (lf 1368103) (lf 9664053264) (lf 1368103) (lf 1368103)) (node (lf 6912811079) (lf 950357387037261832) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 936823496263729160) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3350935) (lf 1153019369732112434) (lf 2885804043)) (node (lf 130303739125901) (lf 927833887449874460) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 1004396186398179364) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324271) (lf 855760899175546892) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361882121) (lf 3162479) (lf 1062957271447568452) (lf 44531361882121)) (node (lf 64325524299797) (lf 11274666024) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 14160822328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150688575524852891828) (lf 8781532962685419290638) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 972861642219094152) (lf 11544059948) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845873323) (lf 100067638165556) (lf 16845873323) (lf 16845873323)) (node (lf 1827027) (lf 7231763262812585050120) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 6936741473815424745508) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 936839988938145830) (lf 1006706695)) (node (lf 22542605918217) (lf 9298077826646756917264) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 950350790235832332) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 8707502790911056789516) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888517) (lf 3490125) (lf 9445831941913494585394) (lf 24740957888517)) (node (lf 61026049810447) (lf 12080021532) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 122606553202724) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248936145) (lf 8707718963693170966540) (lf 17248936145) (lf 17248936145))) (node (node (lf 1812127763) (lf 3473785) (lf 9445831973799331790956) (lf 1812127763)) (node (lf 1098981675319459988) (lf 7527172394363048755240) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 729111) (lf 1098994320172548156) (lf 729111) (lf 729111)) (node (lf 9372063017957968363702) (lf 9445471637450629873684) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 85837127663780156267462668) (lf 14228414548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 12214599734) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241820749) (lf 7010501413119470108680) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 9002812838871671652388) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852274697) (lf 3244331) (lf 1062942977796014122) (lf 40133852274697)) (node (lf 25841543503883) (lf 756688306724732952) (lf 25841543503883) (lf 25841543503883)) (node (lf 972888033719779464) (lf 1062965519932293132) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960235) (lf 6936714439023520940044) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401546) (lf 3359063) (lf 1153051255569743928) (lf 918828891648401546)) (node (lf 63225610002451) (lf 918844280247222300) (lf 63225610002451) (lf 63225610002451)) (node (lf 44535523155985) (lf 1153044111294464038) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 3539327) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 7527091331768779194412) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 116012436226128) (lf 1826967) (lf 1826967)) (node (lf 1153058410315284696) (lf 846758097833099284) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6509813789) (lf 138551552344160) (lf 6509813789) (lf 6509813789)) (node (lf 69823216607263) (lf 116561923440716) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826975) (lf 7674611221371986198536) (lf 1826975) (lf 1826975)) (node (lf 70927023841401) (lf 8781496945983028166692) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 90119) (lf 141304359002361) (lf 8707718976887310499876) (lf 90119)) (node (lf 6509797401) (lf 684626314640162832) (lf 6509797401) (lf 6509797401)) (node (lf 140200551833759) (lf 116562057658446) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 801715504221143048) (lf 843877) (lf 843877))) (node (node (lf 79791760605864921497911300) (lf 3457325) (lf 7674692304856976687146) (lf 79791760605864921497911300)) (node (lf 10994736873683535806474) (lf 98966247473176) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99740291179273090748661770) (lf 950349690858405902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 8707601870102859120652) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 3391835) (lf 9445588753031174275132) (lf 25840603766799)) (node (lf 12282405043) (lf 1135019264605519900) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 950363986388828202) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867093) (lf 6272631653468280750094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087250813074) (lf 711647910458277904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220161174) (lf 11543511084) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 129757338239080) (lf 6510288981) (lf 6510288981)) (node (lf 8523833459) (lf 1098959680723943444) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1597579) (lf 3211529) (lf 9445795905419894161444) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 9150296708473952649232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 1135020364117311566) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 846751503716155400) (lf 1990891) (lf 1990891))) (node (node (lf 110512261243017) (lf 3522871) (lf 8781713122063677227050) (lf 110512261243017)) (node (lf 59927477723149) (lf 900803494800850968) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827885064449117683724) (lf 116008409301012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 8707628891700623392780) (lf 16980484325) (lf 16980484325))) (node (node (lf 927828394321764490) (lf 3211625) (lf 9445795918614033694780) (lf 927828394321764490)) (node (lf 29140480991253) (lf 112160789856286) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 1062965522482430002) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 9002812826777043746830) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1253401) (lf 1597468) (lf 1253401) (lf 1253401)) (node (lf 94300641405253634983526424) (lf 14227767342) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1007709) (lf 7231754255613330292744) (lf 1007709) (lf 1007709)) (node (lf 68727329366077) (lf 6272640672762163413028) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 1098969576328593446) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 109960827043856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893165191) (lf 950367282642059272) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 1062924286098735112) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403045515) (lf 3293509) (lf 9445579740334361378866) (lf 10403045515)) (node (lf 15906349229) (lf 918828887084204060) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629901) (lf 122606552809508) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503516619794991923246) (lf 1098955282677432332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731956877) (lf 3342703) (lf 1062963868517335120) (lf 9731956877)) (node (lf 99517816152213) (lf 98967321215016) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 134154579509304) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 1062927584633618446) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404098780955983101962) (lf 109964249595950) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16845889707) (lf 12080382004) (lf 16845889707) (lf 16845889707)) (node (lf 2056403) (lf 6272559592575707807752) (lf 2056403) (lf 2056403)) (node (lf 141304224522429) (lf 8781415881189735350308) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 1153012772662738982) (lf 11208302727)) (node (lf 31338833158153) (lf 810731499300290584) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485861384) (lf 846753701330124812) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 6567707499954620760076) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017453136196747268) (lf 3539279) (lf 1062952873400696888) (lf 81000834017453136196747268)) (node (lf 11142112669538808283150) (lf 900819985864507420) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 113813078204559) (lf 1099000915631702052) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941713) (lf 9445615748240659480588) (lf 1941713) (lf 1941713))) (node (node (lf 46732801122323) (lf 3391869) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772698647) (lf 9150503887250951602216) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038938879508502) (lf 1153044112770859068) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926621024313) (lf 6567806583544469602324) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 86441664369572064459407374) (lf 1597536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205656064065564) (lf 9298059833138968330294) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 8389369885) (lf 9445471630853560107016) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186097745982) (lf 936838887815708708) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304291885304) (lf 9445615761434799013924) (lf 77978150488493595035746308)) (node (lf 319523) (lf 756683904920027152) (lf 319523) (lf 319523)) (node (lf 614467) (lf 139651802185806) (lf 614467) (lf 614467)) (node (lf 942187) (lf 9002812823478508863496) (lf 942187) (lf 942187))) (node (node (lf 84122371432583) (lf 3522863) (lf 9445579735936314867754) (lf 84122371432583)) (node (lf 15771984011) (lf 100065759117336) (lf 15771984011) (lf 15771984011)) (node (lf 15772278987) (lf 122605076414478) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 747674507715854348) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863667727) (lf 3440993) (lf 8781532987974186729532) (lf 43433863667727)) (node (lf 16308936883) (lf 138546787385372) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632502292496) (lf 1062965521945559082) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 66528305913909) (lf 738668411193950222) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 9664225296) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 7527172396562072010796) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 1099008066416705644) (lf 6510288969) (lf 6510288969)) (node (lf 16980599019) (lf 846758100785922068) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3326217) (lf 6936741474914936373286) (lf 1089541)) (node (lf 125906229469349) (lf 7527028265980833103888) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167502018) (lf 1004379691844468744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 9445579717244617195528) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793297612932) (lf 3326265) (lf 9445831937515448074282) (lf 7379454317793297612932)) (node (lf 12684992683) (lf 10603446300) (lf 12684992683) (lf 12684992683)) (node (lf 114912724082829) (lf 116008409694228) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 801717703244398604) (lf 16980484269) (lf 16980484269))) (node (node (lf 9346855575561) (lf 3342697) (lf 882809987549134910) (lf 9346855575561)) (node (lf 33538930286613) (lf 136350046027806) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 1153037515030003762) (lf 1728707) (lf 1728707)) (node (lf 136905641074869) (lf 7231970431693979353102) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3825410057) (lf 13087014940) (lf 3825410057) (lf 3825410057)) (node (lf 12819341483) (lf 17046683694) (lf 12819341483) (lf 12819341483)) (node (lf 1007643) (lf 9445363544462503018504) (lf 1007643) (lf 1007643)) (node (lf 114852675792889672121417788) (lf 7674593222366639472676) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 7674692302657953431590) (lf 11074117765)) (node (lf 819747502366670982) (lf 9664462864) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120453701) (lf 122604674154504) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 9445804897225986129928) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3424585) (lf 9445669812326908952626) (lf 13624500363)) (node (lf 130304812884109) (lf 1144008871808172060) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 1004407181514620964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943823) (lf 7674692288364302270476) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 3228021) (lf 9445795929609149972560) (lf 9731940489)) (node (lf 134702859460773) (lf 112161460944936) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406084) (lf 1004407183125233724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 6567779561946705330196) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269907) (lf 13087719478) (lf 1269907) (lf 1269907)) (node (lf 1126004373065187498) (lf 9150485879449511854132) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056347) (lf 8707529810309797806088) (lf 2056347) (lf 2056347)) (node (lf 139104127525053) (lf 6936777502612443775012) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 801734195918815274) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 83569326391320) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119311039013061) (lf 950363984375562252) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 666609717644263436) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95117487743109) (lf 3293521) (lf 107759119401016) (lf 95117487743109)) (node (lf 1417385) (lf 13690830876) (lf 1417385) (lf 1417385)) (node (lf 8191291231262545068174) (lf 116009617260582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 9002947933666353479692) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 9298275998224501112872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023641) (lf 1153037515835310142) (lf 2023641) (lf 2023641)) (node (lf 113643491687329514818043960) (lf 9445498659048394145812) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 999886538786652302) (lf 16913031292) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 113263120072776) (lf 16980091053) (lf 16980091053)) (node (lf 138553297895628) (lf 747672311913824264) (lf 138553297895628) (lf 138553297895628)) (node (lf 140204310388927) (lf 1098968476816965668) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 9002947946860493013028) (lf 1335429)) (node (lf 1368227) (lf 900799095143366672) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 139652204838996) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 74773770469384) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111943) (lf 3277107) (lf 9445615764733333897258) (lf 110512261111943)) (node (lf 24741897609229) (lf 112160387203096) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1062965520066510862) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 8781397853597086302220) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 87420906365063) (lf 3539297) (lf 8781587031169715273788) (lf 87420906365063)) (node (lf 1482805) (lf 1144052852273938460) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1153037514493132842) (lf 14027448525) (lf 14027448525)) (node (lf 112434528969722038816768052) (lf 6936723447322287325198) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671562903) (lf 107212584632344) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136281) (lf 918828888426643500) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 1153052360651571310) (lf 8120901657) (lf 8120901657)) (node (lf 2089211) (lf 7674701299961603538964) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 9002812839971183280166) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 9297915697060171284496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 1004392885984198664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 8781505937789120135176) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3277117) (lf 97863514652722) (lf 1006739467)) (node (lf 95119232770189) (lf 11274616860) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 1153044110086504468) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 9002812825677532119052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 3260781) (lf 936856481612562500) (lf 44531361898505)) (node (lf 64325255864341) (lf 1116979577060327454) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 116011227922488) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 8781496933888400261134) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84122707067016) (lf 107212987695134) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685041819) (lf 136347495694382) (lf 12685041819) (lf 12685041819)) (node (lf 1810635) (lf 639585917635510280) (lf 1810635) (lf 1810635)) (node (lf 139105067245805) (lf 9445480653445977653284) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 9445579733737291612198) (lf 13221798021)) (node (lf 1035927981061849222) (lf 7527172381168909221904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 950340894631034892) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 6936615359831718608908) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 3391821) (lf 9003074055346641010738) (lf 24740957921293)) (node (lf 61026049810471) (lf 113254932529180) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523106831) (lf 950373881590972452) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712696983758) (lf 9002857861673805905932) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 936828446616682632) (lf 3408249) (lf 1099008059235991656) (lf 936828446616682632)) (node (lf 1098981675319574692) (lf 136350717116456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002017000365523092) (lf 1062965523153518652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 7674584206371291693076) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093878293) (lf 13691805772) (lf 4093878293) (lf 4093878293)) (node (lf 1126004372394033306) (lf 112162400469046) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510321741) (lf 6567779555349635563528) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513899808129212) (lf 801730900605157412) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122313) (lf 3457321) (lf 846770192461004842) (lf 1122313)) (node (lf 11342749833) (lf 6641584554839210524696) (lf 11342749833) (lf 11342749833)) (node (lf 972891882211819716) (lf 1004417075508805644) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449976939) (lf 6272631652368769122316) (lf 7449976939) (lf 7449976939))) (node (node (lf 774698310208405636) (lf 3473749) (lf 129749620686904) (lf 774698310208405636)) (node (lf 1466419) (lf 16643981340) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1062965521677123622) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 1098955282677825548) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 7527082324569524437036) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 1062965523690389572) (lf 1728663) (lf 1728663)) (node (lf 141303956283609) (lf 8707664924895688933396) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8191210140077751713934) (lf 954873085252239432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638307647519) (lf 138551887888456) (lf 34638307647519) (lf 34638307647519)) (node (lf 778271) (lf 6936741458422261956616) (lf 778271) (lf 778271)) (node (lf 9445881518900173848766) (lf 7674692301558441803812) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1098968476817358884) (lf 1335431)) (node (lf 29140078370853) (lf 1134986279256293392) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 138555109113976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1152996279987929096) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3359031) (lf 9445669807928862441514) (lf 110511187370117)) (node (lf 59926403964941) (lf 136349643374616) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 950349691261059092) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484331) (lf 6936741460621285212172) (lf 16980484331) (lf 16980484331))) (node (node (lf 113810124955783) (lf 3260771) (lf 1098981670956892220) (lf 113810124955783)) (node (lf 64325255864371) (lf 10603577374) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448465) (lf 950363986925699122) (lf 14027448465) (lf 14027448465)) (node (lf 136905641320629) (lf 765690005736996878) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 107212987154460) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 12214255662) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 5460866824533992112136) (lf 16711885001) (lf 16711885001)) (node (lf 70926889607229) (lf 1062930883168501780) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 936839987327336486) (lf 2483200005)) (node (lf 30239724216359) (lf 1116971880478523408) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893181639) (lf 116007603994632) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3547567) (lf 846774593460338738) (lf 9597722763)) (node (lf 12684992677) (lf 92365419511836) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323533) (lf 950357388916310052) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 882782497342423052) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 3211631) (lf 9003074065242245660740) (lf 5435957261)) (node (lf 64324987297813) (lf 927833887449923624) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237829) (lf 14966128696) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298262528114529304756) (lf 936826794798612494) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118757524684936) (lf 13087637548) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819259563) (lf 7527091336166825705524) (lf 12819259563) (lf 12819259563)) (node (lf 1827019) (lf 7674485120582419595272) (lf 1827019) (lf 1827019)) (node (lf 141304224719069) (lf 7010528450110397169700) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 8707800042780114944038) (lf 2617319431)) (node (lf 57727112241189) (lf 1116971880478933008) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 950352989259120652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 8781289767206029213708) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 3359055) (lf 855787287454646328) (lf 42334217805837)) (node (lf 34637770711055) (lf 98962489376796) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 1062965521542905892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2105583) (lf 9445588726642895208460) (lf 2105583) (lf 2105583))) (node (node (lf 10403094675) (lf 3506553) (lf 9445831974898843418734) (lf 10403094675)) (node (lf 1499191) (lf 7600959370658021179432) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 1099000917242314812) (lf 679959) (lf 679959)) (node (lf 2039929) (lf 747678905762365460) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 136351656640566) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369941) (lf 7231862342004387381256) (lf 8389369941) (lf 8389369941)) (node (lf 70927023825007) (lf 9445534696641506197540) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 40134926016521) (lf 3260715) (lf 1098971775351849002) (lf 40134926016521)) (node (lf 58827026571307) (lf 9371702677753190219800) (lf 58827026571307) (lf 58827026571307)) (node (lf 972891882211819656) (lf 1062972117002059788) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846266603) (lf 7010501415318493364236) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891447050372) (lf 3408215) (lf 1153055653616320568) (lf 918828891447050372)) (node (lf 11289650596080848748562) (lf 109957605818396) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 53331750412361) (lf 950357389318963242) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867123) (lf 9445795892225754628108) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117110136316053) (lf 3277185) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 109962706092076) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 1062965524495695952) (lf 2023623) (lf 2023623)) (node (lf 136905708437720) (lf 882786895388934164) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080579601) (lf 684626310076760080) (lf 2080579601) (lf 2080579601)) (node (lf 1432213954964668446) (lf 13690994764) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 6510321745) (lf 765686710423339016) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841377) (lf 9002857874867945439268) (lf 70927023841377) (lf 70927023841377)))))))
set_option maxRecDepth 524288 in
private def p42085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39048db82150d060a440648dbf05c62dca004cded001238f45bc8e0b1c2a0d9471983ad1c4a210c3d387a3238e38fa421ce150eca18d41318657108619aa8f0c41100ae194421951df8a6a14dc71c88b38822015c3288434908746dc70a87650c6a0d947198b791c16134c6e68215124e205c4598933129a1c6438a85350a6e183c71c841100ae194421b823b092e0d0c71288431c7e1a7414e83bf1bf9210e71284c51b52076c1f340099bda002471e86571c2a1d9431a82590cd624ac40e88ad074500262698dcd236e38548d98e390c82010429b8e3d0eca195c1318bbf1c2a098c32b820f1b9a1204004866b124e205c42191dda2da05ca8eccda91b9a076c8ec8e38a3b7258443c51d99c7e133425082a7158d2de610784d31b9a46dc70a815b0dde0d8c18188911026252c5bc91b31c72190429b871723af1d9471e4b799c2a0d8c10786ef09a637340ad83031122204c45482591c7a1d948b683a689a746dc10a805309a638fc325823704760c5c1a6834706a638f47128e0b1c8618d45bc91d58f46471e3728e4496fb21b44b1889289a7014c8db8e15042a134c18b834d068e0d4c7128e0b1c861e9c10986ef0c762de411b86151c7a1d9438a894b102621ac4488b7d1bda0c045ccc35f04a12df6109826306c62df25bcc6ef04262e6470a44d389a636a402991b71c2a085411d82330c3218c432782711c7a390c6f68b791bfa471c18f8e0b02c245940c5818323a7066c2ce81bea38f390c3b28259238e03dc0a38dbf05aa2e728e3c657017e36fc5e8c855177f21ac40989250cd52de68db821522d2134c6d48b3b81860a42269c69100a646dc10a80d316f237f459d823b0466134c8d186510c9e09c41538e39099a389425083b51c86385471e876517a237b47058363238e2efa59dcb791bfa014c8db8e15062e0d341a383531c4a382c72182a70f4e084c377863b167646cc5ccc25904e237b471e83630eca1c544a5881310d622445bec48100120c0a59dce431c16034c34891b71c2a085471c84cd09422cec11b82711bda38f41b1876516fa2e648e3c751071247162b8877e967746dc70a82150c2a185c1178e3d1676098c6f691bd84a646ee00d829096f302ec14f84d3238a0d3471244d381a61a4402991b71c2a085411d82330c32194432782711c7a38e472184a10eca2de471284cd16ee2e6418f8e0b22ca1d441d6877f0ae20e2a266c4d30b6e13325bcc6910f4e0cc45bc8b770bda134a8dbc21505260b0c15f82c1055a38fc7128da91bfa19e405d91bd236e38e432891c7047209641388ded1c2a38f432b91bb1b9a474c0c58633082214d42a68e430f4e0cc43b28719129a253c40b881b124e24d4337869d089a125c21951d3842205640b08e0b06c60a1c43e89530632225417f51d1891a133a8e7c5a108fd46ee70a84111b523894149816503b600e419791bb092e10cc21b859908fe16048c7916d14cd46ee05d8679042246ea8e3d1b71c7219441618e3f057e38941608da9055a37f48de80bb0cf20a4c18b91c51b9a05d470583491c8618ec72187a71b9a00e40ed80bb0cf20a4c62491c7239b1a748e5c0e7239324e441bc909106d471e0ed8411092e10cc21b85990aa617ac57c41758072076c20880bb0422056c1438879102620c442080e702ea125c29a8436a38b0c5c33c821106a6390c3d3828710f2204c45883e4a38700f420583470692373472181db0a6e039c20f91c1906a46fe4a988c4a36f0b046d482c31c7e128431e82ad1bfa19e414991b7102624c434d51b79c7e36a405d8679042246da8dec0bb0cf20844149802f00ae014c71c8dcd0942076c8ddc0e7106246e640991b790f20a1a8dac0531b9a013c6d4802f0026102c10a86170c62192c3278e3f1c86128429b841f1182204c43c82911bfa084433c80bb053e0a1a8d9c21500ae194411b51b1817a36fc05d8da9028e02d48d7c2c1235b013c07b51ab926a46a64a98862a34b18fc01f8228a34746946e691a31c29469e1da8e24a3470cbc18e91a2a34b014c11d864f1c2a390c198831f234738948d0c3b51c15247640d891d0c25467e6df8e4101921a24148519d8d3621e44b0893090ab084403082d5048504a64b98854824f049c00d8128a3370e541cf8a8e9c6f017c32b82429c07033c2e84df99bf2387c3b08e1c9bf31d9c3b28e509b77032c2e84db59b7636d46e182d91c0536d617282db1b6936ee6fc8dbb05ba38da8ccc95d11a3252446851838bf2460a638c0c3056203da637cc6f18e216128cbc68b052146561ea91938f361e643175191839600b2240c657048911ee240856d08f51a1e208854d0c9a10da342c6870d0a17428c7c5a1037946362d081be8ce72434338c96911e5181e33986070ce1462e47a895b109d462624284a49047208c472518782fe06f28c2c5f9087e122428a84eea30710fc27951818f2e1fd28bfc7910fb145f624484c8a2f7168c0df48eb8eb618ba0e0c68d0ba106de0e08571036d0f3e461896311d50f361e785cf079945e633c86988d67195433d86c68d4b1a94359862ea2ef07340f851758afe15bc053847ca2e72cbc60c820314a145c65978c1904022a7a8b7ca9f17be0e3c5e4516d9b9a06ac70a516b818203142e851698c56185c029823aa2cf084416d8282a2cb058418a5163841a08928b0c04d01f1) (q (ReplayFast.packedGroup 6 0x83431f803b1c2a0cb411488671212231c4318953116a0f941f187a703b6390c6e6834b02c2060c0c380552411482e0648290848f21ac43c8246a41338e429a92078816128420f51a7809a03fc8d383f2a40b17448b584b301fd480e8ed885ea403242446348438012378414b82a1108547fe3218e42a3fb248c42f51fb896a131c2e851f9888211fa8fbc25f1bd9476633c80bb23b2476c14251f582c247ce0268182848f0b4c14182810c16001c12351f1888600b28f7c0bb01cd47b62058537083947ae7208e3322cf19ec8b351e9801237840178043007e38e46e6854d02c2062a21bc647001237840178043007e00ec71c8dcd1b5210442a68436a3cf0834321833b0445479633b8698a3c721e443582830502182c0038242a3bf16642c251d9a3b238f28eec0550a9a062a8ecc85f0012378401d863922c609a470a425580e609523c1c0550d0d1dee3bd856f0f0524a64a98928a3af07440e7802ca3ab084443588790486001c142483392c620ca8e1c87d10362152408c811001d46f603682910c3e095a8dbc1cf07a10c0610783630601205640a800ea36b07b4090468b8d1617428d8c9531269469e3e787bb22d5468e2088437898a10da8d0c21500a60d3411d519f898212c42e8489192c222423edc5cb099d1f4e3e985b90fb52e660ec83e296ef104421b495180e616124a6c94312a1252e10a804f059608ca49dc06d04a52086410893a9247258443544d39c4a134c6e6486f842a015c32882389037206c43748938c262084491465d882601bc275865d0895210e8d38dfc908319e414148138cfe1a042e84719889200b2269c32f1c290e9610a864f0dea08ec00a8314801308548db8e1509a637340048317063a468c1978337074a382c6fe8e251c86096413886f50422193c6f68e3d0476195c00a804f062a36a41d6835f1c66225c1208b770e2f21b41a1c96310f500268db8009102e37f413883431c66085438b82370022094c32f8e410cf6093c1ba8e0b009e36a405d835f0e320e948d98e3909a637344098b7d069e2254712881b053621f4143434380121c64138834307491c5e00482710c2a0854128835f09a637343278e43236e002413891b308f6477c70a8e3d0eca18c438c83a5068638cc1ba8716902f09c410a83e7046e185430b91bc8e3309c41d291b7042a08441098dfd1c160f9c11b8615060e09421f3c0110026094c30f8290874b46dc8d98e39042a08d48da82328687134c6e691b7001209c48d98e391086390c29b86411c2a08541f3804f046e192c71e8e3f0eca21041d28e2506861c5e70586ef16fa1c5c448896112950e966e685370c8238543d38719129a205c455916d0749210630a800904e208545cc43e789a646dc00482712366385410a83e706be0d8470583431c4a476432582370022093a1f3cda909a637348db800904e246cc71c88431c8614dc3208e1510260d0c71291d903b647541f388b51036253c8eb87189027373472185370082382c0ad8b7d1122204c42091dc9087002413884d31b9a46dc70a82150c9e08dc11a8013009e0d241a78da91c1638940ed815b06c20bfc448881311620f8c153829b1c7e37f4240c683052100262698dcd236e385410a8ded041e0024721864f108638cc1b284811c4a0d3c11a823b04b2013c71e8da90cae225c120886d102e21ec4498b771bfa46845bec15b05fd2dde05d8289158719ec33c8e410db638fa44bc2d3233e37f2240d1b71bda210c5bb8dfd09a637348d88da903b62b0c6f691b71c2a210c71983650012390c327820f09a6373410a8013019208dc11d8dbf04b20d240308e3d1c1612040ad8b7c903b207444b4ac3842a38cc8cf82910d0638fc1538ac2a33f0b8416f919ea36337b48db8e15108638cc1b280091c86193c10784d31b9a085402780c3046e08ec12c83491c7a382c32b815b05fe224c40b886d04820b8414886891c812dde8db8e15108638cc6f683650012390c327820f09a6373410a82d316ee36a40278237047609641a48e3d1c16195c0ad824116fb2df417f4b7783b602ec14d83e30502476c45848438012390c6f6820f09a637348db8e15108638fc8f18e2523ca37f414e91b1005e013c02b8da91c7213340ed80bb0c7a12845bb91c301ce382c418815b06c6204c44882fea3630024721884323c6389471f91e51bfa0a7433c864f1bda083c2698dcd236e385410a823b0692382c0ad836305fe225440d887d23620a1a8f2c0091c86210c8f18e250c9e37b410784d31b9a46dc70a821523ca08dc11d8259069238f4705815b06c6479c05a80c9018636fc6d48061007212044368817102a224c00786110605479e6e68e0b02b6195c1078c4918960a44314868d0d120f1472082ff1126205c436824109020b8c02d8dbf005a058c2c081ed09da04aa8f2ce3f009e015c6d48e39099a12841538b80a3c738fc32791b7042a0d3c11d804f00ae36a471c84cd09422ddc14f83af1bf9210e0048e43236e210c712834f238f1f2c1f94843908637b42698dcd236e385410a86e50db638f47228e4104c61d9c8e38dfd0d060a4406480c31b7e36a40ed82e315a5471e0048e430c9e37b410784d31b9a46dc70a8215053636a4027823b0692382c0ad836305fe0e8c5bcc89112c222a2421cded236e1b6c72088431bfa0b5c5b948438db6) (ReplayFast.packedGroup 6 0x60c01180fea49314c43c986faa48f17ec3cb84050ff1491629685e90aa5490e2968552a48310842a749138a5a153a059c915122502c60588011016548fe38f872d0c5d48f618383d0a4771b34368862ea473168c0dd52378b46479a91ac1cb022607ba453c8bf114d47ae2cf878091e747ac4795233833200b2918c90b245f25cc4b8522d8f2248ae2f686ad0fad48a63a881a3060e0e1a913c1cd0bfa45dc1e8819d03460c52912c5f50e920fec3f25223887e11fa910c96912cd487e4b5920f0a7923d647a87ad12b625aa90ec467243723cc90bc9691199483e4ad88f4a41310040d19176a3ff259c8f5c96912e9211e4798969108d47a60cb81baa3cf066c0dd51e38e361c94317485d922a2172426c96910994766489891512bd47560cd8759070d46ee3c287aca34f065c8bb516d8e9a390e397859b0ef9089602182249c7317a4210855090d7021c4358961104937b633186610b093736119834d036d312e3cb8ac38eb21fca44bc6350ec219aa12ac2170cc6095243cc62b0c3e019c1294863809a03fa421c04d22d603da21bc89110bd0f0e09880e28773051c07b42cf859e469a123c3650cb24822080ce15001237840808247065a4762123c0091bc2091c6d4803b23aa040410683bf108637f411080bb10be258443c8ac3050d0a063b3866a848f475408082471c2a00246f0820d077e0eb46fe8e25065a0a5421b885f10c625844a98879126a0a0471f863f0cf20a1c05a80bd1b7e0ee41d1c4970d350a0608083bf1bfa00246f083ad1c4a0a5470a832d23aa10dc42f896110f20f041e18247041a312462591fb07460a0405a80bd077236fa1d1cc4b189204041e183c123f60efc6fe83ad048e086c1d1801b017e36fc16e82d51c8237b432f837504ad0e8e0048de11c4a0a541d143b9828e03ec026916d036e2a021d1c0ff009a37348b681b703ae2992080c247043600246f083a3108636a41dc81011c490ee644b83a3108636a47198247001237846248c4b076a0ee41db8dfd05320b6471f8dbf23f6051c07e48978746210c6d48e33048e00246f08c491896225c71283b507720edc6fe82991c7e47ec07e814703e636fc59dc1e5163d225e1d188431b52091c10d80091bc2040615182951c7e37f43418b3a81fb03f4009810090f7069c1d546878b4606f21d1c3a3048e38540048de110f62ce21d1ce33048e385410d80091bc208346248c4b04b20e8c6fe91bb1bda0d9444b91e312c2217c5bd830723ce0ccc19a832d1b9a390c71291e907720edc11286450c7e38e471f8055233e1a1a8f3c0091bc2083411182210c8647a472151bb801237841d18dfd1c66091c70a8c4b23760c1c1bd837d16ea2dcc19a832d1c8638941dc91e70fe62e341fe91771639479e3e083f2a37738cc10d91bb04ae197c72082db16e546ee719806d1b7e0b645b943a39c66091c70a821b0012378462583b5079638941968b75060e2dec1b28ded16e60fe45c691b91c821fe41728661074546e632f86892376095a1d1cdbf00da095a123ce15001237841068293048e0abc16382c51bfa38fc6d4863f0cf200ec05d8e3d04d246e2123c2931c4a091c6fe82b31c7e0ac46d48e1500123784106832d0c7e00ec114886312a622d45cc42478526389470a80091bc20cb41d18ded04b610dc43089631156091c0d391e705ae39048f586df1c8947ae0048de1065a0eac3b38e3ca3cf00246f0820d1c2a096c1498e25065a10dc42f896123c50e8e70a80091bc23894177887b1c2a00246f0832d048e069c149843710be21844b0896310f222ac1d1821b0012378410691eb04a201b432f8dbf1c8202f433d82dd0511231e33d82dd017a0a121d1ce1500123784196835f0741091e1238ded074601b48ea88c71bfa0a4c8f38e2505de47ae8ea8e1500123784196843710be258443c821b04a6093c32f837523d5479e4638dfd058a36a405d80091bc200ec1638e3f0cf218fc149820d237346e411243a3848e37b44638dfd1b7e0e8c16c82dd1c66390432f82ef242147661d68e248747231c6fe80bd052638540048de1041a0e8c712832d23aa10dc42f896110f20a0221bc0091bc2083421b51d59c2a00246f0887b84d238f21d1c8c710f637f2123c8c71bfa38541d180091bc2096c149820d1c660b4c1b2887b1c4a0cb4123896110be10de11191e7044218fc72184371c7d21ee14980091bc2083416382c51c7e47646d443a39c2a00246f0825b118e37f48ff887b1c821b7c1d68e45052638540048de11c4a0cb41d18e3c90f738540048de104b60a4c106867b05ae19648ea824112c221b442f896310f60a1400180bb241e36a419682c51c4947fe90b91ff0dbe39028ffce150012378412d88c71bfa0a4c33d82d723aa258442f8a851c2a00246f0820d071e45b41118b9d069647fa90cc06b0b09485e722835f1c2a00246f0825b0526086c90b838f22da0eb471292191c861bd41a59164a433479c3d1886507ca22de4a188b6a42f38540048de104b629e41768a05153a48561048a6a9403280453e820914c50e8e10686390ece088c1d1886112c622aa909c0bd05aa0a128eac2d70cb24752908c21b06ea09428dcd1b910bd483e14980091bc2083411486391c7948362cf877e918f0a4c15782b30562389471f88c71b514826106825b05c20902463c0091bc2))) (q (ReplayFast.packedGroup 6 0x404705431584360c528b2c21b22c94bce0cd917a83eb17f40fa41ef8bfa07ba0f8c5fd03e11fce2fd87f28fef17ec3fb529588024a5295bc78b256d49263a99248902f0ab440b52f1832a06e2977d23f0ef507de2fe81f6a5db11042c252eb887e147423f52e98912133a973c59f101a1de2972d235005907ce2fe81f2a4eb49d43b652e3808a02a22a7c52d0e62153a970c7310e4248ea96ac69f24e12dce2c181ba950317e421f858494771fec3c287ad0dfa1dfa4dfc337067e3f824decb8716e62dec2cd89bd137e081c10481fd150228ec58e8197246a49560dd81bf02f249f291ac5fd2469487e20b8478a42f10040d18386a363105c34884cc97071c4c5c14b7b96f6485c5c348c5a362231290bc207041207f45408a3b163a469e0518b85832e46325bdcb7b1709237648a88dc970714ac2f383df17052e2e47c896e96ff10ec8c48461242e235a5bdcb87040e2a045c38b7f05d62e2c96a8b7a971b066c0de4b7b8b12179c10481fd14762dec58e4b838f5a05bc90f4b7b832e17f42f892b3234e07349048b8d07ea07bc5bd878502361d2492a8b82a5bf1d343c052d597161ffc96a8b8ca57f486c22f4b7396e64afa96ec113022e00b25b9cb73170d4b6e29380a303724b662c0847e96e74b545b952d7872a1d1c3b652d583fa4acc58e4b73a57e2dcc5c352d38e8a1ff43c285e707be1c244b387ac96e70bac4078b7317192e260bf928a96e72e241758b8b0ffa26f459c820903fa28ec58e85fd039a065c90481ef16e62dec08b823f072a093c82452b589fe4ad2968c78f0f1a18ba967c5bb0b9e1f62467c95b119d4b3631791e30e961de2965c6a725954a1e394928690a722fc42952cb8d3e18ba964c197014606e2963c4f9172d4b163918733247525c64b985f512e21f9244ac95311294b0e3a88780a5831ca43bd52bfa5422e1a95ec3950e8e1dc295dc5210dd5498e2ce9262958717f42038ac2a57303c4016453b8a5614ea95ac43b08c938e62cd8e38a55b08541ab52a7900e1d343be5287901a4ab2836c35720da0d6240fc00f1212207a8eac40323a9498e39a92628aa714b42f58552a4af46cc23d524f83a212342e84c4b8bf6312a920c26d1bcd0bae5c381fd05d541b60298236a0c310fc92750478b0206e247cc91511f120fe45f883e91bf25cc46f4fb58f220fb491e4f63808a03da240c2190901157e1fc92aa85d72c742af82ea9c7314b492b4dcd8a56162c0b7870f0bc214f2677c52d24812e062968e388abf2e1c95a9209170e157c94e92a096eb15c42c1877c91c717b435687d08cfb1d3c3bc455f87da07341d692a116722dec5b9823f07ea2e343a481970abe17c42fe820903de28ec081811b254e2e0a2afc3f519de157c5c446018bda1f422afc19716f626f42fe820903de28ec08d8117049e2dcc5c68b830d82040c2d18b39047e2dd41c687490bb617c44de83d90c061804451837306de157c2b184e111be238c4b98949109623c44bc87eb0b5e411c33e906d20c20cac194814b1ec63ed40298dcc8cfb2dd4823880d137a1de42ba874f0dae185c342867d046a17b42f58b81170a05bc29d853d03ba12841948fb2a08f1bf43939287170933be5ba8b8d100233bc822c209147533be0cb8b3916f62dcc11f838d171a26f42fe81ef0236045c5c1824f0d8233bc8249033208a1f043e390470d0a0cac19486d71ebe3eac30a91a085d70bac95c8b1ca3ab0c1c8ea454f884e153a95cd2b5170d4ade2fd88070e9a1fca95ad2a1256710142fd91a685d70bac5c652ad8fa64ab43be52578e4e495a94ec5fd234d45de2fe9176a4c714b42f5926291cb065c2fe81ef037e06ec08988e485d74a7459c8b87163a0bac5c452ad8d4e1a7c92842eb839a17f43c88207041248245408a3b16f6168c0cb91a703de0fd4081811302362dcc5c1823f255a0bac27d8b812563203491552af8bda1f5a175c6c10e9217d445182eaa55b26f44df838d037e06ec5ba88e582ee49f2175c36f06e60bdc2b183d509c209ec47382eb111f22fc44748a38bea2294451891512b623944bb84df0b561faa94ecb8d253a2ce2955c23f06e54aa628d9182a54f1b043f492a585d24a8e4bc888b9292222a94ecb87163a4a74950c20715014a763c8819725394a7e35685ed0fb14a760e685fd10021d142fa8209241245dc0f78a3b16f60fd4081811b072a2dcc5c1823f0d821fa44bb897912b62524451888b06de0bac17b929b84f60f5294cc52d24c5259e3b68385870a259a94bd27f0ed94a562fe81a3039a07da949c5eb0fb14a4624485d0a51f1734268528d82f200b21c2c96912ad0e0e1c1858307094a2e0cd92898b3a06ea943c16f0a794a1629587070a79312e2018c4aa507139409352818146463293fc67112ad49f604c808f005948262fe9208a4f716840dd52798a56106429c52778f0a489244fc973113d49d69178954a4e710ec47ec97311fa159a938c7530eae18ba2a9c59d0aa549be4bc926d9292238a935c6ad0a4a133a934c7350bd61f52933c58b0bce14ac38387ad03ae14f2932c5fd080a45da931c17f0aa549861838358a4bf14c42e8525da2d600b292ac7e509fe495292dc51f09e549663a8877ca4af17ac2a95255a4621812929c95b114549463a7874b0c5d253e4a9894ea49f1b54276524d8f2a1e4c317524b809a) (q (ReplayFast.packedGroup 6 0x4b5491d93d18e661f4a9e7c6ad22f94f3636a874092e325c4485418d8bda1ab42644187831a00540c353cb8db61f4a9e4c59f08ed4f1e064802c890f247424349438192250a999d295060e0f3499983d0a78b1e145c1485b90b613829e1c0c305214f0628b84f0a5c7019c97153bf80962dda9dec4150ba14eee36a84eca773106488453b7a49a1fc27dac1cd1f694ed6027823a92032404900841aa7671e5c1e853b1919221a29d7d24312261f440be93ad8c9210ca3b7c74707221dba9d5c1cb023a07ba9d4c44b0b094c5e29c931709554e9e2ee9189262e14e29d2c539274749fc3b453a19092257a9cfc19324ee1d249cec56712ed3b0676083351d0549861f69260a737193421746f38de61ce29ccc6ad0d4e10ca9cbc0bf01ed4e561c8876ca7271e5c3fc52a18afe11fa822c077037d2e1e21f84ec96f7066c0df4b1da46a2582562c5ab095126f65c392a116f6167456289bd03fa2c740cb9045037d4e4604981990d0d4b5635392d4a71f12142d8538d8e961bea822c0a120894e2e2d18b7326fd4e262e684cea70f01449c2c64d08694e0e21d9206a6ff168c3c04b7b970e2b149bf8b7aa61f17542c3850508324c3a9c0c11900594dfe1799044a6fb10d432484cea6f720343bd537980da095a9bbc66725794dd63c883ed0fb145f628b917ca6e702840db5371900e1e2c9b7c74d0fe14db605081bea6d70c4c37d50478ada411a9b4c749260d4d9e3288b76a6cb160c0df5363a4da24429b0c197037d4d7e23f847b0afe1e0c973533b8b3217ac35685211702108499d535d880e07c29adc5cb0fb1487620c85dd243a14ea9acd2970a794d5e0288432a6534ca44bc5355817e03ea9a9c6710a794c7e28d931ea6a3172c268534f809602aa9a6c759080e1fe29a5c06301554d2620293478f2e1fca42dd26d10b54d1696885d0a68715943b653418afe1e0299fc04b008a133299ec5ad09494cee26484cd091a4ce602680f686171d5418586faa66f16ac3f153358c5e4cc624786cf09d9165e2cb9330a6671e6c8cb5331873a4b4a997c6770c6619b4996c69b2657246c4935329a4da137a993c7850e8a1f8a992c52b08fe11ec21c8417103219c429c53238046060a90dc6210e6d0c2690d8538833f067c18453218d120a4290fd21f0a7113a634284e909294c7e21f84ee8cfb19f496887d4a63b10ec26e531b809610c24b1c48b0ba106960d289628ce719cc29c5319a4de136a98bc8db11ed4c560d48e18a5f3175438792f8a627040c26f531189c249bc3f3530f8a7619c44868604a57f177420c92bf0a754c360af81eea617067401653098e8a4c1e3c287e4a60b07340f751bd8b3e46f423e43098612058a981c9090cd54c063268432a5ff49fc29c4741891213b239dc7410c321cea97ec48509b94bee31c9162a5f31814339853ca5432e1c9508ac4a5c306740b152db903e240292dc0570ca208ea92ac78b0fe1484e97087f0a40f121426d51e5860e0e0a8dec57f0efd46e602a8432a34b122427750618ea21dfa71bc43f08ed2df635d84f2937f011c025855092ff06944b9c0690b0925a6215891292c7067c0164175864605d24b0c59d24a9256e2d192de92b3168496d455f8e92157a4a9c33d137d252628d9060928f17e492d42258c8a08924a1c219237924f631991e49267083c909492f8c7a481a490c2192371247e1098b7c922b099471b4841842221021f3c21907cd22fe10691a48607084c181430584260c1217fc21305fd090e10782428483083c120428584220a12143c211050d0a0e108828285130844144441b8816106a20ec40b0839107e205841e844708341114229841a08a226ec5f309b914f6295853c8a7314ac29c46058be218123f2c5f50fc9079e2fb81e68fcf17d43f347e38bea1f8a3f5c5f50fd5138e2f984e289c317cc27044db8be6136a26fc5f309bd089e106822684430834110489d917e2272424c9151091214648a8850801f254c007482992a620a247fc96311fd20564b188149187258c461486192c6218248dc9631265236e4a488da910f2524443483d929220f243bc94910ed159e4ad85669233256c4ac489b92b6226a469c96911a5235e4b488d6910b25a444245b192e616c245ec8bd128d242645e892e919322f446441c79212071a477c90911dd20e64848838905b24244164907928625fa456c943115921164a1884492072584481481192c22042482c961127922ee4b088ba8c27247c30949039232184a480c9210c2523fe48d86128b6324142d848d3920e16c22b3c9010acd21264818566903323fc2b3448791a6121a0e3c849038d003e40c800ea5ef195c122c20f048933be2cc85e919dd4bd60cb81f08fd317d43f4454f8bd6153a964c5a32585482e2d092c8918f084446351978432482a49dc21712750e961a483a4a30308648cb4e0b8bf6460211dc215047508e610a8238885f10442174435882210d237dc5310df5058e2998162846b085411a4237842a08da119c2150465095e10b825684a7085c1294251842e0942127c217049d155e29685568aa314b42a845558a5a155224ac415092910c620884308867104421944ef8bf213ba225c41308950a4610c829089e317e427844ed8bf213b2279c5f909e513d62fc84f48ff317ec3fc47f18bf61fc23fac5fb0fe937860048de08203) (ReplayFast.packedGroup 6 0xacc2fe85fb081233e41788c54aa13531c69a82b118ca076409882f114295416156835499f354146754c559abe1e7412c857b04b6099c67c837506aa3154033804704a602a430a862126fe05fc39b4c5598aa3112a83c06704a5541666587a519c14f761278067189d3666033824e9b2b356c6cc87a31b29315662887a518a9357e9ee8d5f1ace1e846ac53dda7ba1e943d18d8e99f333cc67e87a519f1540e2e085b327fd5406097805d010553fe8fe94d6a9fb163c5f854bd8afa15aca5e94fb29fa2bd4100820314d64db450a54fd8afa15ac0fe81fb03f2293c9b68a9ca9f715f42fe856b155e2cb4103820914e64db451254f9a7f20382a7bc5c30b8215ec2fd857d0bfa0f441c48408a9eb094c010862ea9e707f458c54f1849a0e22a77cb2f29db07f460c54eb80be534aa74c77f101d539e13a806729cb197c12954e38bf217f40a48126a9c30b6405e8284a9bf082459654dd80be0912a6dc6550cd9536609680f8a9af018417194d2a98f17ec2fe94c708110036182800d112553560d78082a9a7196412154d1983a533e0fe8afa96bf2d845af84fb16b9533651281f91429532e2fc85fb29931a2432f86d6a98f170c2e0830707a9531612194c38cda53064848874a97f06ac53154bd8bfa52ee5aa8b19297307f455b54b78cbe24ea802c5f90bfa0324036812a9bbb0cbc1998ffe86df0dbc13482671c690dbe802826d1bb90db61b7856506d952d62cf85a3015d52ce1ab854d06a9470601e841b2382038aa58c03522c552be039806d09dd52b634182b3232d52ae31f94a7295346ac34d54258caa18e4a1294a78076458aa52c47123c1528e04394a1919220ba7b8d4a11ee20ce47e654a186460c847a847e78d821f9aa4fc43b09fe137285ac6f506293dd67ba8f811fce0c9c85a543f808a0514a1f4f75a93e3dd41998fd4a93f0c6c18e8f56a93b5274199831d1fb152767f583272171526e2cd85eb0e4e244aa4cc6d3088a13b2a4bc5e90912145c354842b09914c263fe9308a68b17b49a253178b124c5aa4ac6470ef1524e2c784ff0c09031e0af80c7005952462c7948f8bb21812a46ca9519de2a5a2acc97912f649b405984db0ab21812a45c59d013205f40dc43018dde0c027d8c2b7009e03fa6f7cdef1fd23ec41308de29bdf522c12d82671bdd522e70b825d208152262f585ed16ed3f467e881e51e11521e324864d0fa54afe28292bea90b005407c54838d124f0aa40c047015d51fea3f8ff7052e3b3aa3fc29b052a3a0aa34d0871d460a847e04ea79d4e51a474f82991cf951a614f94689d4f3b4c7fd829721153a1e743829b05423f12743cea7052a3a1a141c2d3050551f614f9114a8f7004c0118184a8f3004400e8184a8ef51dca3c909105363b72a3cc29d054e3a82a3bd10321060a7c7655475803e008493854558c96515411b54738c9608daa38c6330d2d51be75d87671db151b676c8297211d51ae3278234a8c71c3ca315469854a3ef2a33c04f0465519600b80f6a8c737340b788fb113a0d02a30c3291f4929d653a8770a0e309d40df4eb584ee08ca74dce9b20e20a6414b8eb4a0e33f6414f8e789d3741c47dc82a51d35517e011818aa8bb45aca1780f6a8b7516ca2e8fdd066e3d3aa2ec33506663de2a2dd0bb1ee20cfc7e650b7a16e42f486e876521a942dea2d90d30ec642daa2dc7670ec242eaa2cc64b0469515e026818aa8ab005c00c9270a8a7179406f81dca6f3197c9bc54518412299aa27c055005951362f586a70e621f42a25c7f50fee1d5c92654438b0206740d0944309dd51262eb8604a88f175c2828604a88b047ca21c11d00595106028943f817e03e2a1ec05300ae1542a16c7d7285a1f52a1dc59927ad50e62dc85bb07a550de6f68256a86b16040d084ef286712440164b818b322e02340c681092950c62cc847ea85f01340288550a6331b0421d848526321faa96ed41325b950b63c592d524254b7696e9191a82607d40f981a1232150ae93887f6a7c7013c9f15429817e0492a13c7a901b62b12a12c66d274f242443452bf883210ec2ea93a72312236446b88cf121a117c3b08604919b10ec95f845f119a508e46b942183aa4622a0fc5cb099150760e681f2a837148c23d5419888e046427754178c72458c8fe8242a82b189c39e53f5814a4fd252fc74514bd504e0e4819d03e150461928370a7634ec420d540f961e1ff458852e183924b82a06c8a510ba079a1c2c76d070a1ec2a05c5ed28131adc3eb54078cda021ca02c82d1259500e24284dea803037c7355313890a4c4a522c205040e29129ffc6af0fad4c2e0d0930aa7fb16bc0ee53a1a7421dc2939c5f324e54fee35787d290b7043c42d81e6a62f177420c9316a7f346a441a53f78d2a1eba9fac52708f54fce310873ca7e3014c9f7c64f04754fb69a988a0a7d701545bb53e98fd248c69188604a7cf177429e53e58baa14f252fc80114bd25c64b88604a7c7192c166823aa7c3046c0f74a5f8baa4d62513ca5f144d4f7e38785dd26b14f766c987a71b3949d620c853aa3b32e2c8dd4b378f0a49d43f24aa98eda29d68ec860494bf297c53a82031551297e10581ff166d289e5048a270402297a9edc3d123020f329ecc01305210af615e848092fb0a3431748a7914e25f29ebc43f0a3611fa9ead3bf08ed4f4e3f987f50ea6)))) (q (q (ReplayFast.packedGroup 6 0x55860e685fd0f2217b42e8555f832e06fc91a927caabb1214a4f555b93de200c4f555598a5e104c2d1874d0b09555e8738ebb09424382aaac7290fa5363e6c7955506620cec7f55555a1ce449419a8ffaaaa715bc1c44d8fa1f6409419691249a5334a467083291b1d55462bd85d091eb1c4c47a554f8b0e177c383880311eb23d429e554d92ea48848dd54f58a4653d2aa5c4110c5a186c2ce8551122605fc39c554983661612aa3d45b1f0e0c6c7ad554584ee08daaa1c5cf0fad550629394f4a8ff168423e5469a8fe51a24cad54103fa07ec4ca5541935e080c4c2553f83fa2612a9ec019004e03dc07f95218a4a0632a8cc21d1d4e0a8c7435513878a174298bc507262d543e3c887d6aa1317ec29784131b2b1d646ca54f78a2e06362088415031953d620884130146168423c54e98a3e4f72a65c9eb100227ca9dcc4f927714f7620a841327754f2635783f10fa5468e29380a8a0e3104420993c8a00b166c2a84e378b4614bc20987511b2b066c2c24d5f933a081c4d34d5583460e2a6a7c7290b464a9a69fc9d70832277a1e8c3830492092c8eb919307a1349608a849109dd33f6405936e99c7161c3024cd38a3638da3d8c54d08691eae3d585a70f6132760649320991f006c07b4c6580a219248d14c558a0e2fca5dcc20314090af62e185c1057a353a38fc5f90bfa0044009812a886f2ea45d7880117550af638f85c30b8215f42b5843701860af41e88bb92a1e0d2ca744bb98b6617043eb857d0ad6531c6928d5f069606ea21bc4370e3e08642e185c10afa15ac62a83d1061e3194a5686830522006c01386db0dca531c5dc9071049d2ee62bc857b0ad6199431786470d4e52546928d95177235c464e8cfd05be53d25dcc5f90bf62ee4a898c7f984231ee3608c0a98cb10dc4de857d0ad65464636471f886e15f42fe856b0e3e4f7440b8c65137a0bd4636814f037e34fc58c8b55040229e2632d3dd2996205c21b871f07ce40142be85fd0d060efc148801b0186094c30a89bd05ea0d5437394c7250205fc21a94bb18ca16fc2d984cb0bf2323c63d8cd919c6334c62d849d09b22fea63dc26918f531966328d3498f731ec1508d5498db54846368c5b054631fa9eec3bf29ed1c7e2fd85fd0e3e15f42b58275037e4f72a7dcd931ace0a8c67553dda7ba5424a7d553b81860af2688c21b04320f52682cd111a0a0a646ac4d11852a0a8c6884915841e2452a9cc30708114b8e0a792e2aa6f019c05455358afa15ac0dc55338c3e0a42a98d3a70cd554be00b80fea8e7013ca39552d8c2e08daa8fc04f046d31be66785790af615f42b5951f18dd319663282a1198d1c7e38f8408aa570a946c952bf81be165495f54e98b8215ec2fd85b30ad61f64a745529809208daa90d521054a0a846ac4d3f989e34fc6635527920a2492a92c867105a020a69fcc4104d634faa91c087105a219aa90cccb054e3382a8fc2a51ad554761018af4aa3715f42b581baa7bb17f4a7193dd165954661a3950eaa2f26d4a8ac1fd134d544e2fd88030ffa3072a88caf515ee200457d550f8376531ea63950da9c6542657a9505840229aaa71c1f903fa2a72a63c5fd297b2cb455793dd840e29ca6b6cb2b08322c926a2c679050910de1f584369a732ea40fe8b1e9a4b17f465ccc1b19372cc4645c1fd15f130e657c8bbb840e2a8238fc57b0afa0e2c1c483bf298d10de38f8293062e15ec2be8bbb1872531c1df8389299610dc6a282ad05660ac46638d4318ca18fc33b803b192a08a221bcc39298e0ab421b8c39298e2eec2be857b077e0e24a65821905160d7c38f94bd05260c5c1aa8cc119c60acc6708c8b0c4609346278cdd008e24f4016893102b2224417f4c8b84b2094c0338c4e886f2eec2be857b1872531c1df838904320a2c1af94bd04b20a4c18b821d04d20d5415982b1189e019c02382530c4600b46c38c7b1a4a056431f803b05fe10dc1144c3998aa2eee38f94bd05260c5c2e185c10bf617f42048c9b17760f4c15982b11a7253d41f29509116a46a461c8cc71a86319431f803b045130e661c8c8929c6401461b8261197130e612c825b04d2099c9ee8c8b29c630e269cc2591a6a332c12d826904ce4f746794bbb84b234e4667825b04d2099c5dd4c9b8b86170415683d2992b21a441086989927197c1284c8f991e32241348c94986301b4127471f8e3e52f412c85f90af615f42fe82f1024e324c6b68c990f4e326c64a8c8f04da09a41318c311912322c03382ad0692093ca6383869adb170c2e082b31a9f531c1e9471f8e3e54142e185c11a9e0f4a6b4cba5021228f26a7cd4f05260c5c2bc857b0afa15ac15682b30562333c6b58c6f0c7e1e9401d8d7104521ba436f88691ad235b4410849f2a1719dc34d55058e3e5414a84c5fd2a120ff41fc8c55164554262fd85fd166617e42fd810f181d541638f94f58bf617f462a8baf163e48f61fd8b9e99eb13643594bbba7ba33d25dcc5fb247a2ee44018bbaa47b1ffc3fe8bb698ab170c2e0923c8e5b2ea43ff8bae8e3f531c2fe85fb08120c1ca8495050bfa17ec20483070afa15ec1c494c704320a343ce94bd04b216fc2bc85b30ad60ab41ab82b30562315440782f10dd21cbc38f872d099e4faca7a8477049a33e4627cc4f04da099c66e4c4f989e09a461b4cf9808e02b262ad4c7297a) (q (ReplayFast.packedGroup 6 0x16749b68ab707361c24ae18aed113725640b2889b2c8d59eeb3f8954a9c70804b3d94e303fa1dcc5c4817f2ceb59d45aa8bdd0e8e5a044aa967ca4931fc4924923aad032f745aa967f913e2ea4955c19307ee4aaab3ed37712b22fcab3dc20115ea29ac57789a3134e16442ec859d171259cc572895512be48bc05992770c0a2bec28284fb15da2bc4051963ba5e258eab3cc6490c8e244ab3bc709272959d654e8bdd0ee60e545aa56738ee62e240bf8ab715ca4ddc4ac8aecace301340c24201840207e457a40a58afe15bc05251a58a324692b37c52708fd59b60fe8adcacd7199ca5c566984022a5ab33c1fd15d959960c981e6a52f14ac38485d90b2217dc94b564785e226f2ae1c39b2c8d4a5e3a3839103264e54554929712aa56a622788fca743066c0db8b732b8523ce98488f32ba949d621684ca91eb177c47a52198a461084265461380de48621b8c5dd0b1614ac0c987470bee199cad49377274225544ab843d113e48bc33883712ad249d43c48612acc7018c01656618b42148c23f565fa08e149c23c53778b2a4ddab2ec035044d561e0e79586a6fb4df4265565b813a59660bd81b6aa5b013c06182b72a5a0a42b2bc525099959560729653a3921a6a8d8d1b10f5559462448519099d593e31c8228ac9b16040df4a6594ca08ac531564b80da0482b24d42f01f1016621489bf285e50f402c538389f24e0aaeac5df2ba9591e333876aa8371084051941aac8b15cc2e85643884211eab20d1d70ba158f639d85cb0b721bcc215963cac7f172c2dc8cef08421bccb1ec64709914d0e2ec8aa98b222aa22aec55d268558ee29386d5230610fc08a811908f210a401656399896100c3ac86df272558de0b083d6ac6b13ec97e56278daa589ab19cb5107362f0a309c15b0c2558b620c962cac632f541ca8b4cac5f29041c88a42ac5b162c2ee8538abdf23c447b922f11b657bc3f2562b814e4f5ab14c75b25d950ce04a9432ac4f1d642019392ac4b19242175623a4fa06dab10c0a7231d587e0cd8bdcac3b1ccc391862ea74b162c9d2561b903620d2b0cc68d0929462627e9188ac2f464c2e85615a21212847675613856241da8f8c41323e128ce5198707146d58461ce83971779583e3248476ac1b20cc413560b8eb21fc247ac16d11e9582648a805f10d5581e38387acac0b0f54a9c83d2ac07112433246b58e621ad43ec56019012312aaffc51d23054ffe3c5880927fd0296052847eabfb49b447b55af8daa56baafdc04f2b6157e687583391fdd3dc67b88fe121620c9c7be55f78c4618b43ae9588abeb01fc283866724394d662c59358abe7004407d46dd89ea1b7427755f1817e57a2af7c5ab094957b62d080acabd709dcae655e980c60482af3cceb196e0c9c698536780ae4d9aaf2c66700fe3922af1d487085d57860298238abbf040c8c155dd80a656e2aedc22b06b9576605f8120a62b1bc439c86150eb912ae127825100e237b2253c4a70b4a12aa6e7cdcf2629575e2b78571071157562c59284aba715bc2b88386aba3018c05455cf8c2e189c39b55cd8c9e0b04a8f4dcf835606bc6e755b7856256daae5c64d00a22dda1bcc31b1eed0dde1bc83770b0957263ac87f6ab8f15ac2e855938dea564aae2c6470c92155a98ad3151f05570eaa9927cab83121427d86c10ab21fa2adfc6c10216500aadec44308fd56ee27d9448ab73192c11d55b7818603ea44dc3dd113656ca9c0c1152701226e10f896b11360d02adac28b07a556ce34a83dd0f5556c63278238ab5f147c27855ad888e13d2ad5c5f9087e477aad4c6670bba106497f55a78b22175c3878672aa9f06acaa755a5843e4002ad1c4410cc9568649f86c6ab3f1c1c339559da232427c14e914eab371b543c587f125aa1f5a254c69501b612a2accc43f1a494e563a39394ab2f09d4acac067015919ce28284190ce61812ac9c64f0e71564610f8ffaab1f17ec3cb8e0307a5509e91088d70bc61a54a1354158c2e5052ac6c9bf03712b162d38ac4ab171d1c3a28be29e473cd478882951e455626209852f0b094bc62ce817925e14bfe2c592feab0f0c34ac155858ad215dc0dc5583832a058aac0c5690aee06ea5b9c56f16e555fe0cc8074aafb516411a864f0fa1554e10d82170711487e0cd9553037d26b60318045015926ae4d589ad00590c26184845e83c31d1446f81e12aed1dce0bf93728c271c2c3808305103a184a046c58b0e1e4f7c3b6816512ae06e43388581243d022e045800101191dae3b5855b0ee555ee3f4926f28054bfe97f8772a6db066c9b648cb8bee121421d845f1196237c47e81e183c21372abcc5e308324a5aabbc5f5245e23f4abac5a92ad155ce2e681eeaae3177493a54ab854a52aa52fc59114bd13a62db84e8a5f3164497c521d8b1248724adc80b12b548f61fe923c86030c7c180556f833a07ba6eec3371bb955b640692c0aab317ecaac4ce38baa338a3d8c64d0f614b8e13a92e29f63030c7d84eb580923ad29aec1a326b93ed62008fb4929317ec4a44225841a0892497c03d125d4fc61a993f08a9f16642a7556b8f220fb49345249861e4922ab4c7450fc90f4627984f1088e50ca117c307045e08b41e855678eae1d4c926923b0fe9477e29691dea52f1c1c94b8538aacb13fc21d84daaac71744274c0cb09d1259e3a289672375) (ReplayFast.packedGroup 6 0x2346a8680a116aa199c04780770402498c60889e313ce066c468816502ee487493e84f709f23024248957891a3543410092631822177420c8c1d0e8a02845aa8667274a1bf4930485ba79a49f208cc46715ea070cb4d8c1d0e8a5434100926318222ffc2b2859502322f740c983fb2d422d549b981652ae223c422fc129245e55dc0f387e9087210ec08186bb128e302208cd69b08ce30743a2856517fe54341009263182210642ca844d16f606dc2b6816502ee05ecab8843111e223dc91788d1023258ec2ca866708be10ec604851f226d04664f189e709ee13e46048d25175200b41fe811916fa1fa2233c5652b3e5434100885b03fa16542eb85050c0a243c46780a100ee498c57984192bbe119a42dd50d0402498c0db81fd10b55a6ea8685652d365a7cb51d63b2d431d1c9bb83952cf55a7e8ea8bdcad3707f42b285952a1a0804931885b26e65a6c57785052892243c48c969da6ee2adab4dd1d515c9577e3338ab690b70594577930f15e51596a86820124c617dc2b2969d014616845bd885b183a2f741fd81931822162c05185a116f62f742939575975258eca06c3950abe5a6caba485b83fa577a2b2d5df2d3a543405185a116f608043c581c31012149c179969f268e1fc41fa86bb0daa15940fe8c0917ba2d545d48193072a043ca0692aa8acb15942b0874717ba2f5c5ec8b9f09f6216ab4fc5a125415a76b4095df84025434b4c858b2d3a2bec5778af515da028c2d0852715a62dec57281932bbe242ca2484fb27ae2bc2aefc3fd0e8a04a491787e92ad21aec36085af15e2577c0f3569d84025434b4c858b0a5617dc57691d5014616842938ae515a60bcc0c98747156e0e5495588a510925a6e21c847ead33498c57956978f16202491552c58f16202444d92c50fe105ae0b5853cad2b005c0148182ad2745ac07f56918f162024a269567aace1fcab47cba30a0a2e82b46c64916ed5a2eb458a7907362a1ab45c39d073e2d1ab44c0350c7e089ab43c05303155a1631f8222ad0701543d84ae988322ba2a82c5ed2a0955d63a288a524a621244bb9574a6cb15bc9b24937916e24dab3ec8bd10e9589e29985d0ab531544980924283c3165421d81e0ab0f17b407986b72ca1552e0298232aa0b1ab49ba54e3805a475c8b585d10196055a9e6c1772b0d01662d0817d00b14dae4308226a5271c849b55285843608641e65149a90e2dda645c735252524462f5873526ea1b8cab5489b90121e2c471476991a22442100c2011916306a100c76911365434100858b0bbe14ac29294e3229207f4a828bdd0e8e4f344aa88f126ee4a145aa816526e54f360c985f7245e23f493b843908764f3460e550584021da40fe858b2a0a2f1c5c187852d115416100876903fa5434aa589752a09552e338922123aa30743c29266a9c7226c29287692a1a08042c587070bbe17dc05185a1252e07f4b3e8bdca52f538ca865149ad021da644d950d15ea080429a875f2a962bb4ad4873b15ba4a5c57296730a4a162c38385df0bee4524b3a876912aa257c91780b32926078c57893092c4e2bea8a4c7430e8a2bec3cb84030ff21b5457884ff229156a638385df0bee56a457281930e8e59ccb3ac58b0a561da49d2895512be23f4059844f0c0956a62c587070bbe14ac2fb967323aa2bec3a28769274a25544af922f01664c2430281e32b5159ce33395b385e62adaaa5c89b0a4a543410080a32a96538c572554b8b42162c38385df0bee59f2100d50d0402506e608921983fa2bca100c89b0bee149490c941b2a96179cb408595040256cc5e38bdd0e120f7c1c892d303261d1c9ca8c1d12aa255c91087ad0b5223f421c843b279b4f3460455b383fa552a100d2192a9608043b9817f03fa59d2aa5c75f11361494a0d92190bd2552c2968af513462b942c885d90e8e2bb4b398add0e120e449ca8aa912aa13fc9178af12b6617e424486d50f2e1744ad7874103a2073c0378581291600b2b39cae50e8e1dccb398ab712aa0e5444f92ab15a5486644d859d17124db490c85e728365a0c2ca96852d0e2f1c5aa83df0736259cb44d63918395a1e0fe9218ad0b1c240fe8bc6ad074864b40c1fd17e548660cd948b0b3a4db45c4889b0a4a1d7c2f4954b0a5a2bd44d18add156e1764384921915da570c4af80b329262bc4b1fc5f90912525ca4c91930ba250648eb52198b3a17a42968b810842028cb1f817908f215e48f8916b091a4862ad9cae524ee2beaabccd25293215fc12983070711538e0cd92809137226ca718c110b161c1c57a85e717fe080454e85f72b662f740c987472af2149c05185a1264955e63a38c110b162ffc5f99579072a58eaad9c201153a066cad9928117e556ce2c5870715ea179c1008a9d083214e4478920f245e25aca8295b3178d54168ea8c1d26120ff45d454e391365434a82959f03fa17642c885f715e6538c57287070a4e028c2d0967d83261d1c9925505aa1a226ca82959f83fa2bbaa82c19b250207f4a71c5d90b222bccacf8aec9137538ca828bc70e12080454e8bff2d022ffc44d963b85e62d5244dc39b0e12570c44d8bf2aa0b538c0fe950515de2b74384859d134e268c2ec85912cfa2b943a3939507222aa44aa850509f648bc5768af124ee028cb1d8afaacfb1c24b3e968192ae4884ad9d5b32c8d59fe978802cacfb))) (q (ReplayFast.packedGroup 6 0x17b442d877111d606cc3c348ebaa1a023410085ed0232067c215885b01421dc42ce8099037649142a881952b6242d4208852508c6122424688ea8ee326840d987709343026405080f3046605140a880eb0b3a06ec92285510b02065485a8411096613bc475d27d1392276427f8f7490b7543421580a1033e0464100808d03361dc43c3c52508c60634244848d12c227244dc89d90cce0e6c27f90f48ee303ac0fe89a713462582231c5ed24d511462ca876b2332118a0f1d50d085602840fe81e28857067c2158bc702321144608870f0ee2570cb1d47719822067c5e389570ce2373457a445188a20bcc2158bdd02325a845aa4451a3a65432215c2f304020234292818d0d5a067c08c85ed2a1a077c21581b702ca11440ab84cd099e105c4378489091a04ac00f819900da25843b88b53168e2d4427f92f888a316542fb80f301e207f456e9045156e26f41198ae5043e0e6c4aa81930e8e37647f38cc308a223f2215c1fd04020234292818d0d5a067c08c85ed2a1a077c0f18157099a133c20b886f0b8a16fc244848d091604ac00f806f00da10ac55b87718cce16bc27f85ff1786301cb19870f25fd16be71e901104ba4172215c19b0b3a10ac2c2875511d5078e100808d0a4a06340cf81190b2a17b407980eb01e2580456e89a3156e26f41198afb0cce0e6c10f87450ee225544af8791245e078c57885f90912506401691d72c4d078e05987450b2a17dc27f843b2926335442485a703c655a20cfc1190b2a54340cf85af01421e1c5ee8b550e8e199c1ca967b25791e1ea8685af0402023408c809924c611342f6852510b64df4246878690b703ac3c3c1fd0a4a06344d1885a8b5f16bc0cf8bdd2d4604622d7c1fd011a067c100950d14be562c93181190b2a17dc5728af3032616bc0b2878705e641123c3c5d50a5625544ab895f11fa19c4059853b089e338a2d7c1b72a19067e100950d011a498c08c844d0bda1e1c2d789e3029e05540cf48d189de30222d7c1fd11a1067e04c937d082a173424685af24fa06d40cf48d1aa1a0804931808d1346269c3c38099023211342f685250b5e06d4468937d0b9a12340cf93a091a3269c07593cd27411e1e4d0950d036e05ec0bb816503364d94aa98b7b0ada080493181190b2a113404685ed03be14943568a5f031a352c075802d0f0e55fc12481fd182230745aa85e10e8a199c4684d4b8a4a06dc0bd815726fa1e1c244848d02552686100950d011a2bd49318af30baa06dc0b281190b2a17b4356967314be2bec3a288d191a21bf49ba48d1a74614f23c3c06d060e487a08cc8d1011a543429281190f0e168405181b7250216040ca8479084a062a3c3d50d0232168405187870402023429288d10bee268452f81fd183a2f7460883fb0326162caba4a5f91365a5c1a881b69343543408c85a10146080404687870a4a06342fb969915ca268c2c5819315a60fdc4d08afb281a56ca4d0d36525891e1ea86819b25020462386ca5f15e916be5bd91e70132023c0bb802d091a03ac9be41e183fa268a08cd66717e502360f08bff03c2023408c8bc715ea30440b78dcd038623ec42989a088bf15dc0cc925c811b07845ff81e1011a16542268787040254342d7859d0bd62bd45ee81c303261d1c3868c1d07f61e4422f895510964e5437e8913248601549cc81650f121f6222fc59508bd1c360f0820115ea070c3c38bdd13c6279c0468595089a54342d7859d0bd61e2c3868809275e2dcc96a86fd02ca1f5c9ca8957109a1e223c3c1e10f0e2ffa4d2c4450b091e1e3c3950d040217ac2ce819b2916023422695a902ca16549b681e10b5e2d5457a8c1d03861d142328957109a2686b23889f87b6514a3c4c3d907de514c4de4787840254342ce808d089a07843ac950913c61c363c5859d0bd6352a2d7d263178d0786acf921303c20234ad3921888cb199c1cd877083c3567c232808d0a0a175c909926103fa562c2c88605121e2464485922f113e04a457d8ae5134a26841fd922503260e449ca87e906e616bc2d587890f0e1c3432c81e703c223fc17195a0a4c316442eb808d0a0a1814909950d0402119448781fd0f1624642ce85eb089a164457293950dfa20249d75213823259b2822d69d15c91196acf85d72a1a0234100859d26da0464232966d299e1d142829045073652e2822c5910c0a243c48c966b0ee111962ce819b0a5a17ec3ac95090b0a10e4822959f0b2214142eb860508ca243a822c78b0b3a17ac22686671372352e4049213275d1196467859d208a1192046c1192a1a02346a58bff17e630745e38af5014616843a288d11822162c0b793df0722587c0df48d19a9654345f980a313c6279c100852d0bd64bc402c87910b42028c29381bf0afa23426a5cd4b2ccd297e5798afb15ba1c3c52f521d8dfa4e526a5d50d16fb149c05189e58b424b640df43718bae5702046c37117e60804a86811917fe2bd42f29297178e2f741c887470b42028c4f189e70f1617ec4048527011a30440df8d4b0bd64bc402c88d18332538a2b2c21f1fe10dc6a8683710146599a1b8d59f040220242c8878b2a1a4d943f886bb0daa0dc4233c5a10a4e4b6494043718bae2e845f7810f09f6500c9b1860482335434100831724c61594b4d846713c227945ff8c11183a04640508b5511a22f741fd839506e1) (q (ReplayFast.packedGroup 6 0x47f601a94dd23fa458ab7dc2bf1d695be631f82a5294d4ca6360810b26521f8ab7bc8df245e481c2b087e2adeb066c1c356f3a46e4bcc023818aab4b0f6cad256f18e7e1dfa8b2c74b22c95bbe96a86db24a935be6b784ab20b55bb636084850ab21f9ab75c5a3250d0fc6357880d07e15ba62e7935cac2f258c3175563aac61fe2063c0c72c2d5b9e0398252adcb137c48556e3a18e400418d90ecadc3066404a918cadbf449c8008299211d5b763c883ef0fad5b6e354862eadb303b407a802c9203102c48051c3a38624caae2d5c50aae490c262859926ad5b5e33c94e0adab126c22b841aada7136428648bf854622fab68c19b0b4258a2b67c679050d5b3635884ccad9746ac114555baab6279ab64cbad1752200c5d554ffa9fe089ab63d30508113a9e14c8ea698ab3154527551d81ee03040f754df8a023022862d0c529be547450a54df83f607f452750c5955e537c5124fff8036004c0564f799ffe4314b63833b06423de27ffd6c92d963ffc1958fcead970c8c19e8fdcad933d3c7a983251eb55b1e8628f7306523e4a862c33f06720c9c8624ea78c7e08a442f91db0cf224ca743cea71d0e0a9c14e8e76ad8b180c52746f78de21bdc1ad56c3829e011463843038dde0c0ab60c0bd118e5afe088883911015af631c82268c1b0d8c30656bb84b6089a003c243000e0a12b5cc5cf03ed57f62d091f1005a025423c44ddaae257f426e56b780aa132ab5ac063285151460e481ee9773066408b81ee95172a2c199832721792a2e7c4831b1ef505c60ad817094072a2ca288a0294e729cc5dc8a9cad6738bc22c9110ad63009400b80faad5f0d2c8b256ad894252aa580c5d50bae176c5804b179006200458b534390064d0a53ac59114e94d0e3849342ad5710140e693471c16160c64e81f6ad5305cc0b885e10a711836491889129ba183418154a18c6e116404594a10835031e0f881bf0376018c02380c686e7158c1b956a78a6614b40c5558d8b3a05f4ac655e186a65782b52c05d006204bc04356a38c66195c22d866cad4318dc48a841b118621b294cc59d253142eeb508fdd218a0cb485d56a1ad423ffc18d90eaad430c641908feead3f439c1b190c089bf237c91784dead3b08fc174569b8e9e5a668f1877aacf71b549b85675a642006c129477d8b461df2b39c73f200a1ce2b36c0b701c93d467a8832b1fdd4ea66f693a8acd71d241b943f187e255527d2cfa521fe0ccc815564582be060ab19c52d0a621cfab13c19726094aae3a383952555137e27084df0ac24cdab0fc58103dd49be3f4926f09c5585e0cb81f4a0b30fe411f9058ac231e5c3f8481595ba2f1c0fe8b2081ab102c436887311862054416841b01aa021aaefc0310c661284ae0c4590835210614e8840ab5b0ae4adc4f879efa3e1c19d8f50ab4305bc1ed8e6a91cb23940e4955eab331a34148558b83361d44aa9557f8a421ab43755579901a47aaabbcc150ffe305aabacbf70ffe2fe24b4c72b0b3625a2274c5cd09d14f962c393e48623073c18840a58a4e0292ab8c5892ae126b60a289acaadf0724ab7422f842a08ba006c21300195176296945ca75f17ac9d74175853605d298cc4f9263150d60ce9434a6bf167c9af539f8bea4e7a5bfc4f916fd489e9429226aa13122c34754e386924d0637a873ea52315b49a0442b89121e4468886ad0a2e4a440f187d90c9a10aaa5cc04b086a19343bf540d8d62148426753df888211da9e0c64f0e7d4ef63a78780a74b014c11d53a38f520cc43d753a18f0a1eba9adc79125614bfe299853106294be63ff8aa0a5b330843ff8c1ea58b0e4c2af52bd891256b294bcb3d021e2d4251dd1eb0b3e28ea922c59b248948662c39218a5231e6c36785f90912145cb228740a4ff58445438391151d49ae28e9598a4c30ff4984525f8206527a92ec48d01a1487e29793bca4331bf49f25213948e140c5f751e79f96409c14f8e8ca3a7142c27f8a4aa33317648dd50458d5a14842644d4b8a621cf2188c3112b05335652992631499330e24484f094bf1adc3ec49a1899a133c2a6935a91d7140c5ec48d18912145c267489b89124f02100c52d0bf2122428b94990401216e2fc92908aa310b42a847b1a1da43f414e908083c717e42448517293245f435486a103c51e1e22286648ee312fc25a84ec8ed715fc03a470d9186249a30ec4890a2a2e1a228c70f2c5910ae2fc949903c50806a4b961683c718bc8c9925e833f122428b93ba831b12244a441518a3e4eea08cc445128d0236100950d011a17b408c819f085601dc050818d13ce278c5e38b550cce0e6c0a881e303662bd42288961091a118a0f1cb550736199c57a81e308a330443878dcd24fe1daa0f1cb550cce17b42ce92450aa21bf420b845108763024244846282a302845aa839b0cce278c4f3807701e603ac0a8814515ea26f493e83db043e518c608859d02f249142a886fd082e12cc2288439087623420c6c18d0ee2543421580a1033e0464b3681fd156e199c2fb8af315ca175438781930e8e59d20c6c7712a1a10ac0508099033e0464100808d03c606340b2844d0a4a1ab426687b1113659b40fe8ab707361c320c6c1e30ee254342158119089a0804046819b013214943568463031a13342e6848d086a187493e831102c51dc6a86842b0142067c08c8201011a) (ReplayFast.packedGroup 6 0x516c18f83291ea1261627f96e4930326041038984932b26544db89890412267a4fdd5191d0d27e6834905f09b23c6a4d7d0bb13565c0485849aba1760cc4858402b805626bc2f385e1135527de20889f7293627e2015c5d9005517564f384ff13be175446a88f12a42277c4eb8d3f284255c2015c5db0baa00aa4d8c52720e126ae20889fd293627ea015c411003200ac01380211356526c4d8521f8f22487abddc59b0e5e155290fc5fd039a487abc8c59d2f21551ea2d9547063a0c9c7f757b98ea217f40d19588aa87171c2e08584a56b163c95a51ab8cee18fc34c91ab29611b2e73d8e9d05323b12364c5bb2a85182e364860b0d955ec61048a5498575ec496c8c2a8d1b15ec2ba868d07761742bdbc2bf069d5ed62f58912af673b1c3b38ef6af63308c4018c1caf5f22f444157618cee5d82bd6c053069a08cab2ec3352cb95eae0a0845b0115010631a845900813e6e8888f9b03b63b9aa71c64f29c55ea61569544af4f014c11b448782fe2e0221ec43b087a121abd2c03d01cd5e8e06f80db142557ce05f95f328514a260bf9288a55b0e44876467d8cfa1044a4d467d8b3619f2836d2ad20d92cde3fe8b36af4352747c14565871a1592bcfd79f1efa06bc6e5579f835606a470850d5a1aa43e41b19066af3b07640eb8e6eae9f065cba7579b8bda216a946c59d246a07340dd8bb925195e661fc8370af2f10ec93749bf87da48b24bfc97f137e02a2bcac1871f115c6e0b485e12e350c2e391830aaf271734264579182fe1552922c17f24895e3e0819294af1b029c8bd578b8e921fa298cc74907f24c62a1ec4072b914ea6bba931b036d3bbea1e93ee92a325449d443098b12106427c843b06113b067608eeeaf13082452657878ea216129dfc5a3277e4dfa9ead3d52bc14efe2bf877b08ee11fc3938725277d07060e083d6a79f17b49e750339f560c9c81957798bbe5de2b57c6f52d5d5e160cc81be869f0d3ca355783847e0fe4360810b05d145d62c19175014e1e0c8c752c583224b12bc0c0bf22c15dfe393937aa89f028c94096e1036e0654a27515b806e456abbec6cd0d1d5dee2cd8780aef3162429e4b7f88322dfabbbc207158d5dd602a8430aee74e643e842018bd2080233ed49b0e4e17aca43867c8eaf0944649875724a95dc628d8b86908f5164a3587d28363211c0d8576f893e52aaa16c6c12e7d4b1e2f5878b28592e4e5c984ff258d2e4e5c984fb171d4ee6226962527715db602e8459010e5daea028606a3f70ec41d991faae8b5d145e5576982a612ec07e520580a24812b5fc76508b609b43034289817a0b7426c96bf05112f4632b826317a15d9e0d680330111530632b94c0aecb1954336892512460b5c48a57638cae0994a60c66d29822152bb0c65909b2044436388bd10755d7e02880fd07e603dc261879122d55c2e02e80370c7a115cb6a81372e155d762ce8912a3db09948f654c3808a053c9cb51ed8cae116431e94c31229010602091ec8c1b056c306575b80be195c1328244a98b097c32b806129890ee605f83b8aeb323244178088aeaf20bc484866c977f195c5df554580925512baac04b2759296e33794050111287650e80d701b62c1250eca5b01be2872ba9c70d0c0d5d461a793eeae9f02848bd56dd8d5e5b72ba6c42724a15d2e2cc80b0ae7f5cfcab8535da6ba173c9a65749a6161612ba3c43b0a021382988c6c1262112a624284a8adcb5b9467157458ffe2f32a4fc749266d169e400859109fe1694a4f88df24da242c4bc86050b4e55a22d2c5910e8a16ac2d28970aacb1d1499b4b378e0e1d1459b44dd890a1372185c78d06154fde2f383e127ed4cdea4986c11216237c91793372ac95d0e2f686b72db95d062f5852d1c721c9ca4d87d100aa467c9d6573f91e2237c9c153478e9a4d1aab1d265080a1e5c2c1956303e55cf60e685d082d717840b552458e5e4912b9dc01b01f15ce636087eaae6f179406c9188ae6b173c0f757338bd61742b98c5a311c95cbe04e81bcae5b167c54056ed8bae13ecb76532989fa4ca2b39c195247157862cf847ea873193caf083cd28720d2437a886f2ce55cae32795e0ab83086c10b8382a2b718dcae05143839a1e5c20283d2a12704eca6a40078cb219ec16b80069e7f422482882d51e653cf679e8faf04ca16ba79ec21d04d616ba5dfcbbf048536fe6df8f3e9e773d2479e84591b85393e727915b08b2450a6dfcdbf08b23cea6fed09308b237f2b94c45920155c9e357880d2db94ade20292b6ae4b17a421084c8ae4744a484782d720ad0c0e18f8302a6b31c3c9ac5721949e1ffc52a4a218ffe2882b8fc0a723195c760ca817724715c6e387839d26b15c6606080f8ae2f0c6c86b57158cf2470ab89c21b04320f5a9a9d35311c15c460338cf8ae1f065c0f7570d81960492b85c8c9105e0212b84c459238136562fd8d94ae0f06644b9565d8c86597222fc19508bd48a62009228ae0b051c0f75703a1da400412d9056a61b065c0df955f02924c325c2c0a71709072e0e581eeabf303f42f6916aa23f12ac82b4f879f0e1d9c3b1911e9f0f44ac3b2912092a73e1c4a995f8ae030cec7e656ff864a42ea858d0b1063e0cd47e750b19fc20ca485855b5805a475cada53d18d4e4f425bcc6cf170d0c0e1d38b7906055bf6019863508b214dc20e870d0cdd))))) (q (q (q (ReplayFast.packedGroup 6 0x4c9c42f88912d723424021909310ca21140b882a1116e2e62b7bc52d0a66011c1a5818a82e3340cb7b8d15075a33fcb7f8ca5035607540b856ff808e0d44b5356f79a060eb41808cfea1274c9cb5c8d090086219c416825b212630eab77c44d0cd95aee2e2852d0b6a5bbab5cc867105a5aec62f96b910d2242412d852d2dee5bfc61d84711a1a4e1432b8d150eca19aab7fc03b04b6424e02f9092ad73012c02a8c3b194a017c09d96b8adef5aec62f825b1a165bdc02580551876329402f813d2d715bde43489090b8a14b42da8d0d0cae19b422696efa6fa10c2b5dc8691212096c686852d00a2195c336866b089a1d949c28d14a64f096c2e48577048e5aec111802f006a00ec1498c3b18be0ee40a78d0783de4312120c241048f18e46864241848221c4456886d10c215d42bb823d0716091c683836504b614b429996bb005e00fc65283a1034e0612123c31706364bfc67f42419a0e091c68983650aea15dc11e838b04b617242e385c50b6a5bbc12094dd05be30ec646814913d64c9c9418c5f1a1604fc52156ef8cae3432b31c0450a5e14cc05f9662adab5b3466f829d19755b3615182951a1d5b0665481ad1885571e2b495c6ad73097401a8333035a5494b5d43cf88360f3c2865431826e50c2aaec1332ab950c624d9430ad431964a6b967d0d8d18363068824acbb1364b16d4d710e620e4088561985264fc41a889faa4f30cd4b8b514f894235ca85dc6472c6542c624f8d7698571d7c61588010ffa306a7c9c58924f13d6e2bf87ef09d937766ee8ee72276127c8a044e78bf215cc27385d09bbb37748a7849d1dfd377624d84a11de10486064812092a7254c7ad8ddd1ea60cd47c949af935e42c485d55f783360e224d7d6ff135d3d6e4a98ddd065a0cc47ad55f18cb247f2acdc4a11ccd1c5e33d82d70e2d56663a8874d0811563e33d82d701761c5ea7587170509544e1e39512aaff00c409e8086aabb0184aae5431a862115c8df88ed2da5557617180b72ec1551e76a8ffd054a448aaa0ca9d2a7f293c1028af4aa2b115473353b3839a4eca918c5d90b2248c43cc550d8e0e58b2a80c4591c7d107622c841ca65718cc32a893d265619b2a7bc8092ddd53a616e96c0a97b00dcb5054a1806e5282215c5ed0855399e0218e668bc700c4a8044a98bc612a233ec80d0cf90c262ee8308a8e71e54bbe45a590021692a18c63d2da94f76406957e8ce7175c339441f8c8a107a9e9c2672cb94c9e0a295f082d716340b548bf867222fa5bcc48f16f11e663fe932686071e6418144e98b8a13a2166c2cd28e54ec60679618a75f033cacc49698bd225a29c1d3dd00554daea74802aa6c753dc01552939276187c8cb52498f2e4922465c4f9119526862f589a0885753dc21552079012566a8ccc59d275d11962ca8464a08b0744ac748ab8bda41121d3c7ff23310c0e3aa9292800b1d9431a8303074e00149b588aaa3230d340298182883f010c20f515faef61cfa7f7c19729164b72738c045272d39a60d680889ccf19149d882249abf141c34d4b9780a23194262943127592e0e31f916295c703949fc96f881cb00ec24f813301c92b867f88fe90ec23fba56fc21f1bb22a0e7f482651f5528de5419777172d27de193832b205515462f4855093d717f42e8857703e1276e10c8013004e03248c849d79cd239c418f8e6693a718fca5844a989fa12a24e7c5a1013e06e24e5ca39146a1ffc51b49c795c22b7c3ff8ae2938306ac1d049b1966226665958707165d265ea8694bc931320249e9462d8f1620243fa461b8b0e2e0a2eac18b005a06644b0402b805654544f34561811a4312015c9e7136a00ac2fe875f0b2615846af81970b3a4824afb45a98bd6487a2b0c9db005615842c985a913e618b43af861b0e6e203c314862313be27bc38386d7138a1b048af45a98b261584015859113b61054297956113ae269c4ef89f32b761d1448686711b9a272c7da89cf2f3227122c9d2650b064d2436f924683230644923456180561d7c3fd94cb06e34d240c8c58324c900ae4f389eb2a2e00aca9089f2805727ac01589892a2e275c4ed819106e21b044e243718fba276c2089547293626c44d389d32706237c2ea419193821d244cc837109f6175c2f989970b2606443028971121616a447e843b0ac1265e1b889c70b1e13ec2eb86051216237caae81032c4e265a4e3c9972a82271a4e0c371241227024ccc3f506e213ec2eb941d253a265c08185930c0a242c46f955d0ac326c44e3437189f6175c36085590f0a15841b8933707ea0fe4a0e810309be5b9448589f72b76167c2c997b9253a26622b0c4fb0bae156c2b0860526c6481aa8cc90b252a040c26f54f58e9a202cb0845598bae12142ac96f70fc6242c2ad8604931353d44c849818b3e11f2015c9eb29ea00ac4c0953f131126060158027004254644c054f58412269a015d515005626d2802c5e9200900ae4ed84150a5e5584a9095472412273c4d389f3138a1d240159337040e2674a7a89d2aa8f27bc3ff89f2aa431d344059348aa330494b13545b872a199c820542189a2054c26450718e6a060a834d0271dfe0a5c8554f518532346278dc52501e65b3271ec07f1c793a1e29784130b3a365269fc5210d625c924fec991133a08144d349b7880e2b0c0d196b88ce7161c339499faa8e) (q (ReplayFast.packedGroup 6 0xcc29688b324b6113418b83491cd2183467f40898502001465d852d0ae615d42b48d150a5e1fb412c827119da3404686877f0c6a1d9404493671166194423f91a1097212ec6818d0f18be0a9c4de40899a1a195c61d805f000a32ec2b985691a1211f401b84590cde24944968923105a0914044838f06c62f3c1a38cfe8fdb001465d8d15187615cc2ba8569236634246808d0d0efe11f43b2826d0fd914be6808281187632940198005197614b42bb8569035a06f4297825904e233b4686805f0cae18d43b296fd1a1222cc2268a5a8a5f0a0461d81ad000a32ec29691b31a1214dc53d83e984da3432140c52f00c6001465d804904ee05240549581000a32ec024852f04ee0854b318c5f1a025cac68a8a8905260afc1618d031a1e0cc43d381d92d4e18ec1f48347116a33fc4a786ef05021c52544c005197609dc297972b1a2a0854b318c5f1a0217142ba85b50ad255148d997ad0c9634343bf8d0909a2340c687876509420764582452f9a02001465d82770b8e15d42da856915125cac68a852f2a8a5eb430a864b1a1a1dfc68187d91a1e1d943d38b6f04c6541c676452f800a32ec13b8a892e5634546808049042a17242e385c50a5e14b429985b505820afc16180d11a061f64687802d06621e9c0338b7119da343c62f8d01000a32ec2e285750aee16d468484d109422f4c1a3838919fe0d8c5f44a899a02001465d804904ee08542e485c50a5e14cc2ba8577194a2a2416082bf0586317c0688d0303b600b40338ced158256c41a4838919fe0d8c5b58ab49583343c68185c70b6a34543ec87a715822dae1318d0c9513329468080051976012413b852d0aea15a4aa291b30c9e34346848d150efe14dc3b28b6b04c633b4ac08a8896e34d9c4598471099d2da6025968c96c718e412f86570cd92a3622680b0800b00146804a898a5e14cc10b8067005a17242e292e3015205240684a0998564b6460c49ff8c062d52123c459297905c60dc8996800b05c467682471a26539c61d8267000a340c4ff86db2d9a26f468b8d030b8e16d468787d70f4a0bbc5ac49ff848e1b7c68942818eca3432123c17119da17142b986bb0502077c4ff8247141224ec686865304d21ba4276812702922a22504cd0d0ae6171435d84f5191a091c1408269252d27fe68b89ff1a2e1aec2e385750fe215a45468d0c85031aec2e385750ad2282468682811a2e1fc4546c7810ece3082140c5730b8a1aec5468d0d16d230ec1338a09048e2d8c1404b699412091c14086bb000a05c467685c700ce3664686826916d24d3458c4b699a0608745b486e90dca342cb6684d916723234178942905a10a0635d85c70aea15a468b87f11a1a1e04134876716e1091e123817119da096413a8c3b1a1a00d431c86552d7a21a44848b990502345a5ccc17119da343412c827516c719545444a098d7617142b989ff1a2e2824546c6e909d928264ff8d1702e233b468682690caa2824546827516792a361348a898c72091c5444a099a1a19541348639048e05c467686c10d7a282413a8a89987600d4b5e8869121219b422d86e91a1528261348639000a340c12386e90dca342cb668d0f1672088c1788869146220844848d5f0cd927fe4ff87fb0aea15a468687810ece31ec5d549ff8ff61aec12385c50ae615d42b484f509da053468687810c7209a43b386550cd6294460c892b0416090645683aa800b27fc504804d058a14b42998185151203dc00d81a704820d4468a8643068a33fc123817119da0bd412c8275187634349e98765000a21a41af890904ae194c3354a898aee15a40a781be944f5c144cb4a0982e233b44ff9581194a06ac9718c3b04ce00fc12385750ad23434b5e8867105a5eac68586e91a2e1e043b38a9e93ff090412385770ad2317c01d8a271876099c68696bd10ce20b45048ca5037a06b462f85e3191a32940ea813b2f562a244ff4a099a1a30ec2ba85770ad20d4468a877f0eca29dc64681bf027606bcbd58a09151305346854a77835e178a513ca2702e233b4120827514ee0d4468a85750ad234343bf876516ad29de62f8ca52b020754a5f47ed88b22d8a120c7ed194a06ac3f6958102e233b41208c3b048e09d453b8a2784d23432120c7ed194a091c2bb856900ee06b40de82411a2a15d42b48d0d0efe1d945464241848e15a43f6857700ee06f465281ad04ce00fc0b88ced0482343cb448867105a289c62f8a89191a017409a8082951301dc10b852f0a6615cc2b4806d017e00b40288d091a1a11f422c8a88944f091c13382411a1e15a43f6857700ee06f465281ad14ee2706152887b85de26f23f6c52d030e15dc2b485330316011c0df4247862e0cb419983350636340c6528d1519fe343413483a118be14cc8ee96f71a12091c61d43a1809a5a9a123c2411a1e343422c82a52b3509063e590ba82e309040b8832d0636340c1d68cfe82e3091c9938867105a096cb5c8d09008605c462f83a106c633fc10d87ed2cc630ec02f81af0112116468647ed82e2317c4e0814f04b64c9cb5c8d0900863234a7f8d1304820e841af8865115a17242bb81ef0fda345c2ba85691a1a1e043b3887b144d1fb63f696c693834c9cb5c8d09008632340308867105a30ec09a825b29a90e860b88c5f264e2194456825b0a5a14cc4e083a1194a069cb3841718482) (ReplayFast.packedGroup 6 0x29e27afd0331ebd5c066498255128d4be655192f9153955deabb8c10adff2d6c3ff8b54adfb50642449566adef1b54b0f56cd802e046c28f85fd2d9a055c16293050aee1604a5f85b70b961224b4956cdac3e086410a8017003e046c0a782f105e61b6c36f93050b06068c0cb80af23d65ae4716c9bd0d9738b483e86cb052e3faab0fc11b0a3e13c44a385cd2c3d50d608d802d286a55cca0c56cb92a642d47b896b9ad1645bab38d68b1791599e5ab966396aa20045ad5609aa3a515aaf6c5bb07a9574e2ce852d285e5a4a87fc6f10eb942f6061886294e729cc85e8fdf066a437265fcc9f197e0cac6724ca1998232841958ce694e729cc7f8832921fd4b9e35386ad2936494402a92e72759566e22c9406a7df56e49f787d2aad300d4a0355678022006c07f540780be195ca03554d8ada15bc33251b78f220f527c9c0372ed92e6e20a954c972b104c20a84ed00552e4e18691b68f1b2da423b46fb8f1a18ba37bc791061e1c8c37b86fa8fab17747c9478d8bd61e3439087d497232e4c5cd8b950a0a2e42144c67b0511553620994bf005554be012952eaa93172ca4c92d0aa3b008c00a80fea99b14b4b9954bf8a3e13ba3bec5a3277a478cb4d877ca97b06d4b539548a90b0074008818aa8bf574c5bd542b809a013c4cf4dc78b3a4eca0d5cdc7035206ac6fa4dc79b8e06bc7b44e71808a39c4a8e5409891252629d9c5eb24b63bbcbda45578bd6155a7b6cf6d1ed241fc195906e9edb4ecc7b6831d20e54ece19b831f1ecd4c9e777891299771ab407e4873817621ccb7c437986f25e82545ca8b19763d72991c01328bd4b9618f8cbea5b3011c0c14fa59f4a4b6419a83371eb94b667c4833f1fe14b4e32793b4a4b30124119524d8b46496290dc615243548ee41685e2a36b37b4a8351a1804652128c5c5cf0b76502258dc7852a9a55a252fc7910bda297a555c5cd039e47742684a23a316288c5558b1aa317462c0fd81fd1469462e5078203157d453e1c892d29557080c1048aaaa1771e5cab350b18b424baa6b9c809279125464a88388918b18f465688c50d3929ce18d831f205507fe5398d73041607fc596509385224ebc0e885d095c70a945714ea182be0fb40c54e699cd23a847df829f1cfd3a8615282991d4139a676e9007052e4242716c6cb053e0a947dd4d97a2d6218a6c5d07f21021d8483d4d898b3e35fe3a6880b0ef135f62ba868524a135d68c595709ae753345394d5f880a4eca6a2c3492b6132b631e803d0835314e0648124872f29e45a4839716ad1fe63fc86df0fe5313631c826b22c50a1633d82d70509312614b829b1991311e13282d71a293096b338b2494db16142da814d028e05242e28d4508f2132c5368c4718ea30b463e8c7309363092623c5851a8a05240a6847914da051c2e285b5099618346238d73189235f422c8bec988f31346238d7508b62fb2612c45717d929b60a3814d0b8a16d426582f305e2052437286db295a0014612864b046e014c0dc8d7f14da357c6bd8c53196a127422b81a9154929b66b98009195a35f40d481d508b229b26afcd89188e35d4655860308b6357a6c4c49d189b2fb422b8455189935fe63a8c2d18e6320c62b84570c06357e0d48aa6984b17142da84cb184a31d46168c7318b2320c63c84570c0609ac5b04c259abe26f414b8c3519ae334422b849d0c0630926afcd7b19d2314c6c18d971b160a5c22b826b2849351617985850b6a05340a381490b921714298852d2b12351426786db0c921a843a0847f086a00440098017025618bc0f886650802093a6a2c2f105e646cc0a3814d2c8e1fb46af80051a8a0a7c14b8cde9abf14b40a681470b8a16d426782f10292465c30b847f085d351663e8c59053226f268bc5ed099d345601896089a27051ca144d0f8b3610d2686c59b0b09342e03591b49a13167c23c4d038fae17b407c4d01a1363bac14b901299ff38b471787a11c511e563c98795247650aa676d397002250a265dcff1063a3f7a55acab51bd53296125838a991b05bc0b48a9a98f7004c9914c5f843e591a61dc1fd165d30ae0cb8bb925c92f4e2b08aae979f05b45794b99803a00540dd95ed036d2dc600a80ac96df193c9264ab5956a41425b5d27d03712c16437891295830b5416e9054956b09ac7d6460d8c1a453c6bf4a8999f633a412e8c5294f718fcb65869a94cf4dcc4cb4a6394c63612532ccb11b1a14dc6bb4a639b1a1d946a04a5b8f4e36224a7c3eb137921ce9018d448fdb14b42b985692d1a5894025847e8c1b1274858452f8c8608a21f4c2732a0d0d3e386866c850315dc2b481be811306fc0c44005850230ec0028cbb069e09c4676805f1a1a022411582590582317c01882c31a1e0afc2e485c70a6214b429983d502760c541af92f710da21cc461882d2bbe021c684844d11650d3e0028cbb01120b0c68782bf1a06171c2da834f1a2a1f643d38b591a020a041f48c3a869f34041408c3b000a32ec04482c118be0afc68182930aee15a4b958ca5037a0cbc0ed81ad14ce0fa45324089850230ec0028cbb0aee15a404493f1194a14bc1a795cd1a06317c0ed8d01037a06b41f48a628a5f0a0461d8005197602249f88ca5006609641388ced1a02343402f86570a5e342422c8e69104a248c122835f06c60e9467f452f80be001465d93f1194a))) (q (ReplayFast.packedGroup 6 0xc406a440f881e10f26b8c497277135be6b88d6e8d1b1a3414853bf901a4efaa62c2652ec9513e208944e88bf15f422f532f901a5a6a167c3a1059d039605b80e4a18718e4a624cf585ba33d279ec0771e7923d62c688f4a06b19549974f25a06a3c9417190c2afe73e3c0ea8ed0a407480cb6753358eb64cd28f8d1f108fd59268b5964897032e041a88ceea66b15fc3aa9334afe3136417196a0aac7065c9444551839a558a0c0c1810aa10c460bc8310ae7b1b04b9e57258d5a1484b899724a3a314948e8573b8d9e0a34b9d49a58bf21d6c4d257ef8a9e18bab89c48d1702108429081792bf95a460e68797080a5c4c2d49690a63b121498e4b6b832e48d45b544e38b5a138aa7bd4f70dce4e0a963c809258d5fb60cb8b1cad9b104c20a96cc9e5343a483b82dd1e515fae4ed9320afd3464c0e0862eafcf475cb4a57e58b461cbc0bf8b730efd1cae2cd872b0ef14c7627c931cafc705f42a8497f8a5a25fabf0cf2905c643a2befc6e122315d3636a8cfcad2b14b44b485e92c2f464cb0b5679ab565d3466956438a42590a4b1c74f24a2464c4b1442988521552052c0a524194f7e2d4967880531c9c9ef8cef005102666928098805338e4a4d80550bd614b4b3c92e7005218acb4a52e79c721c9c2f5852d0bfa07343c887d110264b9a315c197246a17f40e6879112a22ee42e8862b092959e63c881cd07da34442fe85eb039a14b4393859b26ea204cb3c92510efd5f76ac58e3712c15d060bc958289df13bc01553df8bfa07343c89740a54f166c39392a69c871d44721538f8a464f7a2f9c5f3271d5146a288098afb719c490c88e2afb3146c5bc94992c3953c6146828b0c5e00b43ad94f0ac571684b1557d78146149caf057d5814247168e2917aaf9749443c051758afe208c8ba44dd887613e426e5405ac4e168cbe5408ba80a022a4c2c6c113095f4e8898ff704be413aaafd30b2e094f862cf8cd292a3046cb1341c9832e17f42d1955f12a207249f056f58ea25bd2be8c75117b55f3eb738388af9b45d49bf56f38332023c0df56e78b0a2fc66f696e692a3065c2d1875117e248dcb7991a70a6605844a857cb82924d82bd0d209132d47668ec853ca7f70fbc9fd52fd887613e446f92fc93131d5c82b462d93125e8431656e98eb2101cb7487f893131e5c4c457c98522004c11b4d558eb2101c6aa41f583ea491abe3c4051c155f169a481f5880a160c0fa57c3880a07341eb57c1808a3ffc07c57bf9c22439c87090e32e163ca2bdec4af097a1742bdcc80b0ef55e8636a802aaf3301346815789a5664312bbecded12755dee2e481eeaeef055426651a582364692bb6c45b280d4eae9d5811f00595d1e404837093130fb44c4573d82165d1aac8d59118215cee247868eadb7110436b559d80225ceaaa4c7492f314af628b93cf290e55225f8c5fd2b1638dcb984bdb8b461dfa5e2c5b90b96132a5d3c06325792b0e0fe8b2a8c5718ac0164a5fa5a248aa3cac4070f2a2b0a4efcc171002304a174c2e915e5223640692c885d356740fe82e88b571a84b6d42e985d2482459542e985d216aa444c3ef14bd16ae5d38b2b0b564acc60b45ab8bb65e24609880117b61d1cb13811b180e4cdc8d38bf085d316ac17448238a42029caf045ab93ba277c59597312f110ba65ed8ba716565e24a908c17178a1d241fc974f2c4e2d4c081811b071a08fc60386c105d22234444888b1046494c4bc855f0fd6158c2d584e2ae1b193c3bf56cd89ea00aab65c6c109bd4ae607592b8a38b160c8e2559d95e656461038a9aa86b49442c25411ad56450a858c0a321613a16a0894351ff20a9c742543585460a9476854119de6406c150911aa747097c6f452ffa762544a7b5c7850e92064c1fd922512ea25dc91092530f521ebc9d1941089cf01bc2b985d109ce5c32646c017003e168c2cf80aa8df317f418a92ff0df25cf208cc6d302312f3e6468bcf14d52b7e7358f91053e3daa51bce2f138f4004269c26b224103be76c9127053e423a04cc09901de046c5cd851f2c3e1b5436986cf15be004400b82f305e21b6c36f932104a638b4a1a959d146e26f44fd804501e256942698c1b178e2ffc5aa869507ba5642269c60325f2081c4e38ab71e7a134aad2d1e30fa5567675a804f02ad28deace815713f6012c99f8ddd146d567602280f100a211ec4de959d2d962f1c5aa95a515e95b2eb658505152e081c57756cb95da081c54a54359c5a50d402280f1009e014423d89bd2d961ec4ace968b17ea30042828c18ad972824bb086c92d96068c0f756b9a0ee0b54794543582ae0124753c9fb137938b6026804702ad2b7e28f811b01de2b7c2c094bf0b962e6ca1a85cd1a212b7e28f811b173650d4b0f86d503de1734a5f857f15be07d204cc11b1736147c0cb961f03de07d42e694bf013250d42e694bf0afe1b5456fd5532d8d026604c948b02ae515c82340ef82364c140cb811b260a160c2b8961f0dbe1e0408d82f1260a1604a5f85cb0b6e587c36f86db05e603bc3e883f281df147c08d8b9b2dee5b34a1a80112c3e1b4c1299209216a5ae4077804500920bc436d93211c5903be017815701de520c4a5804d0db61b7c75389bd2ec22b7cb335761979a2f1c4008bc89d4f41248408f2b21fa2a2c7538ff0ae670a7c70c5717a3c64dea819cb49071e) (q (ReplayFast.packedGroup 6 0x53342418ba9275e0fe442793b30eda3e248408ff1052e0a6476490fd096a492a3b6c29307e61e443e087c50ed9213e2b8859903de2fcc081811b2eca30223b6c5eb0a5a0a4c9d98913240a1b2a2f2c21f07360d022b2c59d24b63bbcbae42ab87f24da2094cc1d0b2a2a745e3856517fe22342f28b2d0386158460c82ab182205bca29884b109e04a4917920f2ae22fcc05192f317ba064c1fd874903ce1fa408186bb2bfe30240878ba885572ffc2b08c1905565dfc60d45e5978e2ffc1558c1b13ce278c2f2974f16aa1db40e48bdd0e924a744a897352c4d1db60cb852d291638e42f581790c5517960cb8bc718321db4608948b25190aae06f85e50f0a1a549fb896f12da214444382ab165a070c7b5945317ba05942b0923718310aae58e8c192e9e2d5410f82aa963b279c4f1980f0eda0fd47f78c10911b43142ca856517fe2f1c54e8c1d111a30440b7876d1832065c06f85e505264a7490483f517ba1d249fe957117e65e3417a488d911a2a740cb8a4f0aca2ffc4f389e3183a16742f581cd25ea07bcac6920907ea2ea45ee87492af630249d5817924f656a2446c5950526159407e8bff01be306c1f986951db21f8e3728ed28acb165454e87e3163a2cb499d808d18321e444468bdd178e0a4c40688e305e651ac2b28b54a677431458ec7e3178e279c4f18a9d183a16540cb8b1d18224cec3b68c1903925d3c5ee8b550e924a7498289512e6b0fd45d48103181208fc36092a5a54a1fa299dcbc7182205bc3b68c192e6a293c06b85e10bfa1e4494e81cd24120fd45ee874926764ff647888fb245e214c9fe87e4ae6b2f1c608876d101a30623b6c7450ed94cee2f689e713c6238c37e87250a7a16245f993dd1afa4dfa58eca9d27722c74946c9e713c6065c9464b1d8b2a0a4c54e859d0fc64ecc60e8b1d149e035c149859d2772065cb9a85ed26761ab45f988d11812140437486df17521b047764b1d8d5a293c06b852d0bfa0a4c3c8956128ba12342458e8d1dfe0a641488eac8fc72f1c54e8c1d1836179c3f18b2d163a30440b793c530225f8c2c48965218a30645f9922f014649dc9798bdc963b1f8c5968c1b0bce165414983f3178e279c4f18a9d183a16749dc8b1d0ac230644b4823b3036400410f8b5526da5e645ee8ed9054a3daac0dd3b9052625a411d85e9178e0bcc5aa821f19963f841c68bdd03365f7437291d0963b43143f1cc1d18361e145e38b1d18224f14c08855b0b1225945f9922f0fc61aec30e8c090d822ea258eca9d032e279c4f18b1d0bd22a749dc859d032e165414983f3178e307452780d73036203c4b4823b2e6a39f4c0e821f028204e45aa8da51cae024c37288d118a627eab9ac5fd28ba4e5cb9a581d8dd23b3ac0dca4f01ae17a49dc859d0a5a065c2fe829307e6306c5e389e713c63b64a2e80f7272e173c06181f7211e0fd4c078c1912d208ec8008299224e204c928937e97172e2ca8658199ff60c6c860581782c2515ac0ac0d701be2922c00cffd1daa0a5c846579981d625840ca819925715c6e9f890008b2b16544de81df2c930bc4862456183be1582a27c4a122154ec62969648a6330ec41db838688f3513c23c4595937a0bc4a9f8594a42f25dc929855e92ab1d14b8d4755887210ec8d28c0886271d5418992168b2b165498c89bd2efe2f1c608816f07de1e44357880d26b6449c3e98f9517fe1c9499193eb2222106424d84a117e6446476c85272f31165654e9319137a2cb460c8c1d0e8a2f1c2ca8c110edb4d649048bdc8b2b482460e8bc718322f741c88ba907f207342fe8791299a17ac1f7819713ce278cc0086fd2b1a4c142ca8bf324f65c4c0bc96af27564ec41ea4595832e4c142f5958d0b3a07343a289e713c611342ca876d12aa48bc3f486c1181210acc09d3ab02f256a2abdc6c109fa042cabd5319a63226f2c08c7132653179c8dd5319a6324824596531998362ea45968a9d17ba30745e38197260a179c1fc936912ea48848dd871318221c2437e878512f249b442681cd13ce278cc088bff2652293c4a88bb902263024b3f931901462fca994c197260a30643a480d90b46065c4f389e326c248e4023816502f207749d585ad26523022c08c1cd30220bc4527581193ce278c1008cef18125cf45f9580f8e122c6ac06c3f91637179c58d535987224d62c05c0d9169d32963ad8ca4b01346ccb2b580788be06fab80cc312e01601636a8946acdf028cb3758038bda1ab49e7861d11a24e1c3ec580187de1abc8bf57ff85260bd25cdc02b02362e6abfec3bf25395fee33d805f0cb20b5cb3ec2432cfa1b12b3fd48b2cfd51960129464a8bb03f42f4945c919b162c333841909f22332bfcc5e9253148ee91d8866afef0dc44cb4a919522106454957f58bc217945fe462d880a18b2bf1c58b0e0e4762be1c3f525395e5e2d584c8a6b317840b79358aecb1b04bcb455989f61562346d1810d195a8e40586eaa3fb09748fe43d1972a0f428e8c0eb23a11bde1f686f6ad3718cca854873853221caa18c0372861107631b841c95c702dc5715231900648c2072c2a501c92cde2c58b36acf70994b5150bd8f2e5f0a15dc2bb2179313601a8c4c995b128465655938692564a9dcc59d2fc52de628d8b7889d316fc27453718da21b3436a802b0c5d10f69b886cd0da259ec01591e281ab) (ReplayFast.packedGroup 6 0x4004581943f008a3fbc07c80fb2232283c890825f110e4e92507ca0f0a122aea07dd33b01f52c0e07e82c120020ac484782931c5e472488c8a3713a6217c8ed92611e72231c581526181fa0a4c160900113a621a4484863f2882498488853a58c72446479c912909b219ec16e86b3128224a48de86552d4219b482b844d04ea3ffa6b4c4d51ad1090e31c865716c62494493892310c2090c0009162a6af1364b50533ba37a448207dc045029e56dc84782990c7e19e489080fb089a11c488886e1044a44a4961c8691f132424a6d40fba24201140a795b7211e1b84894865501f626b40568f3900ce470c82b40fb808a053cadb908f04ea0bbc82b80fb23863e22946c49b1ccd4986370912122521164a6d51c9a00238bc8e4911109a6014427b863f1c5e00d44e9886710d220b4410890924c24a34326912122565afc876528d80a238bc9ab8b77089a1664043805b00ba3ce49118d12a4c304b428495b70933126434d51c9a00238bc22b849b09a6399a861c2e321850386070850901cd47063739118a23f400471782970db6423c89494ad1e72448451b86390caa3596bab96a4971f097c5b193a72df1071e80082a5089a071c88c9121146e1b84a129128838f4004152863f1c5e00c409e849f038e03a4894883523521db48b14b618c960b0caa24b5d995a480449c969b16071b8489449f5827e44624e3c41708f516c609e849d2381159e22a841a893319e484741c781d24724a8540b99c5e2c0c88c86e1224244a405c84d50a5204b4178814d1e7202dc0ae911123c2271a0aec63309425c2205cc677224219543198e2f0f7a35846b289f5222247848008a37054a274ca5591ab284a217c43388690bae1264a48858f08a62414484890b121e1b0c363866b245e1d143c292610ace16c40ae80b9038d27d633b86550c6600c425084592bbe27d446092011202241449c892d0d861a5c33686690e8a176413686ff15512c0e09e849f142e295c17882f3171e2d74152829f2002423c40b905704c243b257fc0bb016e2d848474a358c924d5a3decaff0f7a053c1798abf146a1ef41788acb15fe054c88c8b03224e1a5424d8b0f22221e443eb8051290e17ac5bb4aff96062bfc76c911f12da449c3de81550292446479c86db2252460c26c8b08a23f2bfc3de85271db22c0c3de9119093a444417882f3157e46cc51b4aff9db22c0c3de8aff223e49ee24f849d224e5d54888511f82aa446257fcaff0f7a0bcc55f9121146e4784b594a1788b64482440ca17083229323dec8810f792a9e0988f38938f400415289bc91032c0c50d8ad9138e22045538ed9287e011479c80f90216031498f8b08954f0bbc6b18d6712da449c37386db05664464894908f2e46127416d8d992a0e4444883837f08e658a24b6c49f09424464238911091032c0c50d89c705de2afc6b18d6715fe25b4be085071db2446437391211102199c1568b0d2002168c964825f223d271e1778abf138e2a9c76c49c7938e38ba8dec26921d9271e16089c69103423c893829301a602ec16896cf23c22204888883709425e92802ca19157601fc57e4fefa24e423c33c8259052609dc13a912105a2415ca1f865723863ce27c7c0b7025e03827c5c36525ed3e2605f8f389ed718ccbb14eef824e041c79c4d6d97ba2ea411f8b549ad311342944b61a95a3ce258ecbff182210645f94adf983a0fec5ee4aa7827638ba4b6caa7016238bc4b6895580f6255256bd5270cd12a9e0588a7d122638ba538c10b15e12976b599120944b02345384107944a35a4083810f149528965128b2902162c7a51ac2cd146d25b652c80811469255603e8b609227281c03f8aa68213041c0848ad691eb51b4800488d852e3b62443d4e720ad1ef65658b03143603f406d8ed88edb43b4800970304ce539c717459781ae037c52e4595983e023459845559ada2c9a094ca9b0e0e2a7a06ecbc701ba138c3b68129034e165414981691f2a31ec2aa804d0f7a060a2aac2931db21554aee9001052e165a3ded3ef02c25b8a2aac293224e1f4c152971a81bb2f1c271876d0252165444380dd101a0a4c60c839d05e62d5410f954b1fc103762ca81290eda138c0b4888711ea0a4c2aa8c1101ba1ef44a9925b1d6a3e2c7c78dcb08b246f45f940dd825a05a444680dc91eb38e42aac555183122360a7979e81bb0a4cad0884f15be037406f925b1d6a205c7c58f8f1b963d8422c915b00be0994a514887aa7e04a23f1cebb0eab3f8415290e689c7138c5e345978902423a271c1290eda138c60d8c1d0b2e30640b48f95034e061c2cd92c317ba0e3c87644e389c62f1a2aac39d1ef9138e09481690b2a1db40d382931836203c60e85e70f0a23d46088555132e138c5ff924b01be1a543f144e398f655044f389e3052617a44b493a5110e034c026964525ba4c2c1fa81ef0206046c0a28ba91812590c3f386c117e625d44bc8755109a49b427181dc910f149414986e513f64ebc2674555aa8215547a9821f2c7515562cd829324b640142aa8bff25a65002428c0df1da5213e7a98f91054a39aa3b6cbc70252069cbd0859505260fcc0948169034e30744f38bdd071e07e4596953f0eda213c0149794909f16540948c1d0eda0a4c40683f28edb2f740b4838f03f22cb4a9f8293039a17f43a483f30f22069c60c89551822)))) (q (q (ReplayFast.packedGroup 6 0xc409786fa8acf19547178497098a4444b598637069f0d3c8ad440da24208bc1e18b611c5e0b0c13882cd23663b6488896b315fe18dc2d891c0878708bc05c90010dfe4484206905707863ce4a56908f052e3b6425f84c50ace4464888920108aa24b45b143c3a0024484206905704be08bc89480b9092e535c43688331186159c76c8aff00760f0a2b3c639092e12fc26291192222010c2b3440da252448432a90010c721bfc11780b9092e103484782971db212fc26291192222010c22a841b11824804482892d19ea19b479c8a17146d103689090010c6208bc89494ad1e7254ec9d78ed9081a09d4a83866309ea1b9c88c84d9237a2af2206d1210172125c7178a37025e103422d96b3097244623dec05d026e044237fd001045e02e424b91210c721bfc847883520ae097c3de8ed914324fe4a5347bd892e12fc26287bd223120d611788351c5e18c413a91bd167120d605c8497189a219c41b92011432456c41a46ffa00218c437f822e906b44442628ed88dff400489086390172125ca9d84811db202d401d80e7106a46a48de91628c6308bc05c849705260b241598ed9211e26a450c422fa25202e4893896d052608bc47f908f053e0a6476c9001009e57ac13b9545224246cc30a86310dfe541c553cac920ad1bfe888840b224e44a4890912b092e2a9c82b97230dfe01842304aa7829e019c95d80ac91ff0a4c8938497154e09dcaa288172366448430b86310c9e415c88891972256102c79c806105c62b2437fc20f0caa19dca698bbf10da246c47f86ff0d2d2a9e8939001054a5b0c76c422f92da0a4c89491270172125c7178aa7045e423c14f8ed9224218cc5ae8abb01c12d7689091b3097609c488c905715a3116ca62422f9c5e449c33b80b9092e205c82b91210c66099407084112366496c5ae8ed915a24ebc1174ad1806209942f484b711664464226813d280d08be876881720ae358c6b39513220e08bc170836515a12d7625d8ab922325fc479c4ab980a20ee2553d12712da40041528ed90c7e44a405c8497224228dc07084bb0dd5038671780e1222125b689491270172125c890969b1262476c4b68aa71c5e2ae482b8afd211e231c1428f3901763b6416094c295fb09dc1568b391593098c8764ab9809209dc6b18d67102e019c84788c71e72052449d95d1015a36640cd85a11bd92a9e4b691290172125cb4d8939106e24d48df89291262248c6b18d6722b6444455390572cf6245488c972305c212b425b9513220d2a9e05c849704e2205c8d9908f05823b6405d803101cd25b689480b9092e5a6c49c8837126a46a449891db124640046268e2f12da423c4638f3914323b6450b905704be001a50cc03b23dd285e13a8a1180c6344c30e89ac92db02e424b969b126a46a48008c4d1c5e24c4491867712da415c12f96f929ae3b6479c82b1298525b68008c4d1c5e02e424b827510f2240476c91bd2955240615893c28f7b545488846fba9ae586c0714461a9863ce2206c031016e5a94b0680e281c35acc8ad870d29b502e605c846116c202e423086fb1db240044b691191202038414b908f295a3ce436d91292306136457840e181c225b488c8901017211843de840d158e10fc2848a1102921b6c4a340e192da446480080b908c21bec76c803b15fe1ef414980e1135320d48d491210c7246f4a5349018172118437d8ed92eaa49ec8888afd08aa448237dc2c9029e03f2230c0b91c5e240416186db225226a476c896d22322e5409e86fb089a271c888936723661664138847f2242415c2208c4708c21a0c8474a0fa6ce49a492d49a985861b6c8948fb1009e0b34467908f0772096413891190cf63ce482b8ac126ad24068908e2f12da44644d48ed9027a02e457f900108b6447c48049a992da44647179001006a02e416480fd025a051c79c805d135211348908a3708f6021c028882501fe1b6c48280c3225233d484749a981720b2407e896d223238bc50b82f3146e2ae24b6c6e70171240601a94f91899233e0a982c901f91bee8f09111093a115c57e44618c96085437d86b8881b2b1c27d8ac88173449c5078ed90172446424f8aee8173283c76c9127017205548908633081a400413b8049294a444401e84a113522864230844d195a2d749008293053e24b4aa2908f0c9e205c89587d320ae2c1c32b86930cd21bfc4804461815a018c553440d8f7a02e48908a0f1db2449c152840d089a25b42388b5d2221103689084f70dc244a48de86550cee0a94106863300ee5be4a1294ab2d5a217c434858f22222084484944900964c0449e866b121e44ac46786ff08c2103448141c79576448205cca0f1db202e40a68f39016e04b40e38e2f224e44840ae91110a4e478205cce2f224202e455dc26d21d902e63709129224219548938633017211340e38e2f141e3b64a6d8925124e24b449188c3105a32b4888865100ae2aec149823b046e09c482b90ed00be5374bb383631f2a0d1c8634abb9c5e283c76c8abb0276284255dc2ef156d02e65078ed90172449a0e3ca0f1db2449c05c8a0f1db2071c8934a0fa24e1ef45078153028e053c88c8f391c5e2aec7d882c1211e4484319845b2ec6415c13891b3222211ec24d8afc957738bc80091c905260a6484780c3264203fc894805128624442507d1270f7a03f415882c1211e) (q (ReplayFast.packedGroup 6 0x1b545af91130012413c76786370062566a5afd7df16bd5e9623d877917da5f7cbd29112afbf115422b8e26ad735ae481c57c1af2a5e960048265209d5e56301845517e55e36a7396ee815747ac055576d9e66097c78654119cfa097c768410794121b54a088106aecf00c4bb6576582725b12bb1d6c90ebe2efababc6330c723feab84d527223555a63018ba8a9f354c4a7c8f3f2e120b5431c8df7026e116cab45749a2263fdc1358e249923001464882d519e15bfeb7f8b58ae6b36e416a8df6ae435c8478b82d31e415c8616f82d9205d5c6e30a873ca107376c714904b853237da7a9cf731f9e0c747a94f7386360ccc7b94f2d9e5a412c16a9082ae133ef47d682d51e195a86b50946cae0f4ab488a493d9c5238ac49e8e26910f3fec7fe8ff91bb6221c7fa56efadde3fe46ed826d1fc15bbeb77826704d2389aa07c7d30e4a5b3456089c3281d5c0eb458399153d5bbe872826b1c215b8e88e908905ba3ccab61c5c10b8e4b8c6cc950700ce02b40cd84752c515ab655a948b15815a968418ff30532440aa07d40f2b495a86131825f1fc159f6098813b1b71586e9e18e90ac2b3b5474f82dd1cad5836128824f0c2a004411b54a9a6ca07faa00ced51d220b5c74f535780920fa403394b527791de6a528b430ef2414a5b7d357222a50047694b45a21a3b3414f9084968752944fa82652236128476849cb96862d044018b44906b1d349b7877b252219945b740818102272c41a8b58a8eb093c128828d2c221854a3a54a78cae18e433593a7294d2ad6a548ab4abff4ff412f95fba23a0b8c79955c99e6a395c1528f0cab533b341528ff4ab433fcc8819575854a3b2aa99c24f04a2006ca99553fa7864ff4152912305c63cd2a9bd3f920a554c693d9052aa4f3fe414c9088a95352a412f82651bb55456891911b1ff6422c71490530c725312a7ccf3514b33c3414c8f20940f18e413595311899244e6fb88c71b7102064898a07010255d452c491380fe01ecaba8912a9d737dc71582dd1b71534e16b8deaa9533fe4713825d20a134362968d0ca94b442c711826520995096a52942520aa0b4c84654a5a106441416b904aa9472c5c2fd95c90fee15bc255548b935a146cb5a546da0a23eb41349038a84b0b8416d902e930319dc34c893d0c7e3fe227ac4f5130214a2a07d2510cca11042228528a803127488653fd9ffa0b8c78653f99d220a947d653c39daa0b8c72b4ea785a23a9a9d9d1151fee0a9476753a59d2204cc78b5357ac2a127c24d8ecca65705046f552ffa09e37ac09b8f1695832b0482a902f05ba3c5a560d2ff15820b5c79b52ffa11a0b8c79052bb9fea0a6484252ada10e0a647fb528da22e0b8c798527b9f5a0a64817415d816e04bc0ae52698cae19aa013c02726c603e2930c7292b61457e10c86892b49283600d8013015d1de62508e908e57193c39587790ad2457cb2b85ef25fd196e32d878094171d348f54a07941a282c3ff8a06a3df167c9de51c9981e1ffc60651c18ea247aa8dec5fd2e91457e15b9482a23f4c2c0fb4fefae42294a733c01b052132a6024953694272ab40848a128b6302dc2d84b8396aa2d644018b5696cb532c4f34b5d8cb259f2510c86f0bda1f4c3eb95fb26a1286e50d8a21143d2c5e2ba85c70fe12c4e0188086961b1e043bd859b0c9e0d4c39f4aff8ada15bc33293b6957b0324b254aa7aaea2fca53fcc03180a1ffc5ff4a7d94fa2c3458a87ff162529f658b940e94332bdc57a880315f1285e0648d0a93eb369471484a11c4526a68f192510f0215b433247938ef64dbc3a6879322bd25b605680b10b465c1a4aacaf515f21ffc57d48ff8cee5fc2443c459265520d641a895500fa1ffc5b2483594fa1ffc53f472d9aba354429b8ca88e1b294c5288803149d1bfe3968bac8df7115494645678ece43a220dc6450086106c3868b6288c3195432c9050838f18fca5489d281d3116473340e3889a10ca05cc0e30db6038c89080b908c2071c05cc0e90172038c8939121000218cc24b85671c5e539c13b804920ae195c37084cd0ca246ccbd48293211e19e48e1869b1e7224d40a4806312525bbc05645678172038c893912100023b6431980310ace415c37d9119027a5db237dc6e101c5159e05c80e3224e44840008ed9006203a4319849704e2159ca5b881705263ce48478f8f0cf2594a074d12101c640040748a3704be221a074c0b901c6449c89080011db200ec15284972df2219c41b80e90dc227d2000c0011576118671794e7154d00060009001058208bc84786330df638bca73827720ae46cc88886e122321154a6084608df7000480082c1009e125c2b390570df6446431890ec8df708bc84784970976444412382d507723ce2318c05f0cae59ec22d8925124e24b449188c3105a53748ad976706c644447ca90c7068e496a2b3c0770cbe09c4a5b825323663ce402d91112d66456c01b88c9105e021c09b97de800308bc8478679092e0a642b38e2f29ce415c12f94e720ae195c117908f053219e4319869b126224d449191a912522e0c111866b00024ab497b45678c66125ca548c4c881b0ab434497c8878702ec14f80e6845f1a2448040e38172125c894822f07862d847179121081a415c13285671db22bfc01885b11e7252b4b91824729d6444443684b91066446409e80e28b63) (ReplayFast.packedGroup 6 0x46cc42397a9081a1ca4916877924aa15bc2c181bd2fed1de6b33877914411c8e000946d10a25a5c55b8b55169e082451582f1167a26f4a9b80df0e465a5c5a7878b0fae17ac2db8b6f1d9e578c27d894916a12146a3687d300f60004b338ab70e521c9c5a38b5302de60c417893af167a26f42319537109e2d3c3c1932301be2dbc990814d27851c8e370814d2a7d07debe390c483db065c0fb407b80023a9c03d82f12366595c3918a5f03da2cf45c188510dc22dbc5a74723800201ec75382f12366595c4de8b45025a07b432e87232f4a18dc3f788510dc22d7c475d5450c9e1dea428d6a3029a2b023f7cad3175a2e8c34a88508e47595cb6487230dc22dbc3cacc0317fe200c600472395820534c108b6f0df7180c5ff465dacae0bc44de895514fe037c5b78e9102aa2d0a0f6c07b05e2000475387d30d92211c1a491b680f760c40008ea70fde197403d804900c602b4391940f14161c343ca86e10daa049c37d8d5503da414481c87671832140c605479594321c34862820926ba35b460c8bdd072a40e2391c7ef00023a9c03d80492ba2018c05685a10cba28243c085830ef65cac91c41ed847e23ac6b6407b8cba1fbc0008ea7042a01ec0f686e10d9a1b4436a9383024e3cb4328823b0f2a4bbc3868a1916ca08246b641ed80f619743f780011d4e2714a699425218a101c0f68723106a55644fe47238e1a1c8c50c49c5938a20d4b64407b8cba00047538a0912aa3fbc03d86e116ca3244b95877a9e5b1334acd4b659d2237ac09e904e80f7282437f94d300f64be49648723827608246b68e908cbb1fbc0008ea7042a1f4c364864f2e56197402495d100c656c46a29583015a1c8c5b2937116e649525b2c5a10e523a9c10a8b65005a032cbec91e9024d28866028bff1002300232ec0011d4e1f4cb95864f05ea085432e969727fe16dc2f5947326ce2884370877915de32449958a48944349542b7858324e206e44fe465d80023a9c3e9972b0c9e1fbc10a8a210dc23cb4394823b047211ec00880130032197409293310da65692796d51119223a446f5904f027a340e5288a551002293a648d7f304ca36940ea8dca9443000475387d32e56193c55d87ef29a63244a888729144208ec11c80110026049437587790a364012648d7f304ca3a440ea8f6092db0504b6247ef85ea000475391c31a064e94a078ac119223cb437087ef1e7e25b497f870c92db17ec0248a0b12d9503e2fd80492d921d3450587810ad225b29d2c00123861bfc56086e11fde3cfc97fd6b90df6098c9d24d0385263a9c68189c50dfe5b245d48a3d106a1b8436a97e3174a140c889826525fd470e17a829300023a9c3e98abb1582340c37080491e7e56c4b5c86fb0e52098c3b393a514a1340e56086e11e7e340c8298e91205e4bfc6f5904f0c6600c405d8679093e5952681c2652e692aee5698ba9041228f252fd6ff2cce221e3e98729108d14a629486ea804f13642788ba480030004117802702a61baa123c4c301fd009e00082b105e9000601382c1009e0ee44439057211e448479c82d50002053c7178abb1679000616091b32222448489380fd235a125c00082470dd638bc2908ffe910f009c160804f2b9a1f4c1dc91b3110e054c0a7877b08f65b245c18f3f2f825292443c0270f1f0b0417a46fba09e438c1319112804f009c370878f224e415c84790012242446433c86570532097c00086fb1672470c88882f128823ce23c7c0270dc203e40a3814f05e22ad44de970729f2180c5a0434f81fa125ca619397156a420c028834e8d1f167caf092232db503e6a36983080d3297c91585ed0c32521c2e59796804f009cb91905720022cf412f9120804f60b4c1582f50dd653d401386ff2d5a5bfa013c2930f3a540c3e98727004e1484ae58887008a522c07c940f018a1e3c34740278fa61c94393879d270e221c0228fff015a02c40138d03003e019403485a30b8e1e3ca1a5831956e60be5aa8209145560aec15982d828e054c1788ac1137a55a4b83582b85ea0a4c375982b305a1e749ff87d32d2e17acae5888729162b04a368b3cb05b2e0cb5696c8b05710dcb569666935b26b4b5a861d287d60a66258c929f9f430475882a51f9d609e3a69610ad835b046995595829e0114aca582584b6439ac11d07721ce0a647f0532ba656413ac10d04f210e0b5c88b581f80da314a11dc65100ae08e4177823aae431bfcb50d4f52d9154c66788cc91aa2354c20dc4590835537ebef97208c0f1c3430392bb8a16537a303cbef0a062fca2b3d70925765d5c22c915b240224b433686070caa159aa69cdf729a638aa41ac21510690d3eb84953125765d5c32b8459069d51b6a3696a121ca096c7fc581b9ffa0a648465811a21e41341718f2eb01f004430a8252a397472cb4d57e39c4a36940998db8aa2b448c82982e122054a36946904e97a31d9c5e84225926224d48ed91a9122654547de908904d60892a8ad515189a3ff44638f0caa2b44744638f329227244c715493d80da344a443cab5110e24f4886910f2356388a49ecab5044a19144348821127a5f8c88d84592a295f8e4c091792119412e8258ddaa5774aec88657a5a236422414f8ed0a2175f7c885972188b6388a796d7211e59566ebd294a496bf2d7c884910b1d9a413471194a52ecd2d7e23d97a52dfe))) (q (q (ReplayFast.packedGroup 6 0x356c00082ef069e01f488d8083193a3b4c0e29515218a5f1c6ac8d57275e544c8cb86170dd6195c4de82591ff65d5c01d81071c5204eca03844d08b2443425b9815085e17ac4aa41c5937a28f4b9097a301ae48b456a41079da63fec01d911b2eae00041778c9d0dd603244de825900c6439c09287670a2e19acc0a892715a62184a8a96bd077e3d82041ced31aae356417793af0432096479a808304ee38a4873812f0ece28f47c982e305be44348919103082208ec02b86510d12544ca44810725de1cac32d408385de096474f90e680fb00041778d5b275e0d3c4de825906ca32748cb86eb0c5219d403e8277038a017c17e86570c660da4018836b0ece19ac493892d123620b40d7808301ae036ca38879d12aa20d450c436b806218cc02f8d351a662d94a89813b280e113422c90e1096e47821b4c6330cae3b5475d946f15fa19ac758892506c6248c97b42fd80be44748728ed115fa44041df90bf218a04ec1b18401148507168cb8675193a389c6d28e2b1c22195c31987670cd6249c495891b115a07141708e21077e3824862836308020ea20e2c9bd2e425e8c3ce947080fb465c33a86170192460464e93af137a083c12c8e8518da551c32b97570fb62d7c02f8afd2b42285c1df83c51f9e4314be3853f027639f46338c6b18d200d42e885d30a8e5af442f886510ce21a44918891108a2424a6e800d112e2d8c335836906d6184417e845d08b2114c03e875f103e23f4a8881c5109623c4b5481dc8a8f0c5c19383291cd63b5c2a5941522f6061a29fd75718da096429f82a500623324a0385d1089a11647fa84b7085e60542f58a1a8a7f5d5c63682591cfa31a401a85d1280e113422c8ecd096e10bc8dc85470a7e213c7bc835b037606a450147dbaeae195c4de8c9d2a8e465c33a80c904b2018caf48bd1024a1d9c26a866b124a24ac48288ad0d8e1f6cad083bf08023f3c1b183a98752291457243659ab60d3c0008259200a09dc52f86e1177e017c6018f250cae18cc86f87670cd624944968923105a53741b283631d6200c4a6a4eb19d620efc76550df9d765d9c8714f2592da444a5dfce271b723844bf186570c6601843b38a3d0cd60b7c4928e2112460efc97b83631c11297e000834f1ab6401413b82ef137a09645df8a5f278657ec32b86332fc21d9c3358925124653741af83631e4a0e943e9877b0e1a035c50c4a5f94be28f25dfce271b723844715863300c21d9c1718bbea00b0bbc4de82591d0a2f4474fc9bd2b920184bab86570ece2efc33587db124a568449183bf25ee0d8c7e74d5b869e000417789bd04b23a9cbd282771ab6422c7148ed321ce017c3b38e9f22461b8488a845b2ed655fa74fc2d7147a035c5694d5b869e000417789bd2f4a3a9c13b825910aa2d0c20d8d5b0dc225b4843829f1d9d356e32b86330cd624ac456892711863a9c0d783ab062e08ec5a295df08b23b54a628e9e8837106c75d4b439b4a0a7c6fb48558ece51bc20dc29f20ed0d3e00082ef137a096407e8497069e4ebc11780c318e248b437591ad00a2011425e851719da5c8420d88551c51106ec0893fd2a622d0c20d8f3296870b7c17191051ab6544a42acb6d1c4e36e4171863300c25d8a1a7c00105de26f442a834f009e0ee242ac00105de09645a1911b21163cd432b806105aa215443a88bd200a1b84bb29114a00b446c32b86eb22465da433d86c5221a1f7431b90049687000417790df0dc244ac13b91ad01822d0c79fcabb218a3cfcb5c81ef0ece06bc2b88583032e1e0454f4b439c4e37dc6dc8b431c2144ae17789bd14b25d9495650df95822aea802cbbf0ebe10da7b0c31b1f9d29de4168a769e5b050488a4d55a42a5502648c0352a4a274a601cc031d9e04bc7984c03827a04dc72b4bd19fc20a9475d44e585265c1c272981a96db420c1178e2a89cb054c2728cec96cb43a457e90de96bf376c1528da492e701944b94b53809256c25a1c63317a12c4e4018b1296732e0c92a966696271ff45b64afd8cee1f841708b5c95930a4c07b4a3383aa3aea511c20725f112661048a5280f716ecbc94001959201ec05c80011db2449c24c82f1137a0a9406f900130122d3a24cca330ebe2b2403d80011db2415c8938b132002288c89086570c6619ac493891b145618cc05c80d701b22bf424c4b138ebe0a94a53912094ff017c5894a3380f6449c0008ed915922d0c8008b57017243b47c3972b14fd288e76c8e2f017228ac06b813d1672446415686e12e462cf2500d0ed1c5e02e45ab81d50276288c0d78f9514025cac9b087d3225616745194b4381720a9459c82f1305d2b2603d90571592448253fc1d51f29297eb3e8e57026a3692505d2610fa527f613090e6938b21bc39a936690a308d4119861727b11f6e17082df2a8e3274ae4479582823692395c59b0b3e22ca391c5b90fb519762dc9350881b07bc4cb40f9836e265a03dc00100f61c8c32e80f9055a46cc17a9657189610343ca8b82881b0ab48d985fb0e9a609c9a3840d0daa1caa3cac85120a63a4482684a10f2903e632e872300f60004a368b8301f20bc44de9827193a1b54a9095c9252e2c62428d6c9047e35b45f0880317bd1976391807b00025bfc42882ad2366197417a48518e4651b4b7f478b8b764e223bcd4111d211c8e03d80010fa61c8c156864f2e56) (ReplayFast.packedGroup 6 0x446c89186eb09ca0554293814d1c523cd422c82dd174102061c08225000203a475382710102197c12980730042004464994b729ce0bc43708c030fb601a600082170fa6282c03489c507510e06112800101d23a9c04094e71bee19e4a738271296e36e46218c451b4a0a4c32f825300e201cc64982f10dc2389cbf18e250c6628f424f82d90d36388449c8381106e38442c2966d0ece00f4528872b1c45089600080e91d4e09c404094e7137a46ccbd28b43168a11640eac6e116de133423d8bec8103020400080e91d4e09c417889bd23665e94b2b8b450dd60554293814d168611640ea87ef17da1284b0a41d5937a3a9c443841b10aa09b45ab408183aa00040748ea704e2089449d8c3107d211b48f792c901025ba4862446d800203a475382710d0e30c21f4c00109ca03a4753827103aa089449d866100ee0a4c3ce87d330624954b9582fd04da0fa4505805721d23aec87095570cee116446243e9ae5654445198f7c85fb06dc17e90e4844b60c455d96e304da3ca20eac00101d23a9c13886eb03aa019c6548049015a4d5c1f48d990b42066c23686150cc2550c11c960b057a089450441d589ca0a4c00080e91d4e09c47138da50eae24ec61886210cc21dac3438b0d1b960754862943d12a91a1e3438a088ed7000427280e91d4e09c41498e271b4a1d5c49d8661186237dc05d8c431c5631143e992552e56372c862803903aa068c8e595111bda1cac4fa47579c56244ca758883147a208456980d92d35144e23d8c0316de133452b44e581d200042728ea681ef09c4aa286152a0d03a6074908b01ee04b40a7814702a638a479a875705e600040a991150c06053c71481471e6a017409682f10cbe094c88a9567092e446c22d851311da46fc414915b221a46cc7fd803504d6021a3abc05d017a445489182dd09b2044441d84eb917a33d488d40f781ee0bbc07484eb01ed159e13490e689d70b047fd8293000213ac32f94e70dc252dc88d82531c52445479a805b189a00d4135845b026e548a275c2c11ff60a4c6ab8d590002448c88d86eb0caa0da471492e32b2a11d6a838d99033611d46f6436984d6281c3af966716722e0c3ac875681ef038400080f70cbe094c138836881ef03a400080f709cb09c417a436981d226f400080f70d76539c3708b6d12da445207bc0fd092e26f4375976905ea096413a85671c5103a600080e929ce197c35d82170dc21dac0a3893b017e24f413882ef01ee13ac36a89bd01fa0144272952706d2537c40f476b81d21b8400094e70cbe085c3b582f305e2094412980732ace5bf41b4882b23665734a8f86170dae26dcbdc89971432069cbdf8f8729dd20ae4de952720964ab422d8c4b103f2824af08aa68ed703a437080010ed609c4895476b81d21b8400094e70cbe085c128825305ea0084039959d05260b0424b80690ed61f6e3ed89b721891f6e50492c92bc202023b5d4e70cbe37dc6ed8db90cf218fc34d8931126a476c8d494e11c424844b778e111c120c6cb4240e980021bac0a980e904b209c413a82ef137a03f4bb49083092e159a074c6eb02a603a405f948b235e18c6b77983081d31bac0a980010bc60b0407492e32b2a541c6cc80452d86066c23a92c92c162824a8182258fae16d46f640e985261bac0008631044a1dacace849709765a5cb5087db223a3ff4887826b01d11dae000824f0d0f50f48624225852618c4343959d092e12ec290876b0fb64474846910f0c6619e4112869a8fb719dc40f82dd1e661f6c786481f9f7a42243edc26b038d1dae51e8b3d00fe2e82343c2930c62094c329865b0d0e44747fe8a0704d6598a343c2930d0e3ccc7868a0704d62c4c8d5468785260b747de9089140e1d9cb09465badde2cf2318cdf71c4e244c71594eb0cf2220c32a8821117a2604362879d0fba1bfa2f1c6eb02a60bd2070c011191d01f6319948301fa31c4894849700a20114070400180fa449c00085e31db218c413b865a8c6301f42f18ed920ae448489380010d0e43b471780310c6602e412c876b211e0ab44de80d701be501c318844d2d6644648f082f30a2e1b8451e8a4b1dde44a436097c714a91dae14f887a8d0f01f42f18ed9224e000432dc9c12001178e03e91270002178c0a78277008a31c4314d001211e0a6443d45e3a24218cc82b825904f20b0402783b91e72178c32b94c10cda423c492822f1246535c89445e39c5e5acc22d97692231151ea4487d68a7f0b8c33b8b5c88c3160c3b5441193a6017ca9142b781860adc8d643a994922944aab87672236513c768436b840e28121b4d53d00d10d963f8950924e10d3e343858326fd090622c975322b501f603e905320a218cc000825905de26f41a793f91d2209dc14f8deb207240bc3b381af04823c5c64e905508c219ac493892b118622b4aef904d04760c5c1d54241825e3e4c826823b062e178c120882a869f000417782f300fa41446798cf101fa0d3c9d7822f18e21bac9168051008a148425e904d1bd6544c22c8e0b154d0d3e00082ef05e626f403e905324f609dc02791af1bd64e5c0608f3e80fb0004179807c85fb389cbf981af14d50716843947d1d9d041e1b183bf2181020e4e993a72cf501f600082ef069e356c03e911b1da6020c64e81c52a2a0efc8628401020e430413b8e2921ce04ec1b18a42820f)) (q (ReplayFast.packedGroup 6 0x86437394f7275e5c84c13961109e24a342b7857f24e2583c30340ab8d06191a010c0190002008415c864b0d0602ac17997c88cb70ae432586832f910086000865b0d5a006437394ad198602ac17996ff0dfe0084be995ff1e2e180c26c8c08815700043738b95003252b432d86ad0d621aa434182191412240424092510036004c9bf80ab03ee3fba32dc00100321a0c32d82b30d7213d4504465b80021a9c00c868304321b9c5ca865b13521dea32dd4ad0d5e26f434189010c521a1cb0d46478f22424a105c2c328b101f610595408033196c03e800105862d843ab864700321b9c17991b32dfe1bfc23d94a530425f7c55347578dce2e5441a464780fa00045b080190dce191c37f40198cb601f43bd80010586192c10a872927de006434f89a88cb7000403e865b058626f45b0864b042a0bcc37382cd046e46cc23d862900a65004c10868729ee2e0c50c94a52f2a5fca343ca092a221ab406f8a208cc313b47ad8445276d196e03e80010dce2d843148647b04225b4a69463193c627a440189ec81f72fcc27c8c0880fb01f417980fa8bc700146248c6881f701f417789bd00021b9c2f1946901f6000403e85e305de26f4373956928d103ee07d94008c5310dcb6489c329ed178e2f18629000201f417780fd04f24a443b896b48bc718a403e82ef00021b9c2f1982119761c340a094c329a518a600086e7172a01f41778ac10bc618a43a6827909ea1e046468afe8c532b040008cbb0dfd178e21b96c90d5a5ac4a7b4547a5aa495227ac6470ef513967fc8ed1052e422225fc4bf119d0ffe4dc966724e22ce21f4c0010d5a1abc07e40b98592051c17a407d80021b9c03e98212fa62cf203ec07d00021b9c05c82f10d620b241f48b55145614245a743e98ef203ee301813f149d02e64de82f5028e0524a348ab513fd01f65608b3d00021b9c01097d300fa1364bb68f1680fb000437397d317522e9444d92a92d1d008682a911d04be3ff2000c00101f6205c010900101720084890912701f6096417982ef00fa08944de40b9800203ec01080b929ce52dc23a822f1c5e3ce41788ed92f1a04bc5154225854a3b6205cc02101f640041129127225219dc05c86eb07d226f415882f11db228ac06c94aa87d30a4c15282f502a63b62112c0212676400207dc00101f609c407d80210c52449a07dc0fb0042000411294e7296e3ce48768e2f0dc2448488c826d026e116c5158b4d05e2495a112c0fb0042423c01090ed2252449c33c80b900020fa476c829f137a0bc4112875f26ae38bc89086330caa09b4515866b01b24cb2112c021224e0fa476c829f137a0bc48768d671ac6000489086eb044a38bc1368a0087d30b042f140fb8042449c84786790002400414c89bd05a203ec32f94e704a638bc3b683fe81f70084847912720020a644de82d10c7e19e41f4869b092e03ec87643ff937a071c17884972b3903ee010912705e24484375826901f62c0c5aa43e9a252449c14c8931126a476c8d488c71e72051c89086eb2916313471743a9834e32421b4d46f1da107de60197e280d352149c840218042000403482ef05e607dc4908c9d0cb507de01082f3000209d412c8069102e07dc7fd911b21ce38a48629123006a5d5c32a876703be19ac492892711762184b5e8d8f06360ccc8608f91077e5abc881835f0fc20ffa0fbc00100420bcc03481f70eae07dc01082f30cb507de01082f303ee008417780690002250c9d789bd05e609d412c88170752095c008801b00e6038414891812a8e57247428bd116be185c31986550ece19ac493892b10c2241c1b483e90dfe255417295a11fde0efc06b8fcf1cfa0c6cb4443e98dd648b42a384f4875301a4000802105de26f41798259102e185430f86530cc224041488e8517a2004c06686330ece19ac495890706d21e042b88d0686d3008417789bd000201a440b8e8517a21d9c1798a092a221e7491687910a8e0ea410488048043000403480210cbe60a4a6494b70dc211d412994af05e201c4ab990c480430004034881700423fec1b4812d05e24a4c1f3953308da3cd4625911b0dd6055429385251c5210cc13583e922190da60109123000201a440b8ffb05ea0a4c88d865506d213940ead209218900860008069102e0754bc6865f3052599cb7f82530042457a0eac1d50d0e01dc03482f10002205c318468780d20754178800109ca1a1c3abd20915791a1e0ea82f109ca196e94a90c48a275bbcb7f44e5800201a440b8c311b32093ca3a8e2b1b7201c432d82e52d8e388220dc4d9149507560008069102e4a4c4de83e72a66312c236847505ea1bac09681530a4e14940ea95c91d0a10cc20d95a888eb197cb3a446d8c2a185c7338252883711645f684a11cfa09ac1f4d6670ebe3e4a0eac81703aa054c0aa8b5e83ab205c6388c6d16be019ca8380ad015216840cd962919920a9463440e9a5e6265a040c04900ce32a4b6880ac80d3020400080e91d4e09c488d81d505e20fa432f94e7296e324c37082531c52445400880211806116c034870d0a261d44395878087d307541788081000203a4753911b1aae356413886eb044a38a4c18838184da439a112c0671952012423a80ac83ab020400080e91d4e446c13891b3044a539c3708e29222a116c0ea4225937a03a40008ea704e246cc5a280812116) (ReplayFast.packedGroup 6 0x43c604851f0daa56bc1e88e970b6e50ba426cbff0386179c1ec8c110a56162c3838819109a19c4a29853902ca105c58e85a10146597a40cc5f710ae20640f384390206043cc028c08917b158459648bb8b26265a214c599085122b63a393588bbb1f6c36545898c2a4fca09ac4190b1203642ee9737026a4bf446a45ad82de50b20eec8f711f6236c42984a50b5a0772443c749148521e60b28e39179d1ff63a895f68e231ff458d4705a6124da45ef440f8e221c142958589081e4e7a40fd2b909991f6e93f916e8f93069c8cd839317bd1e4e5ab812b811a2c6205cc0b902551de659883fb17c11dc691084f4870f0d141c3476d884a34222cac08d0b2a2c945958b270f0a1db22eec5dd16fd1db65c584f48e1b177c8ec4687a3360e5a314ca530c522932323caa315422a6c314c785261247fc27a456b9b465ccc6fa4513ab222bca27ac5df2c0d13b66e08db304be36c2272cadb162a1b0458543ff98fe2eaa17ecb2916661b0458f42ef8b022fc2144c5df0e0e162c4b3425580ba0a2205cc0b905320a5c77d40198032397c09e8f428257429c75482a51f8d02e6811829f1d1102c631c92c31899008622d95231899006609b812f1dd900060008019004201b405c814904ea539ca838d990cc60bd437386af016203dca1e8a0881ef049cb2580cb09d902e600c8021000204ac36d86e7172a03dc49d86150c3e0ffc00c802101ee24ec00080b918621b9c36d84e50256144c12a8cfd287a0bc42e59499024d03de00086db0dce2e542728021003201b410b82f305de0bf450480f70f2a5764a1e82570c2a198c2b542fd85de26f4179801900021b9c272812b004252b427a929105fa15ae37386db127a1dc499886b889cb04ac0108001295a006436d86e70d5e1a7c3538b95137a15ac49d80b90cc61dac272946908b618a4af083ffadde0ffa314d6ef169915ae17980010dce1abc0958021295a32ec4de82fd8ed625b4a34412b8032008403680010c960b0c138823723665834a5b893b0026187c33182f5029a0bf435c8741025650f4504881f2592442c97c8e25035e438a17ec271058646cc17a814d08f65164325823700a60b344de821729ee55b434382fd1b4a3b3c1f4c45b0c062fca120d10b0ef107de504955b2175008600c8001004207dc03383e904ea539c5b0950710f23664b6686150cc60bd437382b301620ffc12096c881634b24058876d01510fa600c81f70042000413a86af05e9090645d96e304d23ca20fbc00107d209043ed86470dce1c340fb856b2a760b3431489cb16ae1d9c794470d80420fa4323870c8cff18544674629ae92050409c8db884830fa4010800104b21f6c32382ef0dce18a438681f70ad654eca758f290ece0902323c7db304e000437392910fb60fa437f881f0c8e54ec5cb94eb2dc61164443464787d2000437381f70c8d15ae7998e27026e444a1f4c02107d215ac0108019042e000437394f703ee340a120c24101f915ae01080010d5a1abc07e856b00021abc00c82170cfa1a7c35680210db61b9c45681f7149a5b34b7792910cfe28bc51684f31ae228c22b5c0010d5e1ab401080fd0002006435789bd042e19f434f86ad00421b6c138937b0dce5b3433f88c50f9207dc9cd93bd0ad215ac05594692216291a33fc4f524a247aa323c0211fdd03de38685471a05008600c821700020bcc07b82cd02a6053c010953b0db6191c31488bb2dc653ac1358b392cce4b545c1464780021b6ca7a80010db60bcc07b814f2a760b3432386ff2dfe22f445d464780021b6c00c82f301ee054c0a7953b059a085c33e8c6508f65bbc59e96e329d6221c22c8b4c81ef0bcc00c821700021f6cb6682f10dce26f447689070a8e09543148b8301ee11b43234255a9462c5c2fd936f0e9a16e42e5867f04aa0dd427a91eb0f2645b435c937d2d6e0d5212ac25504a2366412784ab0c2a5784008859b26fa1ae2483c2f30fb60bc447689bd000200644838a090dfe5bfc07b953309024b24b7791c11419241e00082f30fb60bc447689bd0032241c31496672dde541c6cc8119252a1a1c72b8ed128de2cbc0878c0a920f000434f86ad05e61f6c17888ed137a1b9cb668019042e4cbcb4c877b0f0255e408c87c90f6e15a42b5909328d2180c07d8bfe91db000437396cd0032085cb0691b3120e151cb058bc511d9241e00c8817137a241c37f80f72dfd241e000801928b2205c4de956d0c5203dcb3348ed8c96583435c867f2c15233e30f86b8918b1a7cb4c48bdadc609aca7548bb91763ff207bd6e31e5209b413494eb01ee600445dcf0d05ba3ef2456d2c1108d090624b84c50482221e8878f2f05ba421242acf21052e3c323b5c76b1b4903ee07d850509f62fba3abcb1d0eae213e5fc880117e9107601b841c909715b42bf9494907713f42848c08803300643edc6db00011e563ed813f0f2920d619990e2905730ec57b4829828a5ad2402ca9f0fdf081c57b47e195be2cb203ec07d1aa91f6e767813b1c491de68898e2508b244223b6c59f009611da3b5cdf7052e376a3abca210832277c58e460793e2278c277c7ff13d9104e0f781fe8043104c20a84ee8033008400080190c8e192c3034647a95a5b34341821924e25842303c6070002006410c802129ee0bccc13946d1705181e00c8001295a5b3415980210d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a72000c7fb000100361f6800c83cf14145234181981e2004605416b8bda1ab429291d111c6173c39180f12abd043624485192ca2506495c400d801a306c0c0810d001a308a086c10d001a326a086c00d15f212640b5800d183e1d1457c85db030228245d6810d234e25445fb9337181905ae086800d11d9043661c800d821a06040068c1c821b05ac0c0810d1412003445e416b801a2bd40068181021a282460c816b2a8217dc1ec87072f862c6a0b5c00d021a30641ec816b2ac64a7460883f50e0e1c420b5c00d030204345048a9d175248241c38bdc821b04340b587fb1241043617390c5001a103c5ee82e7165a060456f894f02d61e14912897b10ba25d49108193279a278c4f385a30bea0f6457a89e10bce070c9fb93290f5e079c5ff869302065f94b798525257230440ab8ba90552028c08683ea85cf05ac2d1800d13c6279c4728197129e0a4c0e685fd279a103c5ee878503020f6494e956326c25b1c0dd83f5075a0ebc1d98ba91ce2040c031817b06a20d3401680cb12421dfc3fd85750e961d3c9b485d104ae25d44bc85d30bde488444585ab0f5e3a6c365836305ce0a6414f8e74881f113c0b543eb881e2fca063c197018d05ae0068af502d60034aa0416b932e003454e88d317ba0fac3c281810e921fec5d483f908521fac4ba86710ef61bf4397816b2aed10a635d86c12c3e30221f5c00d2a8200344cb8a9d24522f745d4838787f24da44bb9253258a58ea006c181001a0e1ca678b32870f0fac4de838709ea00349e687ff03fa43142b0951703c22bdcbf28af308522b94227d23706a25f42214c5870a561e143ff85d90e9248941fd939f12e225d44bd843909ee19c405997d715da524c2278af10a7634940b29622870f003455784f5279a1ffc0c083d9218a1d0c597859108520e9c58d896512d60fd491789190f32221435d8b2303362e241c381492502165444d82fc88532cbc2c88aaf136a26cc37e88a113322c9c0bf9299103213ec2db84f70a0a2ca4592926b283210a40164743801a431455784f50ffe06041ec97e51656161c58f87430dfa0d441d3923712ca2c8c91782aa8e87168cb798b1f0f0a1ffc2ec97d516325f441278b23114a10243a483f926d225c46b7897509ee1b7c91090590efe4fdc17e857f0e822c9a314c4c3240913d64cb800d89ea00340c08afb2f6227cc4f893cd032e0734302cbb9246a2354289d659005913d6462800d801a558c1b584f50a2629ac3ff97a115ca2b4c1fc895f0e09144e27a83eb137a00343ff83d92f42081c1448a8f153e2a1437e980c89eb0034bf2836b245213d4572896714d513d61f589bd2452003439782898f0a1ffc1038a85151e0fe49b4897512f6488405993f7291a2a5ca4884ff12ba2a62006c00d07b20a241b583ab8f0a1ffc94e920907ea18a4382820912ea2bdc3b88af2851300343c287ff0bb20f6414491a724124a744a888bb07ea1c144ba897b244202cc30282e909ea0d165fa84ff18150a2628987ff07b25e8409482890fdd04a65358129153e2a14c068a8e801b256c4b687ff07d626f42d18197034e1d7c3c285d907b20c5c91c9361253a0d441a2834d1ce20fd41d78abb0ef61dfc3a187e512ea48841d393a10c761a443498e9b0d960bd436f86ef04b202e41d586bf115222bc448800c92db0dac4add40512b629ac9148ae512cf1ffc56983f926d2257e4bb9253258a56ca4adc7850ffe1764bd0820715362a3c2c3874907d626f454283f926d225c44ba84f724424fdc54b895d15324cdc4ad8a9492bb046c8d285812609256e1ec859f1476160c2bf9305029211fa4a1c6df2c3d24ae2818bfa8c5318a45284921a6fe1dec1a88b72870f066c9b28387036d244e75682a51f9522f645e8c18920f16ec94748ed93de27b457c97310931235691a8b9b24f9234e9148996919f482455942898f0a1ffcaa78288918b060457d8207154520aeb8f8a468f575f0c9b441818f560604415895b183120ae3d5895b105507860f089b29177161ca7e48a5964608fc58f482b914a060441548a5a5661eaa43bc21b043242f242bc52d0b365b9a402c4ff16511eae4cb95210302201460c45f7aac63042137c39526ee199c03f895d10ee09ba0c0c75f0302253a1b5c07d06d628520c0c18118362be42fb92b3177517de0c08cb8833f07f45984181833e060457b42a98a56177c469419f91764acc0cf818117a5067e50c8181917606040cf92b3165d067ea76818191764acc14988bb279a47542f383d9033e200c2c890c526d617dc4d98b2310ae1494450888512ae257c338922101661eac34882a9165616740c085e92512474491942a99366164440185390552105c07892b901d657f4b7e8b2529262ca2450c6fd2ff226c2442d2d705e62c6242bcb271032213627b84fb0a0a2ca459285a10146488a40cc69501be179c302890d11ae488456293f68bef07f40cfcb2d218a067c2b042a98b161c1c8d88538833f070c45d91d517ba17ec5d482a9033e3044296859d17021dcc2558bf31ada516c5c1419f87ee17dc0c987470a56162c40c86712baa05949b98b832556229442e884903ce10e4087819f18110aa645d91d517ba2ea41fb81c303261d1c4f193cd0bf60f645ff80df0d2a2134296859d0ee612ac6b68b8325562284452888510ba0aa40f382dd0206) (q (ReplayFast.packedGroup 6 0x294c04d895114a2293404d83ab253a075c1fa88f2868b176c1a28c1f175a2fdcab28c0c868b026c3c287e7068a0ba23f3d29d24120fd4382434592ea25ec33892210166338c93383448c37499c3f5456392a2295224cd37f22ea1dea143c4992f620a1c30d97450932308c1ef800109af0bc41f94499850e1ffc24c82870ffe186cba2809b2e9e0724b1389512dfe135c5f0810323921bfc30186c10e9208fc1c688a32cd6158c36cc4e10683239c447969c850f082430d809b05120a1c6118a55179a5d3c0e497ed07be2d6c5f18c17071a05bc38993e511f6227462f8340850f0a2430d809b0b46065c2ed82870db207344a88a4114a628f452683df0f0a080452487e714861d241fc930712ea25ec91080b327424fdc34889bd0f36215cb3c8a4690af1414a4847e78b46065c2fe92950ea21004188811f023a0e2c016885702fa5cba36cc09b0b0e254452093c514a50a1e144861b0fce026c2d181970bfa176c94e920907ea0ba429697ed14a628f45258a430f0a5bb43a48a49266e291c14386d88fcf026c0cb929d260a48241fa81030fce294c5d68c0d17c25d3c360874916b20aa615487e88fcf026c0cb930502064a741fa92090b0e1e149e28a41173a2f0c5de974f0d821f9c1548b468c37082430d47ab8b464f5c04f8095005a0474248931e8c37026c43c85db1fde294c52a922914861eac4c8861b2fca293230dc97b016625d433893cd0b46065c2c38ce309ee48e4982816502f64eac9f2853b0c361bf420b84770afe483243cc5a317362392424d1a71a0513cebc192a309e51fae8d38a50882b16842a885210bd210846778415099658f469f945c8a7314e452646d98a4217a42108cef082a1c74bcb46d38ea255e230dd1d3242514e652088ad148514665e188ad17b107260cb92350bfa146471b81c889b7004400e85d4885b17f4618977b09550e160eb81d91ce50a1e3a792ec8137026c1b542078cf2467414340a58da61b3cad2409b813602943fd8370814b081c04d96f7013610144249209151e136c54f88ad15361d1c2c8899d133602943ed85db15325a4455083df0e124d0c1c284fb25ba1a4454b842d01e2595a26dd5210137081c04d8539088a5dfc54d8587014a061c543887924122a3c55187fb0bb6180c04c8a8515320fe4360861b152e1214b9f8a950a4e1dec2cf86fd0e4a14f447888df09b610e49ea461b8f2214949ad88e305e23e5c17983ad28d63dd229cc207014a026404d8aa3014a2a1c9048a8f15322a143a485db0d820fe4aa493370fd22a5c4ba89770ce2246430d8a9f0b2222b49ca85391535186e3568791101a5dfc43c860124322a6a04dca23040e2124052920915462a3c55086d9153e026c04c8a98813721245508aa30f0a186c54d9209151e26744cd85fd11b22a5404d8a972a922a1204dd64319de1084048809b0e3a1facbf348d99546482454787490bb64cdc5424849814a081c543471187b6000236cc591229d026628f86d90b02067404c46d9823648d4a2845398dfa5232279c74907f25ce2277c7ff17c504a627789f0814b0dac17880a5001a234a052c0a50252081c222ca9f10022a8a094c20702510a265cd89908253003405280010ff626f44cd899d25f21ca49ef935b10921f4c54d8a970b3e1a4406f8a950832141425388d9241e075cab840a5840e191c05281cd001a17f44cd899d150a2a7c5518a8f02521e441448a9b0a5a17acab589110f3202ac35686d9236e2a5c187954925962a6422284f302360daa144ca850c8e2a3c4ce899b039a00342ed836b05122a5caa48a992c3e1b3c36989432c3a4f2a144c3f90e8a164400685ed0d5a10ac9ba8a990dfa1b0499b87e9152a25d44bb8671123214e496b841727ea29e2094caa3150a191c54783f9014a2a7c4de8aa102520f84388836b0dfa0a22323c401129d04a64de8aa107c22a8c54f864712b604a2424c00d250d0296ab682070149135e5d683f917c1029691481cd137a176c4cd899d150a2a8c5478aa10e920fe41f0878526d225d44bc897b2442222c9fb91bb152e1bf40528a9b0402523499b8a98814b02cc9148a8f07f21d242ed85f10a56161c671836b12ba2a643609493152a135cb4e80a514f1135e08184d7260a063c42448d3880a234a4adc3f5129f0734006933292973b243b28f0292433e1c87648ed845a0d7246ac00107c226f2469c1912fd6450a2a3c8090a8d165612c97028487097c1214415882a16522a8d3630aa113d627a922a881f15d420748c5801a471a45ec00d2dd522be006906c859f00341674255826e095203ec12d00f922a61968f72914300c47c748858c66536a3cdc79b2e7521762d0966e8fdf0034aed47eb8b3e4e3a3f2c00d29651ebe9318dc68f330034645477d801a4f421adc00d06b50d66006835886bb00341ae4357801a0d5a1aac00d06a90fce00683f28ee3131451a43a1801a0e823a5c00d2df51d0e006894a857b003415e4707843253c22eac5d5030518ae90f862a8d2715d44b145f78b762aaa2fac00d2ebd16ae00696048b2b4ee4b894551a7725c9228cc19b2fb900a62d480288393562c0e444f5a6c64af2273c265280d113e02394bc885320343be41c18f360702207c5690f010fb62bd8d7c87d717f42a843878b524b9a1a8c57909cd0d361328d1485cf0974af842a9a546) (ReplayFast.packedGroup 6 0x29242f688e30e4a08020b5c1cd0bfa028c90597d7090a15cc21540a581361f7402c88010bb608e424b80a51a06213c60987572c4e2544282810307fe0604a01973f28462382052c2391176026c02c81c90ff6065c2fe85db0b4655b40b5898d1322291c5268a410a0a10640b7853b11e223dc47d93052412237c46d885302064c74525811f051226f41f797270d5e4fec05285b50f361c948f1943724a21e1a144c0df267a227a0b5c09b0fba0724ab6823902d625444e889dd138627242d689d8847322ec0e4809b0fba01643c888010ff6176c17482391a06213c600962712a2238c4df810307fe060437e976109fe10ec0b7935309c108e63ee8239149227540b542398392026c02c8791039a1fec0cb86ad11c608e400b898d270a5c14b2b4239839201643fd809b0f22238c39285ed26c607342fe82018d264dfa0e4c0590fba04a4143405984120804296809b039216840cb85fd06821e442d492630bd6153c02c828906e6125c15493b1131a2904bbf8a510b22120c52595ab0a3658ac99a8a2b047212ac521962f047e3eac747903f043e127c4de86af2085120eaa495bb09f61b04a8c8a4286e70dcc1548a4886e715448d3898c868308040e487dd01360a1c4c689c32412254405189cd13b25524b2189d4855317ac02c852d01464bc431542898b52270cbf68a3c8403082410040fd852603f2100c1c90fba026c0cb82a9250226320e4c2090fba026c0cb81c912a20a244c6834505524c1404d8951039a263410085eb0b3a065cac698128393026c2ed81c913b2274427f94932c4e270c48581032d9507260e4802b0fba026c2ed82a92efe5fb45288a4714961d1424141c98fba026c14389d913a227b427f843b253a589c3c283f502064c444e1416b813621e41a282a9082a05940b5977505d2026c94e83f52e9e0724b138c31020625441b9848709461b041a0973f09fe10ec36c8b4e8683121c5f68b4d0c060d04a0144a397862fbc5fd8b5108320e3411f903c890f2e945d084dd17450dce5ec8bd5173e50b45eb416b92a200ac20a9627039a2ee43fd852502d61ab4b418d1309990aa604d83730552128c4a88486894729449048538890f026c8d3809b0bb6589c94e920902060fd417484870a32169c5e088ad17a90aa61b98345013607343c882a912a20a245268a410946129428d93be894b10fc2f68515230a216c08f811d0a6600b404f876c894705bc04d89510f220734523930f149217b442d880d279e238cb418cb485530d141b982a90946292c5268a3d0d82129452484fb2a925b94bc78a42894b292c51e86c1149a29040b787910da6290c3a483f90fd225d440697da89470aa41a28791039a026c2d18373032e17f4ba781c9253a1054051842d07ea0ba40b284a3090a161c04d81972e9e168c0e4842d01460d142fe85db0a46144c36084a50e921fa44ba8671138e14ea252c5ed094a2d22289c3450bda026c0cb974f0b46072421680a30bfa2cf4252c80d05e210acabe8a8889472e945ec8b51047e203467d842b090b149c9af442b8bda148c9ee86850d1d0aa61b985db08564c8ca4282a9148e292c51e8125266e4a5444342a9868a0dcc21581650f22026c2d181970bb65d3c0e49627253a10b408183f505d20aa4987848517462feca4f8bd6890b0aa424289850bda2f0c5ec8b51047e2034178957d1f6e087c4de44858bda2e945ce8b3d09fe203417885252afa26f410f901885532e845f78bd5169a1b043a482a88857026c2ed8415149a292c5208a4702de524c486867127ca1bf451e97d1110e4cda20ac5a3032e589c0a481b886e70d143ce809b032e003420a8fb5279a0dcc4a8828914a23354521842b148e12140bd94452609121621f85a1279a065c28d89cf288a11fca19931e88571d142c8809b12a228f41fc898b131e07343ce85db08562924339850508321c043858ce327d2169448686bf0d7a235c48e84a3094a24d4c0a869886e7026c1a28fb5082a065c1b991a714a2290c5258a3d0e8a16441fc86c12a921fa452489772a0a246437e92d72e3e28aa1b9c02b01364f347da81cd0bb6121c1b9874502f630ac5258a4709074cdc51e437381364f347da85db090e1d141b9851309064cdca498ba31216589c24288df24bd120e01584828a272e845f78bed2a922f521b9c5db1f6a121c3a28791013617b41b98513266e524c51e8b9f121e24649b993771679144e01593cd0907065c52592352c450dce3a2802b279a07345238ba117de2f54b138b6b07f21b049b981032b8e1fa4b188b4d090625dc11f926f24a60dca243cbdf18162fd4a4f8baa882b0d1404d8879132222f21a2c209050f026c1a2828713e60eaebf68a54850f0d14143880f1412026c14485132fda29445298a3d0b22105452583ab1482453c9048a42875728f404d859d0a5a065c2fe800d02fe588451583ab148612ac11f905703ae3d921d5c59d0a5a065c94a8401134a0eaa20ac785013617f436085591492121c20a45138512026c1a282871412176c0e697ed14a2294c51e8a470b221d143c293371496080452485052f8625c21d5c93b23c90d161438a090136065c14483451842295460b81cd246a48245dc8be3115a2f349e6927d0a250d161a2809b05d20eac8d38a528757026c3f389750ce248843c2861b01350d1604d834512a2))) (q (ReplayFast.packedGroup 6 0x1ad62018219278d1a4e5e380291029189600f808f09b606da311c001220d136e201801b09b503761ed80dc8807279c2018b9b2a2d12462c7944687e30fc44de444b88aa38d2201c99513ce00a44d34311901a1ab4aaa41eb985607ac96e42f588d611cc2c242eb84c649a2124d6df0492409c14e8fca84930a5415190aa813b1d640cd955302c612442f585fb0b3a14b4188840308960e2c82296e704920272168c5eb0d69093610c897c82c7058c220824d0f5e0b4412580a704f1093624881630a5a16740cd96290b820c4412685c30eb6188c310861507de1c1c1ba8756849b11043ad8623033632941c5824d05a20fbc14442d190ba0bd20b1c2eb0f6e058c93185eb0d2613743ad86250c4612440cd859d0a5a1e4418887e706ea0efc357875705a216148b587188fcf1e443ad86230512093422487570b090bae34982eb05e91ede34982eb0f0f0fbc17a476d8bfa43123abc5792a061b7c33241638d260bac3ad86230c421854248819b0b3a14b41c48ded0b860bd40b1870787de1c1c8db469385d643140cd840119490bae2ce936d251617ac3ab869305d6498c26e86250c464b1c178809b0eda26f43c38d6719d60a8414a8c852a7634623c3c2eb0eae1db42f5849127325d743db86230c4a4b1c349819b05e21ab44de86e724c6026c26e859d0a5a269405595d328d2482447a89bd102a03ec1ed8aee8edb17aca87475782f20bac93185eb09ba187c30a84910a5a0bc43728757086626f4bae87b30eda31b44808d05197a338414e8cca8edb5a4c84989fa85d717ac30a849105d61f043e285532eba05e48dc87578eb6189431186df23a200b412696028e1753b457b46d98db23e9c16e8f048db30b8c16b8f0685d70bac32f819b0db10bae175928a8e0303ac2468d1685d7066c0bc87010e161d6c34992630bd613740cd86250c4612442ce852d2a861614332824d005a0bacbb9975c85d71bf43e5875723a20baa3abc1550dd50bae62782f10dd6054c175470b8eb61a4c0cd859d0a5a1c2c35f85848e17066c380c6630db31d6c369c38b075a0e2235fc5fb2cce17f45ab8561163116be79e85af23ee378235ece7d1ff6127c7fb45d780520372249cdaf1d1a09ac77c44918bd6066cac642eb8bf60bac4de951114425d84b3380df043e316a175c6bd05d5026ea88809b2ec10bae2fc85fb05d62e445638acd159e2b2c2eb87451551112eae083030f2214b4ac493190b0a0e2ca668073005a124424997ef08950ff65698afb07fa2aba35ecceb2a563212349c72724991a3eaeb8b8c8d0b0a74783462d8c5a394c1538f108c5b0a8c1508e5c835706ac6e7829d2f3d15663c285588c5720cc072461b81924ebc8c085d08c0b14b42f480f12c81179692d93268bc317a4bae45ad8386599218ccf7111520cbc18c8f4e8213284c084810b156116a694186648b4f37e470b45a59c0e0c846ec44dd8b3a13722b6c3f92af5158e8248d991c3d15468248df304ce3eda2a7d03f21ea099470a453b8c421d3cb784539812e56f2049c0932f09058e0bc8162813b14b4743859d005a365404e817d208d14661ae816106ad144e285949089c7096c6f344e1a04243e41338e4889bb029458244a59e563c7412d8f14894715b4b2644878bc22332241c00122410d161a28abe88f30004863443b8f4a392a1a2cb11161e2bac56c834514dd10b68318265229510ae90481fe882b186418a43ab8b1a14f21c3c251049e188400e831486e7000406e4345a58a0fe445393688683064c90b927685530f7c2714289a50a56d2143c01d16e1026e04d80008473161c3ff93c4841305ec0c081b6840300345c941818092011c1ae40a5ae562d4c0db409b87b626f202cc14f036d00ae21f926b08f100a610480590052026c11c802b04010166104816b0ff600a404d80590ac61b54be3405981364acc04d8029014a0a1c144816b0ff6305c02c8bcd14aa06046e6816f2c4e23c447d810311be22741548c052c6a4c7421c885d17f10aa660b870f245a0bc41ec89bd05e617945ad42898052026c9598563013600a4052828702d61fec60b8059181e295442489bf05e22fe460292bf13790a1e9598c2082d700a404d816b041208e60cb92650ac505ae104802b013605ac0148201832e49944f883aa82d7026c959816b014a00a46108c17179a22b49048be282d708240b541c9a08e1b720b5c02902d6026c0e488770c5907260cb89f313e229540e693cd0c0905ae04d819724ca00a44f88344825305ec47640a5841200a404d8129039a0294a4d8e390b524adc02a817913e230ac52a41298136168c0148197014a4adc4f989f114aa158c60b962724125cc4ba7842d17c62ebc5e6841516b605bc11f812902d62fe2094cb5b179a040c60784ff101a04a426e8c0482535d0c29289bd2a96087c7d740a58136065c9328059805227c4143402981361f7402c88010252029410487fb039200a44c683868393340ca6589e92fd9029610480a4825301643ee81290689029602c87dd0136065c052823901361f740e48059014a05ac526956d148205bc4c8898d0402125c2d087fb032e28f43bd86fd0e4a0a245258cd30f5600545bb42898b0e4f9c47888df09f61b049899304840301643ee809b032e080411cd2811a0508060e48791039a01643fd87dd013617f40b5898d1322) (q (ReplayFast.packedGroup 6 0x3b44de422b845626f211ac293046908de149823684670a4c11946a38d4626f2358c6b113791ae614986b881ff0a4c07f429185260a42355c6ab13790fce14983f285170a2c4de46b78d6e26f2079c0f3137927ee99c83a1264617a48b549f7800243b24fac001211d27ce2e485c30b9e03044218f63036d0bb617689bc8397072c01649ef93361dfa4f5c14f1ec527a687387652235153e2a7826104da41724f3d3f10c9e54a40db48dba3665164a3388da93c303c44b3410d821a3ee47e4831f1f75277614b82de8807000489341eb880607aa302c4030c090936201824c93b3100cb6c49d5880651123d5c4030f550a262018288818f100c0634661880619824e8c4032599151e201854686cb100c1b249cd8806512a4e5c40323792726201911e938f100cbe549c388065e624e0c4032cfd26e62019616936f100cbf449b588065f624d4c4032d29269e20192b8933b100cb8b4429880610a24cdc40324a10fb620183ec9333100c85d45d5880617524cac4032595264620192c6931f100c9c0498d880658724c5c4032615117e201845e917b100c45e498588064c320f1c40303c52606201924892fb100c90341a5880606924b8c403268925b620191d692d7100ca21496788064b724b0c40312c1258e20192d092bf100c91f495d880649f24adc40323c525462019270929f100c8c9494388064652352c4030d4918be201862e805b100c016491d880614942f4852d2c7d244e83491e70532244a446c88d211e3ab41508fca922306bc87348fb9baa3e9c1308fba84bb0a9c7f58fb304c2379212dc2a304ba386412d8df084bb099c12e904291e75c34bd348ed91da0a8c6d682671d8923b66d08e7504c239ea474c8e920360a5485048e985460a747e1489f913e4eca473d113054e3ba244fc89f05460a9c74144e189c2239c134826b1c3d239e9208ff091cb100c0a780f1300d23860a7977691b71974abe481f8806207a0c1c183030e0154bda48d9871a0e6c5ef48cdac9226f206ec31701b922a61ee8af8914f0a8c1538e7a8f7b4c8475346fba0660e341cc8a8e8d672824112406b880615f42bb806b23ae36ec016436b86d65502288d68b16ad0bbe1778d4c8a1f2adc1c68ae487d30fa49728ce487d30c6c19a8d2a85e33534675831b1a610bbe67583351b390b7e16f8ec706523aba16fc31b066a3ada16ad02b052e3c0a123cef920420a5c85241e9a83a27ac0f49176821b043483f831b20e5043619a832920dd009e17889bd021a39ec0138fbb0d960a6c37386e51fc23f9c7f8860307e61f2c9bd8ae1183104360a981471fce3c2c086802785aa3fac17893af137a0bcc6638cc5048e3f8c0138e7b054e3f841de83bb07e617443e384630f9a3fc41778fe7029a3c2c570877b05be2eaa177c49f0df5009e17982f102a6051c7f38f0b05be009a123d3af137a331c6629513075e3f841538e7b029e054c0a380c3290637647f38f0b1fda50c47f28051048d0b5637386e5295a3f9c7f88f0b0ff604344548fed004e0b947f184d909ee040c17893af09e21baca9d83af1cf63f840ec8af0821b0bc44de82f31f760bbc7f8850f05ba0b547f68fab0db6539c7f486cb1bb204341f4450f85de3fc408186030a223fb426c850e8a230bc44de82f30db63fa4365814f1bb2116c453810d1765143e1778ff10c063eec05e812d1fda23347f486b3128a20e447787bd0a1e14446ec8497089a1154baa8fe4919b0bbc27b86ea85df3eec05e82f1137a1b7c37282ef1fda1b2c4a284d905ba053c41c87bd1bb1009e08182f109ee4ebc45480271fd922a617889bd0db608bc36f8feb1cf63fc415388a91fc20ebc7f148bb88b618cc27348a985e60bc4ab482df85b23eec16f82e51f5611d47f642ef8dbe3fa467a8fec821b054c0a7847b0cbe33146638fe705e204341778feb0b32319232fc2c1236504360a38153029e11ec8d98f0b198e33146ec8fe913ca113417785710b32167c086865f1fda1b7c570930522e1197e8d9805109b2197c5bb846d1f7602f467a82dd128a20e43de465f8806331c6628051025a085c24b84b309865b4c4cb88e925ba2414a898cf51f750bbe177847e821b053c0a9847b0c9a22a44f2810d1f765e84a99410d82a611ec32688a9137a0a747f0800d198e331434888bb0f821ee43e6916b0806085c0a9847b0c9a01443758c9329ca197c00e844323e257842cc941516ee0434b0086d69177054c23d864d115226f414e83f31fc122a616082712a3d104601a825d0821229e7f58fbb1f563fa46ec8f6b1e151546a0983ad25c1138e2a888a704c2138a453ce1f04ba3fc2451cfc705423aa2446c8a3052a2232451d00105363a32112c22520023a341539026844b228c112912691470a8c1508efe913f404c1508eea913b227444f90b9065643ea44fc89d066e0c7486b489d9f423ddc18f8f82911f0cd419f8f82911322247a64887910e3f22444cf59053e398a443d025053e3a2a1bcc379064e0ccca4e829920dd0de61bc82991ed20c6c7b3487799ae33642e848539faa405c18f8fe69093420487e829f1d9120ce14b8ff08d5f1abc4de41e193c607843f5c029134507860f089e28f6f086410d87b68fd3462c4de47e78dce3a9a3dbc1cd236d1d5e4fb94611eb90c6618c8f528e3322244de456d8e9215b2383c5b9283d) (ReplayFast.packedGroup 6 0xa1444b86691f5209b44ee4bc18caa1d9405d863b093e542c498893523b624a414296bf0cd23ea44eecdd7089a5c42439c2671fba3f5c3b289ab058e12bc0868fd90c761b7c3708a7310a61e848bc893512525afc1758dd729ce3ea2418cbf5106112be15789aa84cf27745e689ab095e0b1c93c831b066a267c1f482af021a02ec4398f271782383c133920313a52fd68ed96ce978321ec0318149008e0c6c19a95d119f206cc0da844d2efa40dc5c78bc090e70b1c93c831b066a21cc1348bc090e721cc57182dd219a1b8486d49dd93560b14257c335063626ac4cf89dd28560ee479383e9062e0fcc3c88bf524f20a6460190730f8e030c1dd82bb045e297c4f585d1095e436c8658e0f28624332601c7d10c022fee2f58ac697eb267c4d586ad059d277618d833507d226ac5e689dd054a41cc86b8bf50d061eec3e78aa697f32fe419a831b1a592fe6673831f19812f3616f8bcc97eb26bc1f982c697e32d143738c190c06214a5f1cd490652331a5f0cc4b16452f7e68f8d37063633325ecd0b52d5e59ca2a8c55121692f5e2ce975d2372490a1c3c375070d2f469f5962516d2463a5e7cb2107324be25e6ce79063e3a2a1e7c455007a18dc1e74bc3a96a41821e7c49d079d2f0618d833521a5151600e80110a8a1cec2d18188977f29cc5904bbbaa922bc22accafb15f22bbc57a855915e113be5f084ef17b92ee65988b2d0ffe2cca5d9c99f16412cd628284fb16691d5e59087cb0f8a1d5a5d6cfcb1ede0cfc8574babab4e4c3c0b78ab285d30ba46084ba1808e468ca404b95929e0f5a3abc7571fbe2e5486e4b9fa26a402419f8f98973b40647ce8327219d2e6e80c9153067e3e725cac33f1ef5079e62a850903cd2e4e01481fd164d078e5c981e321892e4e0f18a6692372c8c55788ad165d1c2e046870a8d2f246c34b41e383c20b1417980fd07e607342f68b9307722a6402881e297274c140cb836a972359a45ff4b8ba0f643dc14f8ec297032c84b2383f3043e20345b6802696ff1b94964451d8dca3fc20bcc179005900ae05185a30a3a00aa5b8c21f004d2dbe32694b92c660bd2590c00d16422f1a4a4c9490b965d325b5c5df23752c860068b6b164200a456e4b6b83be2daa5b6d7b70ef52dae0068814964300345904b658c66195c132866c949b29348a14b5f94d62b741c78ae4838307045534b59a36e0f4c20090b4967b262c0f749718c3e122c4b844c7898e591a511c99b1a19131e29282f31406288c2639705059a01ea263c4c705e6280c29286652cad288e1798a03098e149410a81a1033a207c4d3866596c2055a263c2f3098d132e332862e898f132c59e84c1098e1a84358864b0bda16e408d8525046a2a24581800d00a6288a59ed647167a0bcc5014b3d8a4a2cf20b5c16b18352d4634486d68997591c17984cb002a2a242928a03167b051c2664a898c9608dc35844cb85e6046c08981170a4a085401689a70996014c02b8049167a122c54484cd0d5a284c0068a238db61b945a88a230fe12d465a6847b16a22b4c5788aed15f61b047274b5182d60e147cd97f317e6115488c4b4d92aa00a446a8c1a968b1b943bd4b4382ee4dca265c215005a269c2654b3d8b9616e402784cb80ae132a59cc0011ac52c6e31b845909cd27ee75c8e7306563c0a48ecb272b3e2ffa0cfcc1b0052067a302c5e9292e147c2449419293217e44a7891d0c0a49d2149c29313f527ce14989f293d70a4c4f549e78526279a46dc29311b51ef614987bc91a70a4c46949bd8526519a479c29311e5186e149861a85a30b444de424d849a26f22f2c2930bc9026e149809a962b50344de49d993b226f2144c28913792c4e6b989bc8c8f0a4c323467f852619fa314c2930c512c36149935491ab0a4c46a4b0b85263d8a23ac29308e92146149885088db0a4c23648eb852623aa582c29328c9038614980e081570a4c0554b03852654a257fc2932a3d2bf6149960c95d70a4ca994ab985262ae2507c293141d159614985648f5f0a4c3d74adf85264ce23cdc79b13791fbe3f789bc95b75b744de4ad9a7f626f2240c29309012b5614997c8959f502c4de4acd85265a4a565c29324b12b1e1499608958b0a4ca8e4ac1852654ba55fc2932acd2aee14995f895630a4c6cb48438526210a555c29325a52aa614991ac954f0a4c8494aa3ab0e26f2550c2931ce12a661498cec952f0a4c949468d85261a3254ac2932f592a3e14995f295133c6c4de4a8785265d42423c293108d231614988c487730a4c1dc4a858526551253cc293298529be149976894bf0a4c9024a578526496a2fac2930be92956ba189bc94a70a4ca354a5185264ed2526c2932d55292e14993ae94930a4c9ed4a47852656e2522c2932bb9290e149957c94834f244de4a3baa0626f251ac293290528ce1498c9c945b0a4c9904a238526515250dc293272d285e1498eb494270a4ca2c4a0b85264fc2457c293115d281e149924a940b0a4c8cb48638526218a501c29323650f9e14983e6874b0a4c1d24a01852646024ffc29322d10b0e16189bc846308c44de42c7858e26f215fc2bf13790b2e16589bc87df0fbc4de42c1858226f2162c2c513790b2616489bc81eb03d44de42b9857226f215ac2b513790ab615689bc85670acc4de42b1856226f2146c28d13790abe15789bc81db)))) (q (q (ReplayFast.packedGroup 6 0xd1c6938cf706c615d42bb838906a615cc2b4847d0efe298c6c28277191e2d2a67fcce508260d4c2e385b5001a1f6467983470aea15dc6408c6918c2318c63e8cfb0f4e001440b838918ba0d8c9068beb0eca31e2679cce10ae615a46794cfb853a0a6c63e4cf388fa053c07e41db98fa355c0ed8cb099df31a43d38c80982b3054679872d14ca33bc1538c8099e714b45794c158b8e16d43ec852d196633bc60a8bfc99df1cb453282a718ae14dc6394c158a5a037c60a83e118d132ce6598c8103b6357219ec33d19660cbc6a3433d86620cf46534ced98ae32041958c6099cf32c46c6832b1a4d339629685332d0e104e20985690ae611f2209c5c90ae615dc2b4804904ee11dc0aa95812ba2104a670c5210ae615a423b440d850233842e485bd0ae615d42bb856914da1032670c569218a4d841b54cdf8b9215dc862836b03de2a84ac280bf15bd315614a8c58979b30ec1508f069103036c44042df979a0b7c73d459798aa165c5834cd799d233ac2e84ae195c233048158767203d33063b287632041146665e851902c2309e4d7869282573f34660812a91476004451829b052a3a22584cc2711aa2c2266ac35b1ef21a4a664c1af218932f61ae89530d2532ee8038edd0542440a65cca4b13b628040f44ca98fc63a14134826d1b425bbc1538de4994b116c22b8ee2993b439c14f8eba94c329847084c9b88b2456c01b97589927391c713829d1bfd125608d8627092932467d582a11d1d323e6a0826319ed3086873826320a5300e80882a3228d29662bb85730a66300a47dcc212d491a167918a5905461a1212dca5b156a096c63f88fb04c20a747d94c8dae0e322e645829d05463f02645d09b052a404a63fcdd5053a3792342c6851e450e0688d83811c5131ae775829b2135215642a8c3a98cf192c029823698bf317c75282a72141317e14e829b1de5229e83d90e505360a5476182cd1fd11f8e45387e298ab165c06d8a1e989f429c89182952045312677d91230542408a622cd5718fa0a8466f4c3b9caa394c14a8e569873292ca894c2d91d25c224a5c94b1dee3b0c3b18ef89297252c3b097b28eab30b43aa4c2f8d06192c35c4c2d844a3a143b388a7914e3b141508fea8eab0894742946f0ece1d52490c9211f0e43943b090ea84bb097455a462d8c5a5722615c5a3277910561198235002a1052610cc21053a0a548034c219f7e0a8c8484c1f808a01340db48ed8902004cad6425d91da096c12e467da7c2146c2cf9223009619f427a9148982f1b542a34bc780522f1a349c69315b9303e0648480909704b407e4661ae9a172c40586d50a3e0544b51884b0cc12c6e970802c8a9f01dc2a749718c2e25c24f7c1e113dd04260968108939b00dc58d48a984c63e2a3cdc0a32cc11bd61ed88a88d47231416345d58d461e6a10dc21b0dea18ba125c1e10ba9020612580808cc319844e64ab995720ac254fc64b0dd51f262dc95ec8d0f1734372887b0f1613240288ac8872f1a1c3e4839694e329c45694a8994062a2426647c98f922a7a5e5c3e107b62f2a606c6e51d4d0aa618b82a8980b025499f802c980701d4016486f90de26f450984cc94c3386414e8df494b7608c52d8fbb054641f252dc295053a3faa4d5d6d5000a355c14c8cc88f47171c2e289ab14b6354a21dccff0f4610ec72847a38f461e9c7264287a3060a1c1e84a25944a298226dc4db2ce12fee35b84cc97e300a455b4bc392da0f525e0cd27063a32c2558caf7149f30642578c3a93bb30b461785d09357361c6c285d092535c3c862489782de21ce4ef8c108f43069c4cb469787220a122cacbfb15610fa614980fc850b2f740148ae4835f293c0148a148257267c0d78267062e0a140a4812b07d21654ab792d88b2b099c0d782850256265c1f4c149133e07840da80a1130a0fa4b7a8fd1163214461c68b2287d307844cf81b5130a023c05080471afe2f0c204412b84ce06bc142815510a63f744cf81e107d2136c0da898502560e6c60c8b2f0c061c2a095cb570ec604aa26dc3170b2a14421f4c2f3050b26ac14283f326f6099c7ee83e922e612be60c802915ed0fa63b28fd6835f06bc13384af10a6375c142899f13560c5c1f9879107d217b435682931d36292c26743e981fa2f3409e9815142906be4d581af050a0fcc3c88267095e214c4cf83e909b63f643d087c715621a5c74d47a193560fcc3c8899f062e29cc6018603179a127c5ff44db8dca29cc85b8bf0835f099c25788531bae0a144cf83e913560c5c0f083f30bda1e4434b86ad1fb23a6c0d7942b09b625b20d7c6911d36051c3148f091fa606bcb854697850a26ac1f9879107d221ca257c317133e0a1444b8bcd095e1a5c374877b216e287234bc267092e375c7ee86e70dc21ba47ec8fd7216e3f6c539863b04da195433586770f421a5c49344af8a4a12ba439c3af03830eec0e044af862e26ac4cf8285112e2f344398267095e0ebca0e8fd1164e037c557489782a62b7c07e932318f612ec2f04873850a099c43980c91fba267ca56814d1fb2280456f8bcd0dd21dec85b8a73143a1e844718c1e90e70534257942b143512be3738e9a850b26ac14282c517990a1613384af021a3f5c4398fdb0caa26ac1638fd91fba1d9405d863b133e591c43d8bc110a61ba453987a122f224c449a91db1252) (q (ReplayFast.packedGroup 6 0x30449442fb8b46271a17cc1b706d50b4e1ab869284ff23645ab8391169109f64fd829f22ba43641958fa284c741d47b7832b215d083e2f688db0dd221ba0b4d029215a0a5c780416797e22d520aec26304da374a06acfc1053e3a0a042c6cb17160104042856b0e96035474e829d1d75035614f82a720ed021602081670d9600dc22c80d5041e0a7c65682a7205a232483b8271105e00345908a95046a3da430a893b1e3e04bc02e815d02d20212107ce8f1d3a09c414e8ebb001a08d4c07823281ab01040b38037081618cc107865700be47b406a975b04fe3a7414e867905a609f475d8ebd16420eb417c8eae84ff01040b3826508b20e2c5b241678d96059c14f82a720f2339483b41678d963afc74e8ce5053a327206ac875121211645b240418d9641f47628211053602ec8738b210e9633942b590f108b200c42058637008243ecbdb8a0b04b209c47c1904300be09fc43680d51186059c20e427f80be195c108975b122a0d7c13f83a521720be617c82fb25b5010614d90e719ca43c431b8b21001a1bf41c78a95046a08cc7c1889d0c2a0044020841511820d7c491975b04a6410a1c7c4590536439c590840b0422096413890430cae0e2c337870f0e0610744608923120609fc48a438b88b2249c49688c3105a456c06d8a7e867b030c07f431992420c0414e8d8b21461d8c852430185021ec487d876121ed0a06140915d0eca4562140c7670ec6455a122c3191ee1084e3898b6a83b7018c0164189ac565ffa0b6c16d132607f44c1416d930e264c0148982811317c43a483f90ffe4e749b440758826076c03a8277029e3ffc8d740758502076c2e4857700ea289c044407583b6013c296853303120d1c03a408983b60b04027816d011233ec140852d153631c40d541db882614b4459816d011214b42e285b509a22ff40ed85c70aea15a437086e90fe21e0410988731b2212846bd42138ad215d43c0852d18c6320c63c89df0ece30a20edc60d18e631f424d8c74811302240b6cb61081902262968533011205b40ed80890a5a104c45985c70b8a16d4109824506921f6418084d1182a0ab4002852d082622cc1a4872d062e0cf46408cb31af20e262508aee867b19e4296841311661e9c31d83e517ee22c445c91db10425b3c34e80bb083231ca180c2130a5a104c4598089048a0d2439681db042a013c160829d000a205c0618301150a29640a382b68603030c40b82c1009e085430b8a0513d62962122c52d082622cc10985b5048a171c04494e30fae193c298880d0e790916396833d0d25084e0ed80890a5a104c45985310a6615d42bb800d057e33ec1da83ad062a00141c5829f04e231cc62b8a530a6e32020edc0890a5a104c45985310a6615d42bb8d41042629941a48315048a076c36982712f6d076e6588d57065e076c56e424595560b02109c52d0a6605b60298347031502260448d411a4e05b459082bf17820c7c5058d8c82db02246938d410a5a104c4598d770b8a16d467984d10aea15dc6ab816d000a205c1c48cf706c6084c0ed8ae915cd084e40b8cf7071e35041b182ad042614b420988b31aee102c5058b670c821bbc1808899103a21c444982450cea281464b438f8cae3612122ccf700c209146478d8482db17242e3929a811333cc2e485c7011209c440b800507aa2c8415f8a952f6e0a7c67640898a5a14cc2bb856902da014c1c787a3001a02223d1c5c90b8e2fac1c7816d0aea15dc1c485c50b6a14b420988b319e613442e485c718ba33c467f8a0b06c61f644ee82a71aa2310c2508be517d211643d149dd8a5a104c4598c7319de2fa420c8be6871f05b42ba8577071217142da852d082622cc67984d10b8e15a43a582772e561f641c78cff11e62d2c5b382a70f4e298a1c7c74b19c105b667985c90b8e05b43a58b150c9e5ea41ea416d8b8a16d42968413116633cc26885c90b8e05b415682bf07a905b6ac285750aee0e24296841311662774590838f1a76318c61f8ca71a7a128422c816d15490e3e534838f15262a446304a93863a0d8c6514a918a5a104c4598d21187a348c2508459154929a62968413116629a4549816d063a2a446904a938a5a104c4598cab195e30cc250845917c929a62968413116631cc62b816d15212776ac285750aee0e242e485c70b8a16d462e8cf119fe0d8c53496c1054e315c0d689dc94d314b420988b314d22a4c54880df18e533fe63182a71a6533c668e82a718c1317667882a718b933ce10a85c90b8e013c160807519fe33ec1ea881701860ee452c40758582013c10a85c90b8e14cc2b9857707420f5467988170186185c0168a85077201d267fc2c12bd60d6450b4cfb83c61d0a679c5c90b8e24041ea4b158b6a172429684131166171c2e284d1182a2faa209ccf30826280c29693670b8a16d432f8b1499e7104c29693670ae615a413b852108fd33960068a57057d2d9e64082a71b19298e6408c6118f22d9c62e441399ca298c2098347001a33862e485c717d70ab41ea4b6786c61d945f54b4b8aea15a43bf8d511aba34cc6a98c6919e212843b2826316cd298e2b9856908fa2d842b4857319ca104c1a9847d04ee15d43bf800d19c233fc53182a7053e35446ae8d331aa600142508765102e2d9c1318cf094c73394679800d1aae298c67d88170009298e67284131a82) (ReplayFast.packedGroup 6 0x1ed43e387c1001a078459087fb021a0e8402683b12c4e117c3128a63231a06fc429896d0b2a168cbcd870b165a2c94179802709fe52ec1cd8c0a876300340f089972c8a31ec59e43378af2337461b847f164a116c66c410d8f822eca070c10d0f6a223c1d88cdf01fa0384862836b2f3650a4b87410d865204343a587fb0f8a0be4029800d03c22c841ec87af218a0dac09590bd2412262c04285d722f60e42086c12b0f82010419b829f16420ca408643378f822c8444783ad05bd0ca61d6888e82570ebc44740d58f821f1402080d50f8e1ed4095821d066d04ae14c812b076a0014bff81e30eda210a095c12b01862b7c0f197fe82570a6410e810d16410356590821f02560ca41d68147283a0352194c04105322c8410e87c1021a2c8410f826682571f1410e87c1164204ac1da851082571f1410e87c11642087c09582678f8e0ebc65c80d585e652ea020c7c50f6a1f1c3e08b210082035413383b51a520ca40e042679642035413380410f8a1f04288c887066a1b2a0c1c00d2f42061c0c185dd0a86526a194cd8d0652349a19bcb21111e0eb41d7812b9d360ca444340d580820354095888e81ab1f140208a6704ce00341ec87fb01aa5e844cb85dd100e175c5af8fea81ab010406a812b875a04aa06ac7c500821f048128b21066e4a740208a670f8a099c734901b0f82409459080d5029202840da8f11297614740f285110eca418459740d5a53a010453387c504ce39a47e2901b0f821fec6f28b1529765f543858b1905b23c440a680d513ca294258ccd3915592c566f2901b04da3faa533c041076a04aa447d0c5253a0daa133c0410f8a1f04133888f1642409419bcf59066e3faa447c7c51642099c4478a6695d307841b58997075a2782533c7c10f8a2c841338fa1066643ea133c0410f8a1ed43e387c114ce04ae59087c50f8234a428e826702564092573c00d2c8a5d747504a67809a0e840069817138e47d41db83ad0a864a7452f8d6b218a15e46c383b914de053c64c8d8108fe31440f28a5188b62c924e3c00d302e5d748fa404195ce0bcc02043eb801a0f6457497a1132e2d7c1f585d68083431452889c70f8a2c8400683d90ff60dac94e920925660ebc2eb8041101a0e42528c7b50f8e294466f8aa9218a17f48b54a518f8200343e28ae7138e2c545288619009e1ed43e38b2114ce2c6407f8ac52f42265c18a85fd19ce45aa435c05f10d65d6a58cc04f01425614a9a8acc94cf131c5334b15801a1ebc56f800d0f5e218c24b8a57162a44fc574812d04b2069c05094a11c952c56006804f0f5e092c0b08a5716422c54878831f21911ebe63d87af26452c56027800d10c6092c24b8161162a2ba40968259034e0284a508e18962b125c096825916420c7c57481a7014252847064ae9898e265a4e3c7c10f8a2ba43e087c522ae2c8487b831f138e4342574d15716423e7c19b90f695cf00345658a9515ce105490480f895cf2a543e287c1113a2c8256bca6b00522a72567c4af24121a5a552c1d122d617440678912953714b46a54a9396420bc46c98ceb076a3d42176c1671ada00a450a417d85da52ea0bcc17d02f1264eb23836a888b111454e4887910e264c14b82a521512a462ba81c094ff0d440f7405980b25ffa1c8caf707222b9231ec03d0c7a12848e6432ba1e63dfc19590b293af2f4c57b4987930e275a531cbf914c529a61cd8b1894cb2c84862891b8e16246a531cbe31a3528765aa8ab702ce53ca472c00d264607841628ac711ca2b7a50acae5047e2b4a4fdc9b1164e2c9459586731659277ec058a2a93bb2f2c37a8adc82570cd418f812a930f261c75b831d1d8d261e19b832b1d5d09f62e88cd7067e32d2131c27d04c503566808987054a03524e3c16100a60c5c8c8818b0f5e0fca4c9ceab05323bf24c3ce831dd60a647514983a1fe1bc4b8d4687805a033470145f58e621c840b1862e8bc32e44593451d8f222c840068d431a823fac3e087c721f6223c19490b9076a05841db86cb14be1654a2b85e123e50956013825513065ffa12ac027198e33143fd86e92ffe095428e8a5b160a03f448080c30bda1a1c4b842558dbe3fb401386e91fce331c66287b50f8e17d40e08f0b0d963eec12a8abb161637624c1c027198e33144c1800d0f22261c0e086cb07d2078a0e0c3af076a07024c3c7cd0bda2b843bd80fd143a39ea4c1c7e3245a03f22fac027198e33142fa86cb0776186a2faca9901fa17d48be492996e25ffa48ac2ed06d5240e3fd8a548fdf1bf43f7465d959e1adc32e48db89b20b8c5da48d980e601c4bc384aa91930b54857481db02a2072460c693108e1bd231bcc4f0c6e0a741518fc6913309141aa86929077288441d8d029127420c63f82a3052a3802438c6e90dca227a437c83b17fd207650a80db15dd1ffe77c8e8d04be3a623d1d01905423bc23bcc77918451d8e59c8ce905463642396c693216a0912389c0fd245a2822381d1272232444479c970b1c5d1bbe8048623054644ca369c1cd21891b1e4a5829b1b151ace6d1829b1be91a7687e82a71d91147628e87e28ceb00047fb86e92001190632a85030a162b5c3634637b036313a306ce911daa23fc769456b997615ac15382a31cfd15aeaba8ff28a6f0d1c0db441d901e1aca206c0c315be32f2205c39505090e962848c18871f))) (q (ReplayFast.packedGroup 6 0x1042fd8a910fe504ae1f981dd0f9a292c1de83bb076a2c84006812b299a0704a0a82912646087415a832b912e5442095c3af149617f463783fd03ba2c8419585fd18b6037c095846312390cae10f86bf05e604aa15acc5719620a9464f421d80822c84af38543154907de0ee81f7056a0fcc10e800d03ee0ad41de804111da180210ec1f7056a003447681f7056a0fcc0068a57043a0ef41da83af00822c843e885eb0a9e114444e874b102e06dc1c187db07f60e24195445183ee0ad41f9800d08a1153e0fb8fb103ee0ad41f983b5001a2c844c3845193fe1ebc14843fb96420f6406f8bfd28c6300216fca2101be544215dcaef15ee114457941f783ee0ed41fd41f783ba0abc0fb8617076a2c844cf83bd008200341f9944d26460a420fbc041075e07dc1da8b21133e0ef40f088e313320aec510951101be0b7a0fbc1e1008207da2a1c041164234bc6748327196914a653f858483bb14a40ee453182de0daa0eec16f06d62c840b781dd15ae059c1cc8b808a5305bc28ec2f306d514462728c188a1f09fc5de8b47072a2f22272c029102a07f45348b2e804300d401044d78ade4a82268c8810b61132e0118a4b1402073c2e841c5838a31ac153829d1d45123e55b839515c9121670b845721dd0fb6a7b88090fa50f5e1fa87970ff10e362a7800886c30104270431fa9ca4952163d7291bc1081e90481dd932e05be02092c9091e00345ec816e83875abc2a8416f891e07840b7843d09ae081a0b7c16f2c8e081a0b7c48f07da00341f987270f9a1c9438d816f038601641d093230995070e0b7848f07e61ee43e687270b462394a8d416f891e081c1f9871b0e4a1f2c3e68727001a0fb452982c70b46078402093bd133a0c7c1dd83af14960a3c94e8463038626dc346816f18dd070e1f98b210aea2f7c0b7d57903ba05bc0e1431f8b4601041f68207001a123c52983f30f964ef439287b90e4e0b1c1c681e116421b2c74d850f063a0c6c444898508120f5c734831f0bee0d84023848502de2f52265c5a3001a0784020886328ae057c9de89b8871b168cb7942c780824b22103c5a300824ef41f682c707e6081c128893b252a2332103c48f07da081c0db972b0ffa43145908167050a0bb41c68fab1bd209ac6f742c787da1e1a103d0c507da5ffc15782c507de132c664800d091e2d4c2d18041277a541c26881b30ffa01dc982816700c633e42268285058e0104590838d040e3b2486a8ff10ac62e3c87e420792aa0bb48218fab1d1e4104816863901b2081a268c7fd09960fb40208b2115164314bff83ef2dfe0a14176838d1ebd132e020874d269243121fdc041177d077657d8ae507f62aba0e1d681164905be48e97f50386037c2828ac316420f640b7841903ba55c20e1cb21165a30445ff81c302de35d43c443ed87da01049c543ed891e0fb41f9887a891f01043bd43ed801a010439383ed02be062c023936526fd0fb63e687270b461ee447287cb008230ac00681e112b60fb424584d100aa4dfcb53955087db0104be687cd0b461ee439287cb185607844ad87810aea15ec1f685d1091e01041798528892b00a457c444b889638cc89684592261112e2258e3108b644ba225c457089511f6186802c874f1c84398862e86a314b42f58c38866f307c4f98a1b2e1d0c7e4b68b94840f02ec10342679bf60a7c6d34213801a078c4de420f939a367a059c5730a62132a020c0b300820fcc4c9415d850a2b4c5dd8afa81c337bc134815c816700341ec87fb01660384086c19724ca175a070c04107e62332059c7fb0166038495989d681c3202c059caf500821fec40780b3155e03841018cc881c3010426b40b387e6591c9048285032e07342fe8afb15ea2be40f08b2107b22b4c155897512f648840598213074e2bcc37e888f2e1e0eb41d99741271a038457788572a922bb43d58af081c326a42f489690c3e0d44511404180820fba06ac02915e502e64c38f6d053e2272020c10d01c2035402087c11642003405c85690aee15d42b985bd0b9201d45368c5919b607bc643829f132e00141da83af197e3334b53844f03ca015461a847d19a211645924183a8362caa05cc7c701720ebc65c880d132e060c3fd80e10e162cb405c83bb021a03543da87c70382099c52585790bf20964231885d0dd22a5448e8b3510ed060e05c83b501aa1ed43e387c116420704650874b2a6902e63fd80e103062034385810d01aa1f143e387c11642003440486df05e602e4904827f010902e61798997165a154c4ac8b2b164a2eac48e9651041e221c44480b90e1e05bc272418383060eb408680e10f8a1f0459082f3152a221c74d831f0d95060e08680e10f8a1ed43e387c116421fec24a8887066e005402a81832eba4a74288870b165629943878a4f119d144608687c10f8e1ed43e280e1092a0cdc0238015238a060a19bc80d03c203844b387c5021a1f043e387b5092a39a406a87fb0e160cdc48e88090dbe0ff458c80b901be0b6c73b433781c200343da87c5021a1ba43c58701066d12560068a5700a61ebc5738337ac6e092a086c0e1001a043417989bc862b482400681e1075a1be418a941d13c2031424a410d81c203543da87c70f82051c0a78153021a0eb4a0e80f9076e00341d089c7302e297c2a18c89199e079419b410d81c2054c0a7814701aa) (q (ReplayFast.packedGroup 6 0x2c82086c12b01b6016436580cb001a0104590899702de4314179827f18965444b33839b0a21016602c836b00b20fcc3c8810d039a051406d812b16420034b828147034650740ee83ad0fb60de412a41458bfa00348f983e9033a5c12086c99700b3032c590800d034e05bc02c9511021a4314179966712520e6c2728144821b0fcc3c8800d0bfa07340cb97050f0e0fa4086405980820dc40208c4b0f2e17ec0b78b21001a01641f482f304fe24a4a5d405980b204369b9832902190446590800d0222136a0b4c1ff02de45ca086c0db02562c841bc81e311121b2c18e8e9a81b70fcc08680cb03c2010459087cb05e61b9c5a286ad29ee340c51080db01fa252c1d28ec08223081c37d410d819607840208b210db604343cb94f726de582c5c1827f1251043637397ff16420444494821f07360e640a281690222032c020800d179e043426d4169819600340b7850f1412066c3e587cf0d4e1ab49408a2117ae213c5e88c130a0a10648054145983205bc54e411181960104b7f9667021b1f2c3bd40eb88b24292065c10d0196591a06fd3951645032e0208b21001a0fcc0758145019604440b487cb148a091c19a8e8d03ba330457b80df180105a602080cb028a04ac4898a9505e60432088c12b008200344248ec92102291441940cb828a04ac020800d02220eb40ee80cb052e4a7490487db1091032e08883ad0196507414b40cb87e604441db87cb0f9e1e4400680cb0382291c03a871f0ba1032e08683f301d61f2c00684e901961a0408d816905e6284a0b4c111075a07740a2810d025601045908b9f175a05a438582db163104461f98791021a010400681110f9e1d5c1798a428223051409580411642098c02081450256244c03a83f3021a04443e681b707d621220a2c1830426060c0758ac507e6043409580411642051410f827d175a3dbc0f187cd064e52ec18a9074828b01040a2810d028e054c0c180eb07e61e440888b2119d233ac8138de71e2a3d7480c81a92e16403c0288acd0f9a3e9213ec041028a060c59082991f460ccc87e4183828a03ac55f83f30f2204ac00681e100820e840268595158e281c4b685b30b7e34646c985650532335a0a2c0eb07e60104590800d27c61f2c0a282ef059d05160a283f3001a4f8c3ab81dd0f961f3cae280eb158a043459083150e16060c3878a4f156505161f9800d27c61f3c3e5875703ba57146328b21008205140758ac5021a04448a2815317360c5423d84570e162c920e0c041164207042e8827d1b35092e4c5930481d7043415a80eb01e20fcc3c88111001a010459082931556051c1628a8b04960ec4ab7816f06c20bcc3c942c581d603c41f985ed0f2200340f08ae908be06dc4b09816852717b4020800d0fa24f8c14942b587e604ac02082b50d5a244a15ac10d0222131c15a8a0b01f10ad6020810d098e0fcc2f6800d0f221f445228297822203e2149c4c5052d043666490c506d605bc14980411642043490483911d920444020813b1c3d0a4e0e8836b02de01040068293056a431444785fd032e0dc490481cd0766332416283a107d20fbc39d93150b3a17a429442c587660eb40b7811102560104590800d2b0a06e48fd97bd0b3a2e7439d814107de38146f382991c990ad6149836b02de044400680fd07de1cec2ce90c5032e0734b87978103710a4e162804107e603f466f87910c0212d4ab090c483a3010400682cb15564f8c1f980fd0f2218020bed7c526f25f1a0a2c11100822c846f38dd1067e3942088c145058a04420a2c74b02220104590800d05aa05140a783f313d603f454981d10f22031455d85ed0526335c1998cb4828b1d2c0208b21056a1d2c088817d028a01141f983b10f961f3c0518771052d05f608882f10eda05f2178c74b00820ad459042d58e9604440958041164235348408ff1053243f40a7817d056b1a8c7d2417d801a0fcc3dd83e882231d2c08880411d9204ac590800d1d1a0cd4199831b1e0639cc75c8161076e0eb4351891325b24bd477c90c504d205f214bc04116423e944e38a7283b7011405f81da843b5c64a1f970e8387053cbff4111822243143a58b210082070c10e811115160bc414b800d03c20dac0b781b50366031c1f78371039a48241d9873b262a152c53f844e838704448628297001a48240e1429782221d2c0208b211f4a29cc1b581b503c243141d680c6848f04ac02088c8843b0104069874b025608744628912843b0104069874b02560444bff827512261b6c0b486e7048e2d1410e829705aa19ec7db8ae1203218d416b8a3f0c822eda157c2dd147907de16e88c709b25ebc3054111ac8e07dc05d812d0e96034c0958041052e244c123814902aa0bcc36d8f15203205a416e8cf509b2251441c811100c23edc5d281192a0d087609580411f96087459041f7825601040fb90ab0e963f2c59086a3043b42bc19a908083ef1d2c09580d30d2201044899646821b00341ec807d021a4312095c12b055d07060208b211b3a335c19f8cb6825704ac46281f6825704ac0fb4171a83a03e2095c3bd07760034525812b150e193c00982910c4e077439c873d0f9a571c2f2412b94960ef41dd83af076a00340f083f30f9a0774ae381c10256030c48089eb0c2e187c3139415153626dca1785fd0afa03fc63894210a9a05c20e0c3bd075e) (ReplayFast.packedGroup 6 0x449c4348767260505b60068ffb22363b4c01d905329ae21b443a886112124bec374800d21ce3fec88d86390eaa0baa043c00d1ff6446c31c8ed3007602dc01b90e704d20a64714812f00ba05b40d68f91041a021c22682bf2d064492106c00d1ff6439c1348ed3007608344128827102221840ac96bd062e47746c741ad84d200ec19981ad24765af215fc00d2236439c13493d314ee219a15ac44d2d050a6600690e71ff600dc02584712b2e414ca7f83331b1e5a0c7c84297801a086479a8ed3016e1aec01b91150266136414b8e2922360f3c886804b21ce09a4109905304ea0a1e1438a30852f003479a91151da6446c31c865504d6116c6b2427d801a0002131c06105c658b2109c06105c65972083c2972219022e610911a80e7041c8814037801a022c1318e2904fa4434149911508ae11ec01b81471da612745f64037801a00dc179807329ca448c129861f04fa098c149847b223638a4886911508ae04b479a811909b20f3c5d88ed305ba24048454073801a095400682631c5209f4886911508ae00dc0368f3500e6084c36f847b2246251c26c8bee84fb00341318e29006e0bcc045812d04fa446cb23865f028e054c7fd8f35222a00d4135863900ba116c043882f121219b43298abf04a50a5e8f0936709ae477a13ec00d052609f488d4293801a095213ec00d006e0bcc13e8f352c8e280c54b8ea684fb00341318e29222a116c7698031006e0bcc096805d2c8e280c7fd8ea704d618e423a808722463e244174263801a00dc179808b025a019c0a796470292539c0aa82531b323b4c79a91232236445430a84d9150a3a9c1f39209079e443421982478146265a01bc00d20a600dc7148247221a446c179814f2c8e05240aa8a031e6a44547fd8ea704be292c10986df224613c426c82e3167d091e0069053006e38a4179808b2236053c0aa8ed3222a12746108b4e806f00344fe800d05e600dc123911b08b6445412ac6e9080500de0068037006a00c48868ffb0cbe3b4a123c00d00be0bcc0968087105e242488d89cd16c6139c435910d1ff618d402b91251a8a5a7a11ac39d21cd08ce48897aa8117003412382351c5208cc7fd8525222a100c09686df2246446c32a845b04d618e44cb866d034e022a123c00d04663fec11a8e2905e6446c1358166846b053c006823505e6149499f82331ff6100c3c586df0292448c88d8f352e1e07bc0d081a3015e366422690c320a508d600682f30466591c7fd814f223652ec13487e28467591c00684c7092e04b41198e2905e6280c88689972236069c1c094a08467131c11980a1132d08ce50188e084270034201420f8db61b943f84207801a234a0ffd789001a234c0ff41e3801a27b446a89a283bb003480c9119052a427a0e8c00d0c0632320e0c00d06320c043b3829d1b1506f60068249146a08920d7c00d08b613dc15882b31cfa1af47fd813d2d361434477893882d70bcc0a78a0308f505a60cc89730379031e862872f0dfa20343fd80c702d206bc0ce8af915ea2bbc579850919c6509c4864169801a031c07e872f0eea1bf4405880d0ff605a4c0a802902d633246348c1117fe30745b582050d2a25bc54e931711ba065c5f984a92e5a30220b4c00d01fa20340b4881d19922bd457786950a123b4c3718ece82d3003407e8b070b2e287c58785093039031e40680c715f2031c0b4872f10161bf43fd836b032e48e40b28af515f62bcc2c3870c818f05a43978777101a202c37e87fb00520ba40b58cc913c630745b585df040a25944b78a9d245e23e40cb80c724720fd40b293070ab614f20b4c80d0ff605a40cec3e102d505a6406877702d207341b5970f26c24f340cb92391542018c0bd86b52c3105a60068af92a422bec3c28af50bb2268c37a869324520a145a686910d521a844cd81690dfa1ea44b2922f26d20fd4447416997b60daa05cc00d02d2060c86297ff01721ba46168c8d06d6065c550889308b6050441540b9801a05a40c190c5017209248a1871283070034206816882df0034a7d4169911e003475383bf01ad04ae0068cbc8223003462282a3054e316206bc00d135e0b4a065c6d905c60b74151903081730dac00680b9197a5ffc026851903c2168c5ed809326ca00b40ed838e8173003475380b906ae4314bfe836a8173003405c836b197a2f6cbe8916481730034613405980b242ac1538eac80b30a6c14e8efe80832dec4cb400d80b2032c02080d701720bcc0068b6d141100360068059057e035c05c82f3046a1854119801104a6339450987432cae2a54bdb812d0e96032c2ab81dd02220b7c7368e65041e39ba05cc059057e00343a5804118960dc405c8a4501f102e602c82bf02562c8400681690e865edc54a8415017105a617980d780b21d2c0f0804101ae1e5c0b4864b0db626643f88405295105a629880d700b20afc006812b0082312c0e8816e81af01640e88059057e032c02081830ef6340ca8880d7129612bc0b4418380b20afc505836b00b21d2c0db416f810a5e243ed41458b3a50bc22f411181962c840ee832a821b304460384fb17f90386070810c80b30164b2381112f120daa088c05903ba032c1f78a08821b37bc08693a31bb104361358a8281b7386470984a11b45016609580db00b21b2c086851d022104360b7810d0256036c02c86cb159e))))) (q (q (q (ReplayFast.packedGroup 6 0x32f2058c59d2e95022e02381b50151020e006806706fe0dd444c80d719f2477c39b4061801a00042fd8b3920ae539c6cc80672a0e528c37587590cc60dfc1ba8585113206d45d040378106003411e800700021f7401a803720023ce404591210dc206f432b911915c63b64117971513e900de006823d000e01cc3ee80350dbe1ba4bff80370cae02c40308f37222e2b8c30682b12e2a4232030c00d0cee0184798976f1cae0ac479082d7168228a428582428163003478680611ff9020e006800101061b7c00680010106001c03987dd006a5ffc374803704be19d47868ffd03ee55747de82b11cf900de0068f33223a444caae81f71da20ac48444007801a001c01b823d28d9020e006900104be120a01bc00d00e6000401b94b70dbe415a01bc00d000e01cc00080370dd2020c753879701ee0034a364083801a26b40908ab4800f00340398001020e5ffc00380370dd2020c4d681211f5a415482790511bd6116c0584121817e30c449d964b127a52642e5934c8107003401a8ea70f2e020c07bcc31269a2af2041c00d1f5a415482781ad1d2100de0069057186201b4a1e95d902423a9a003c00d020e00043ee803502b2001c27b86e90cea44a471784830cee274c0e3885f10d2125c482890901ee35a45b24007801a0564083807300021f7401a808310160834003867700b62d7416b80370cea376c7fc8fbd08b60ac40b64037801a19dc5ae82d7006e37dc15881ae806f003431f867716ba0b5c11e89d305ce071c42f835f092e241407b81db210e0ac401b87950751076e27e84f90821020e00690012252446471786772ff65dbc84782b11db1001e0068159020e1f7401a81db28520ac426a820d01ee250449f881b0686001c8438fbd2112020c6fb420d801a3ff488b911d010638aa0edc00d02b2041c3ee80351d4e314c26a81730322217c48281af01ee445c041911c81ef19dc07b41af801a38ac7128da5035b19dcbb74191801a18fcb7c94b11b4905ce00686751bb63ff40d78ff882db1af481a4159801a018c0838073135a3a9c0c88120820f00340398001006a1b5436f86e1296e40040de84832232415c0418e2f1052018c6298ea681ef1964361408b801a44a479c905700c3018429f4081880a2722039c1ff10f500de00683971d7640e470890e521c6099409e849f145d00d6006803522461b7c201403580e603dc01a803704e25ffa039c00d20a60034083808b1c520a4c88a80812236116c0398f352fe2084c304800309cd01ce0068293222a022c714911b08b6439c083808102b23b4c018834d188e21ac17080732115056600680f7006a041c0458e292236273488680570771041e006808b1c520a4c79640f7801a0a4c88a81731da604fc006803501ee38a4040803704ee28aa07bc00d00ee03dc829800d006a0ab40ac908a81ef00340b681731da60a4c04080350d7600dc15682711276422c5148c310cc60b6c07b91030346041c20386c11471041e0068293222a446c04080350d7600dc6ac8a31079e1d04083416d801a05cc7698293222a020401a86bb006e3cd405b84d90266098c82981ad1c520174a74816c835b08540248273050d05ce160803482b30034040803505821c5c05d8ed28117020401a803704ee60c2040c00d04b200dc04597ff01023cd401a82ad21160b740438ed3026228f2045c00d006a0564045816d855a422a045c00d006a09640408f35011638a4769812f006e0aba0acc259006e5ffa045c0370f1d020600680810701021e0e182c08103003412c8035006e355c6ac8087127602046184087801a022a021c051161900d60068255006900fe1b182fe806b00347fd90e7006a09a488d4035801a06b47fd80871f2200fc01a80431c52439c0b68063222a00dc88d86390caa5af4349886510d20d7442289090cda113422a910d0096193421a934f0d6a14d40d3815902e506b60068ffb010e3e4401f81e1006a010c71490e702da445401b8ea7008a076c0ac911b0c721954b5e869310ca21a41ae8845121219b42268455269644340d3864d086a14d40b94087801a446c0068035008638a4873816d222a3fec31c8655035a21a4484866b0cda27a40439124835b00347fd8223044e00ec53c8ed282db00340318ffb30320ccc0f08f91008e058435a81db1d4d021e006844d08aa5a0c8864043801a3fec88a911b0c721954135845b0cda24b44168232806b00340438f351ff600dc01a8e29008a05b4158908b118e21f48d4881b041a44540d690532b2e446c23890e70c724434134804322c506b600681ac841b00340b68f35010e0ac484588c709d6220a0d6d82529ad05b600680351c52021c0228f35006e070c0b6825904ea445482997f10cf631c4845416d801a00d471480871e6a3fec01b80fd14de070c24b910d04b209d487380430c8a414ca6b94ff10da0c5c199981911863e44c0b8535083d00d600680871e6a3fec01b805d006a05b4bff80fd04b2125c0d68a6f2236443431c865508b2326c8ad920110ce24b4b5e82350cdd06b60068f350d7600dc88a8cc3026e106a0b6c00d0562422c463887d2352313488d4087801a3cd47fd8ea7052e00347fd911b0ace0034043910d223619547fd86391da605b471484591ac905b6006911b0caa3fec769803b02da09d4873800d0c7200dcbff86e925f6) (q (ReplayFast.packedGroup 6 0xfac0e0830101de084c3b2831885d71a742ad424185d60a9c7d1400d801a09021f6c00d07d915a600687e68acf00344604319801a0c622b2c00d1145156e00689f6890700342414557801a5552180c00d0601154e0068ab48a33003428c4551801a22622a7c00d10e1152e00687628a87003447a41c5801a071229fc00d0e0514f60068b088a63003433a4529801a1cb228ec00d0ddd1446006865c883b003420e450f801a3352286c00d195113f60068c4886d300341b444f5801a26aa275c00d0cf913a60068c9289cf0034449443b801a10ea26dc00d0c591356006888c835700340d544d3801a15aa25ac00d0c6d12be0068a5a89530034530425d801a0972250c00d114d11e60068c2c88eb0034646445f801a1f22228c00d1785113e00688fa889300346064447801a4aba20fc00d1671106e00689f4882b003452e409b801a026a208c00d149910360068b4c844b0034112440b801a1ef2203c00d2ddd100e00688e687ff003444f43fb801a11e21fac00d0c450926006824885a3003416843f3801a4a7a1f7c00d0e210a26006828886e700341b943eb801a24821f4c00d11a90f66006910a87ab00343ca43d3801a283a1e7c00d259d0f360068e84878300346af43bd801a1b221ddc00d108d0ede0068990876b0034a1c43b3801a45fa1d8c00d13410ebe006935a875b003491643a9801a29221d2c00d1a210916006824487430034af1439f801a25f21cdc00d0d090e660068c6c8723003451d438f801a51a21c4c00d28ed0e0e006922a87030034913437f801a4ac21bdc00d12850de60068cca86c30034768434d801a3b321a1c00d22210cfe0069084866f00343ec4335801a1f4a199c00d0fad0cae0068f308653003488b4327801a38aa18fc00d1da90c7600691288637003479b4315801a4002188c00d1ff90bfe0068e7c85fb003475342f1801a376a177c00d1acd0bae0068f9485cf00347c642df801a358216ec00d07a50b6e006911285af003471342d5801a413a169c00d1d9d0b3e0068da48597003471242c5801a3c5a15fc00d1bd50abe0068f328533003472b4297801a0f52149c00d210d0a1e0068f2084e700348444263801a423a12dc00d1b7109560068e108487003476c423d801a446211ac00d20ad08ce0068e2e844f003479c4223801a441a109c29d215d03be00681c10f610166006805901dd083689982a71dbd07de84f829b1de1076e326877a839f00344b186a5255d071e3b290ae835b2fcc0148aec82e700a460440f1801a30ec42a829b001a2f3200ec00d003a1ab40b3817304921b7c31b86e9191a26ac75383112d2e0af42f687910f3245acc0189eb11260ffc0788a99199204dc34240f1801a03c40a3808d05fa1edc12541738ff626fa0b3c00d02ce1fec9164167801a05cc0b3801d0d5a303440686e9191a053c0a386df05e6224c44d86850c6e30b422d84d9035a2fba0dac00d04b506b60068a5b13ca136a0b9c00d003a1ab41244167801a48b4356816682db00343b5813710a9059e862801d0172059c00a80b082cf003475385ed003a26ac05c87b30bfa45ac564416186d60cdc8624005801a00142f1829b18a9057e006914282b30034b4b412181ca4312083c00d12a5022e57b839f14d5018649b83e4803b003435b8ea701e6223c00686b714aa17b475380f300c21c6400e82bd0dee1ccc1aa81e1061a27641b583c103c20664ac081bb036e26e403386df2a99007600687910d6e3a9c07985ed011614cc0e7885b003a4312045c00d0e3202c404540f7801a03dc7f3832f1fed03de0068339106902c60068791039a2d62030c00d0d6e3a9c07a8061016217f407b81e1031647ccb538719039a25c48db85f52d5d03de38c890310f602c40b3800d01621adc75380f500c203944ec80f700ba065c08387e903de24f441484e2820f003405886b71d4e01844ec80f701ea01740cb834b01da1ba436f87b32a1226340838121180a07bcb41807a8243003422486b71d4e03d4030805d239e5a0c03d91b6820f24f441480e081ef003424484f5088e047c36e40e58fd6278a058c00d01171adc75380f32189020e00683f50799007600e94292add01ce5e38adc80c300340b0815f236d01768388184806f4f344ae4021a14a0a6c77c4007895e102c0b340018fba00d40398007006e000400686df0dd25ffc01086751e1a3ff40fb84d902e63ef2010c00d2ffe01840108e2b1b72389433b865503ee13646fb86c3056224fc3158da480430034bff826b189a21a448480211e6e3cc422d88848043003413597ff00ba020c010911681075ffc626885f120a09ac33b86550d8a1b0c0858a2a80c3003431f8f33223a444c33b81f721120ac476880e5093e594a000c00d006e001c0398001006a400479c8e2f2ffe018489484d3001a19dcbff863f2962071c42f8867092e476c41b88c7211e0ac476c89df114101860068e2f00ba40043708a3722424464010c137004100de0068073000200dc045808310160182045c00d1012262482b875900ce0c7a041c0730106003401b800700e61f7401a8fad1e2e003400090570dbe1ba4bff905120aa413c32a867703ee136481786c3056224fc3158e90810717ec6cc95070eb21854310866301061fe42dc85c7011646d46ca837b01ae25fc39b408b801a019c04580b12436) (ReplayFast.packedGroup 6 0x2cc26785e90dd628b4344801303b60bec21a8595081a255497c81f9177112ce4aa84a787c2067a059ca0303c60dfc50e8315057a001410c80410c921a8436d8481233e266c00996bb01664704575441f844a13048cf8cd7083e0a8464143158d26277410f827d062900161bf8041000a0bf426a919f04fa0af44ee41e3940601042dc85c70b821c8c40986490d5a1b9425384d509661e5c20681e309870bec4cb44b38f2e2822253c0410e461b9432485c70b8216e440982190902004c1e584a70e4619244a786ad140612cc90d80d689671c8c35686491406035c50187e50de5129e4cd8781012f167c68740418986014425d84c50082025c8e882f9140617042e38a0108ea053c2738a1d036a11e422d81ad09ae12642b885a1144d126610b84ab034a5b9a1bcc5812dcd0be6179809681df2ac4077816194160be204bc4c302c1010626284b30976014426195c706f215cc299852d082613d40208219018602e4bff802d270e025c23f404186f2104c2bb84b30986571cb828040882714b420988b28083130c26291d10b7a15cc2ba857700a213d4536814f05e6086452c804115d50de625984c30ba217f415e869314ae1db41798a1d043e0de41aa83ad0de912561798182882b09f420a44879326121c35782fd0b46203435783350e4a1c6c9de824c890f21ec1f8880d0d5e029419a44678ad20e3a1d7c3af2ada1a4a1d7c5270b3e0784bbf83af0d5a1a7c35389d108821e3423f43af862e078427596470a4e0bcc37583bb037a09f41f78af515e20ebc57784fb07fe08bc64541cf839e126403e41cf8ef61c9438d956d01ca5dfc09684672d06061c9918c2b039e265406a916110f620745058ee505463a02233d38b00f9035629f80d5035901ce29f84190ce61bf419a86910d5e2074253402ba18a00ac03985de805743144cb8b7d00551196401819e81bf0bcc862402ba18a00ac06f85de805726cc4cb802b117a165c5dc402b932e5f942aa8b2b275208e459681ad13662abc98781d7117a00ac1a140df955e2cb44cb8ab108ca498c0cf880301bd11960d68ab10cce08e45968505155e431459584871652119498781d70a3e0b6a232c555156208e459681ad0a0a2abc86287fb1006147c0cf83a1226d01ce5578b2d218a265c11c809d00562abc04e87fb04b2176c4068809156213945998745109a29d43338b7d035900ae59690c5132e08e43fd819f00562ac42c88073143a037c2d080a325d62ca427d862881bf2ac45968997047206b44fd8857121e24649bb8b231712205438495c280e72cb45588591218a265c11c8073035a27ec42b87730b3a243c40a936d12321c2406f4073a18a265c0508466805743144cb859700e600ac0d64073833e2cb486282390ff618aa015c23901464bcc3fd807313462bd457d8aaf15ca00ac2f2954915a501ce3fd846513c62cb443c880d092a0aa403944658472028c97987fb005226cc5998b2300562ca4aa48b1886e72bec0148c1c847315bc5ff409d8d2602741ed9646813b08e424b869304fa0dcc01481fd013a2ccc31b81ad0bae1194558949b0e4e38e402a93ad0669119613e8491121e24643a284650bbd18de13e8527047a13ec8588b28813b09f420f86930f2e02742d083b70b2e149c595823d123613ec0cd875915022ca204ec497035a163c248890f1232175c04e9199254e2c8c37e93951561175e2eb8b2a86e709f41b992b30c6b2cb42b0862d8b2e2ac2313c0a3035908e6349819f07be09f411c83730b2e2ac42b08593165908e6349819f07be09f401481fd04722ccc2cb8ab10b22189cadd8491165242c40d646278e12243c48c939517c108e60fe802907be09f411c8b2b0c4e18ac0d68527047a13eca1d8b288c5714142c786299032591a313c27d014606b4282815504791896bff82ac8c4711ec0d643bd8ff61abc1de460d8eea266c32885188c17029c0d6460994121fec2f5956b01362b6a244c489170e06b2300c0fb0a7d17d63b492b481ab2c7420c80d4876f07841db434384fa0d0a2f2c17315e1125624a8c1a84df2874176826e8bc717544af41ad97e606b461245df85e628722eec12d2ffd175e226849708320e841a145b3975200a456945978b2e202c96f45b190de14244954597aa42168c4cb4595a9ea362436886cd12bd14fe577802917fd147637481c486ab1fec37a83db101a275a13fc7592725009e179869304fe009a0d3c39b08ea136425a4171834e0ef40a7814702e209240618791088e218c07c81f3077e0d54122807282e3069c0a78153028e0bcc28e80c314020e0c4318551077e05c228ec4af09ce07445aa826d08f1069e0a981a70a3a074460d83e915e914760a9822f0dd5069e0a981470b2a38b42cb814f0492152c0b789970432030c117936510c6270c2d8851d0fee030c148861710c6069c10c853f12da01ecb7084348a7f030c4318a0107520ff43149817060e1de41f0853e8b634d940d38249045e030c0b783c5077e0f1cb0886290522102429f92f313ba573c1ab4597828e0dc412482190186092a2cac14f036e15440a3899706e209241df941c86e30dc4206457b8496265a2b7cb9315dd0eae74982a720bd06c60d883aa8ad71e44a9d844701f90c6652582250a96240425e868a860309f411e42139cb20a9c7a041c18ef61e043a7895e81df))) (q (ReplayFast.packedGroup 6 0xcc7598061001e3bdc43e972b10825b3c73780b5020a0c8c72d869300da592c1188b1a80675ffc1c3831704620562007c895042219e41b080611dee5cac737832302b6247c182835f0c223664618824f1b56396c02d8033017a003a0b0d1672dae3bd4a5b8e5a82b35ffc16083610c4a3a941618ef31a8a3bdc3d3863b07ca22e4410917882a35ffc16081159d86098450e40df86623b0a01fc87d112a0d8418b80df0f4e3bdc1a483531d663b0c737815b007d037e18b887f116e0f941b040c788b206b2060c2c3099902ce21f81ac812f00143584061864a18ec3d380610d3100deb1c85910be201744cb803702b20edc0158239160215840fe8ae513462bcc3a38193012e06b429385a101460fb437e9324812f0edc579852b1346202420c809711e21f5437e8761066a232c60b8af0812f0edc579852b134623f4939843915e205442db839e806f00dc038c19f15f100de02e89970b221d7c401808d164600ac292803700e2243448781ad0ce22464b3b93770d2628749b9877302ca26c4bbc82e8806f1644401948f09ee02342ec899713662abc5918071035a524c59486d5113604540d686052c8e0ba400283e1115a1a4c01b83d880e3028cb238069800a11ea02ec2072c8d0106326812a8063053c17e401f801a071462f845508b6099c71d40178d060a44607801300460f42002c00500820144060801700d2280a00bc005008203040288ac9006200140208051002e007c2e785c30b9216ec0a782f300e20fcc00e8c3909960f2450e80e10aa22baca2f805c80e328742e185c9101e03844b6807111b245ec3bb859b28f204aa018c04100a200c4002817101822b22020c031000a1e2c29286d28063005c00f80050b9e170c2e485bb098a192435086ad0dca2a9c0188a5714062a14179804114122ac40b080c680831cac0e040318b8617242e785bb154e1354504840d0985005e00f82150432007400b84c50dca069200bc2150432007400b8025042e007c00285cd05fa12ec30382490dbe2c141dc89eb05e613c40d381b51375007e0028031042a086402082fd0976007c36f81bd03a2278a00fc2150432085c00f81590b9e173467e80970ff602ca065c1b5143902ce10a821905fa009410b81cd160a27ac17981b50f25025e25a82fd0fea1fc41248f5b04fa5b2468980cb073501060188219042a056400285cf098a1b6c37284d519fa18c2018c0050b9e00c432486a112a2083a018c0050b9e170c2e485bb00621e2c37486e10fea30e417e865106c900c60ac84bb0062010436f86d505f2280cbff81bd028e07441b8839b175214f40878b2c808300140608051008201a61798ac8808300142e78cfd000a5ffc5588a1d0386280c01881cd2c72265c02082510cc611e43cd86670359010650181b48063014400285cf0b8617242dd822f18e230e413f8ab9029e0bcc4b687f915d61182002c0310dca00c4002806903c20102034ca5708260af48cf40418062001435686a10c92010436d80b3081e266c8cf937f298d001601886ad0d421924002804100d2025c3cb80df0432069630384d481bf0bcc4cd937f06d5025e3cb8031008201a42e085c709821ab450484d5295a30e40f980df000901a600282f30062192425c800500d222cc10a8271150a1b6c04b894e818f252c1f5829b0d8e071c0104097aa9a47e2034ca57006213043248a8502c2031a018c06914ae00c429088b30a4a12dc04b80c7a5320daa04bc069006214943288a8502c100c600282f300d2025c0188a570e561dec3c0872f11d6135c45940318082025c0348651000a2ac41388a85018e0da413e82350466120c01a823d006204f445d40c7812e01a4020872307061bac3288a851562295c15e8413034a1a740ed8059145a28cc344924f0bd222cc90d84d7230a031c36b41db92960a9c14040c7870608540638980834b07fc50440c7ab260f048624097a18a0104391806914ae015c10a8005012e0fcc68b879914161234459898b2c420daa04bc0970b26203a04bc0690ca2295c00280410e56031c4f7877f091615fc26785e91166208c1b54069800a01041cc82fd05e61254525864d012e133c68b836b218a17a40cb80af034a000440780c70b461dd429d8b6f0e7e01a413c831304ad069686280af0dbe2774063841d0e6e1d4c92340af86e2089204bc00500820bf41798399096e1ba418c827d02220dac862861b187207b2002c0050a4a5ffa002ca030082078c0028097070602bc36d80b3816617ec5048c8519d60a8417740b38962107c8cf8b17141102be1128a1907d2067a04bd7ff0dca11241e68a4b08c628742868a1d1562199c0d6841d2ffe028c1038996800b010450181e306fe001437286df0892153c4058a4b099e28742da85e90166025c30b864d084611b45028291035a097426d84f1003602bcb1397d10812134c3f081e5100902ce50e933f07ce097204bca1d0dca280c1e6854f08921b7c3af97ff025a125c04b8435089a02cc34989dd043e00d418886330caa19a449688ef2da6136c0a48a970aa502ce50e86e52ffe02cc051850c8167287422482190dca0e6436f97ff01660a3c0d281db15d609720edc1490af506963a88307034a5f3a059c2190522266ca3d8551060e0c3c57595a30c5d00160f1837f1406010400282191496287418a82bd083e) (q (ReplayFast.packedGroup 6 0x164c129801f16a20e345258a010dd648240e685d100ba2ac41cb86670909017640697bb0bdd014eb238011029200040a68007098e0bcc50182150dca52b4325847b035a164c029805d2ada2d1433f8349039a0dea02eca1d1562199c250979d0115014e50e88791562199c02980208023004437386648023001c1798a1d2c8e004430b8b030002055c0db85270dd206b42c99295260a15c42c1878115620e5c33382eb00a75e74a884011800e591c179801113ce193c56a8b0300b9004600382152c8e0bcc1ac80850022014a042d64700260604104829100bb06ac56b405392ce00fc05f85710b06068c3bf83bf072e0212008c21500220172003d64705e6280c10a8c6700a608dc30b8115000e017600d824a800f55bc505805318ce280c10a803f017e15c42c181a3030a23cc02e97b5101e001a08ac14d02922814078c47b003e06b2003c00714120baa03cc3ff09b6136427e807904be0a9c744407993f213641538e96804f05240a786db2c3e17f437386e52c8e0bcc03c85710aee16040d181971b32009c07884d50d06292c2408013019a276c50683c70ba211dcb07801929121ae2078c1a304fa0dc4078800705da3242078c72916e901e691a84810aca0e3c078804589b21792013c6e70dca591c1798693008a0524ab78a1d25b2087c98281492ade15c42c181a3004e14a43bf40458002055c1ed94ad09aa0e3c021c60315e90066002964680030064000800d02a61ba408a80fc8033006409981370dd209f4112401980020114000800d0dc21ba401a8141003209f402180790686120c1218235063a0e2c4424151869a0a7c19f41418266205c13880350032021409e826d143904f6139829f06c104de000800c82670004022c6e70019006600080190dd2003200cc27d046500060a081332ffe011400c800105f9006613e814102665ffc12c8cc9008a00d45258001044a1ba436f854f00320a9409b81ae80330bfc09e82f0800309641388019000104de66482430dd21b7c00c836105a6116c09b81ad2ee2607a09bc137027a0a620a0c005026603f2000c0010ab504ce1798a1d05e6280c2034089863e0a94188405f839a265a022c1330dce1b9400287ed008a017c9b38088808b1b9c372804504fa120c12182ef047a08cc22d813d035a332426b859905e60de423f413382661b9c5cb41338ee2110c220843f08d21b94689804504fa094c113823d04660bcc09b8cc8824314840d641158a4210540d640198dd20062022c019008709f4241823304ca08d200cc5df143a003443d8005003206b48f080430026014402286e50902022613e8542808b00d41ff840b079a116c0904043a3c24eb498080b88033003443d80051992006402183d48033003443d80051992006407e9367008a017c1ff84db026e04cc167405fad1a004c240404582da119a00cc44d199250ec2cc8539008a09f400c86e5046608f409b82268033003443d8005000200d400c86df0ab50066664800d02a202240ac8018808b003443d800501f900062ef8cc90002003402f86df0dca00d402297ff000a09e49b391e128761664226853901120454547815102b204dc18d411587aa3322044c2cb05aa0ca416d88850c662494a6289230526535c629832a808b177c000805f199221ec02283d480bf332413e8233028208f2000c5df04fa13dc37486e70dc2120c1198235006a0c7402f86570c66000443d827900f22214a62892504c6248ca6e88a906c6088c1df83fa80f3113420a800523c1000601a86330cae09f4119805f05be3324bff815b08ba01e422981610a6200048d5811523fa0d9c5aa808916b5058613e82ad0582106cac7824282b75ffc319827d04662214a62892704c621841588625032214c20acccc9026e04f416282af053218cc56880512b6e0a1a0a8c2bf064e0b2c47f825a824306bc17841158cae097ca0b410592a2203a076c08d164d020e0418044817f065c01f40bd9a722b4a022c0bd017e0114862821d032e2a8436f804501da0484508824a81bf199c55840bf943a332405e80bf009a037c0cb90c481bf273c0dc81ad0b4601fc558866705ad02fe50e80bd218a04840cb80bf15920b0420340bf803602fc01f40bd86d6020e50e814f0dd2003432f840680db0d1c041400d88f600340d6405b8a4e06b201fd56f039500ce19d852e801f003cbff8a030066054c0a782cd08f606b4006803f00b6115c89e829d2a5a425202dc00f14065ffc019814f02a611ec0d6800d059a451c14e952d213100fe00797ff0066053c166952d09d100ce0078a032ffe3b8c0198dab16c223840aa8ef30806126c11c403380663a9440b81151d2900ce1b0800f140609ec62f8b611b5600cc774847b007d00ce007836104f61b9c62f400f8582003c1b0805b006656c4036405b801e1a4a019c0531cde00cc1b0403f994a06b2007c2c1007e3a54b23800e807f0c5c05e82ad05823a941618ef30cf200fc4998e5b0292016a05ec69304620ab41608ea505863bcc33c821502a236ac01f893305065b3c72d8edb016a018cae88d0b005a05dc5cc405b822a36aa007d7ff05820d843128ea505863bcc0078edb02c221fc45b805b07ca1e743d383b51ded016e1b0805b00db037c77b405b86c25cac7378033865e3b0a007d7ff0582189475282c31de619e41b082151992) (ReplayFast.packedGroup 6 0x20c0228a03000a01d40d684d700a213d400c8b770b3211fc2c085792dce032a00cc0110dca591c17986df0dd2051c04180451406070c00c86150c9a032c128837501ad01d6028844d0866185c48084e708ea116c47440458386034c23d81ad00ea0114a96801f001d01d60e1847b035a034c02e952d001e01a66fe829d00a5017623d81ad1806014c15182c680a7540489c4045808a116c22a8ddf054638ea022c03f0546403480e8de328623c3a01fce4708ae44f200fc45b08aa38ec14e8dfa8033004417981472c8e070c06986e90dbe1b940038019008a11ec0d6801f00a6003c01f8b3b05ca36d416c845b213900fe23d81ad1b7e116c22a8dbc803f0064022801105e6051cb2381c30dd21b7c0038a4b120213c430f801f157e094c02e82f3143a54b4b2381c300221ba4022847b035a051c36f803f1b7e3cec17084ed08ae3c6200fd6470186280400882f30106001c00c86e50dd2070c0a3804506aa1a4c1008a4b043201ec40f9421075217b41838aeb003e11841eb403f80220bcc04196470dca0114525800703ca00fc01585ed2841017623d81ad16762e8c5d284f91b7d011600882f3028e1ba436f86e52c8e280c00280510089014e1cd84b503ca0b9458f4045958a2b0407f83d10186069c1cd84b505ca2e9200cc2f32c8e070c00886e90dca0114501844f00320126028833c808b112c31140439b4e0a9c71d403198ea0a8443b4027800a2f12010c00f004236a44e68ee08043329422a8da68023591c0138021000e00ac1799647000e004401880270042287402183db0d26011402983b72fea0edc4cb80bd03ae07f46a789e318222ac41f692ab0b161bf49f6404585e6591c00380110062010c1ed8693004e2874024805d008a16b442c9253017a55b49558ab080bb0044029804280930044021804900a707f45ee40498022001c20482f32c8e00c402183db0d26009c50e8045017a07f4ab6810f047e2ac460483952e0240ea022c3f7247a2eba021c011000e010c2048ad315ca0fdc0228ab12a221582022c007132e591c013802115de268c179801100622874bbf83af117a2bcc0d683a10d26159c20c821f2005010e4d18af5004e0fb421e80371561009e00882f3000e591c0138031094e2bd401b862c807f2cc41f08aae80632874000827d1b3208d405e8a15047e35b40fe8b22804f00441798a1d000e591c2048027000209f41fa81491b32089c0f288a50469009e008800705e6591c00f84a70812287457d8af9155e2b4c50a8ae512aa416c1a08afd1b320dba00fc3fd07c21de2008cc4b2c8e0bcc008801f0336009c3a88b7f249a168c91c88f302e208941cc827d07de0444349834b2f9d009e00f82f3143a591c55880270002028c0d686670905009e558801f033600441798a1d000e591c1f083db0d26067c5c49281060e0eb49e6830b0efa06b411c802b115e199c2b081fd0dfa279c43989e306121544604817b0a3e263c1e881190d9e18ba010c6ad000a14943838446803f001c4cb401185e628740039647003e1b9c01080271406196c5b0847b000206b40088b7f132d009eb238007003e008401386e70db6086400b8c0f05e628740ab89972592028c5589511035a02343338aad165a2ccc594914b0bfe5592013c99709aa4b24a884021803e001c1798a1d2c8e070c166899725925444270401f800e591c179801f03860084074964702a654440de86ea8043591c179815301a62874ae6816b001e1dec013401f800e591c179801f02aa00845018a1716060124544864f0efa1dec53e8ab11bba03b2010c22500860ffa00fc0072c8e007c11280e92a21007eb238001000e0ff41798a0300ea595c00f80210aae0eea010c95513ba016410682bd1c8617bc61c401f80ea280c00083fd2a2201641068a4b10a2205c1e383bf078a0af42e8801f066a17bcbc887a11449007e50e8a0b0d1e022c1754011956254443338020800f591c1798031038600040a3801f00221b6cb0f86e70dca001c01f80290b661794072804503ba0dc42a383730d82427414a9014808b13fc27d81ad00d22bba01fd56f143a17f44f19295260a15c42bb8581034212ac23f89a70c0216ba018c01f00221b6cb0f86e5000e591c23384d50aca180c4f18371175230242a386c106e5009e06f81ac803f004437380072c8e303ca9d802702ad004600382f3143a591c008801f0dbe1ba4b0f803f00a60ffc018825d006a0524044804509b5014e1799647002200fc0038a1d0386038201fca97252a2baa018d647000e007c1e686df2c3e1ba41798a1d04ba052403c85e4803f004400382f3143a591c00f814702922a5c12e401fac8e00440e68a4b000e0bcc50e85fd2c4e4a54a0e9305078e2bac0c785770b021744a5f85d3003e00c411280af02ae0ffc142827d075a0d4419a80770c062bd456b810d0dfa075c1c9858d036100c60b89646803f591c0a9815504b9004600396470062139c1798a1d08f209b4257400785e62874b238215098e001c069804f010e054c0a38aff02d62afc00780ff007e02fc00086150c2e06b42c980c5034625ac33386d715622a7c3fd880d033a0d140ae8aee800f591c1798a03000e082c5658851000203c43748566800f00440a48007036e014c08d8113022e053426380752c8e0bcc5018a1d0bfa045423d861f035a)))) (q (q (ReplayFast.packedGroup 6 0xfc04381ad000e3324280850b00321ab4002917d181100fe04381ad000e01ec664401f8002007c274803f08ae0a7484a4087800e021a044c21504320072043c08709ee1ab400288ab099a11ec2468b0a810f001cbff8cc90b6258ac1b5407395de142457a4019800e17ac2f6807326ce006427b8cc900f606b4042d7ff04ee11ea03dc50b0a0e2ffa039c019001e17b403987c3000e332407e84d5295a04e409f8e6080e7003c2f6800701fa089417e87bf03050066007801901a601cc03d80850dd20892042c01900e6020c00082a700f6034c00780850f7e282c12080591c9a0e140d48817027641ac664808726e629aa043c00f143a0984175408580e601ec37483348107055413b97fe80f71b9c039c01901a6003c2f585ed00e61f0c11e87a303ee4d9c5b08817295a44ec00486db20c6001c7a2842d22a211ecc0a84d080e7006406983ff00e609dc00397fe80e717ac2f6801901a60ffc9b3800100120a9c89c847b018e451a00cc0730bda006407e4073800e431403980072ffe332400785eb0bda174c2db853f0052039460885b300f600440d68b1d0b262ac41028c1d01ba2a743a286931f6a4f345ee83f90ada57bc60495710faa059437e835d02524d9c13b89d503923b9a03dc0072ffe2e141b54073800e332400785eb0bda174c2db8af315de2bd4671890b121a245c46f88d7107e4314039807b14e22bc40a1963523120dac03b8439082e51fa03dc51b2ee21b7c77840738bda001c57a85eb15e6003c671890d11ae06b406a80730dd2153c9b38ee080f33b846d48ee908f6031a03ac00f0ac101260b287ee808f469c0d6402f832e5c748bd9239008e2752010c9dd00010046008848726f61ca400382b10582059c8d0807480230044406937b0e52003c0038021044a285c505834f06d50086555856b0491004634f81e1000e10a41b5400f800e0044007802f090e1fec1d691a100421abc19a804900eb02c486240498562121a017c00f00221fec664827d218a073cbff4021801e55b4008400f80221fec1d68079144209f455895110c1221cc2c5804903ae07640078075077a2b6437e93e711ee19c441e895700421a4c2c4802f199243141b581d52e1e2f7434b81030ede21ec49d81432cce09ac0528a82805f1fec13e80790c12004403a8ad900421624a0a869310e60eb45108ab10b1654440eb86fd27ce23c40e98049183a14acbfa8083013a302422281870be60e7436b87df1f09008603a964700221e7403a827d062e0f9445a91a900f21fec3048873075a2884558858b2a22075c56c86fd27ce23c446f8adb0b6e0ef40078049183a008466490c506d65c3c9e684372b7e30244da89d5035a0e8458e802f046205ecafa82211ea901d603c951100921fec304887300220eb4510807b1812001c66490c506d604d40cb8075035901ee003807901362ac401090c506d60734b8793cd13aa596cbff400f80f200443fd83ad1442003c03d800703ce06241b5407b80f200443fd83ad00f5003e03c87fb00220eb400796471075003e00887fb15b616dc2da839115b213dc03c8ab100421824a8883ad14421754a4c800f010643140f3836b03aa065c21f85a113061612041c7fb013a02644cb407b800e20ea024c07915620124a884079800e0044ba390c480eb5c7cbff4049900200a401ad4d1166500864f8880113c5004600880211562119450c401180922cb460d87fb002210443cb81cd074a10144cc86ab189605f403a8021006a2e0c13e87a517ba410c1ca8c1880eb008401a8b8300221fecb648c4b047e2f7201ac0490ff6004401a841110f50126024806d800e3322024c1df008b04b486240438b4206b201ac02116622cbc4018b2c8043165c008c007002213bc3fd8a09259210aa008c01104fa12cc43d4011800e0dac0088c1d2dfe00840038cc900221bfc13e8c1b18121e7c2794021804228243fd8c2b000e5ffc00889e30bc61dea010c01104fa1a4c60d83df12a900460088bb900522552008c1fd12a9003e4c68a40800f0bccb23800700221b9437480190092003c22480f10042317c581864f159628744cb80a3035a199c5588bdb2b322dcc03683888043003c00c964700221b94374804901e21474b2b8007006a04f40a8849b08aa06b405185e0801f001c4cb80110dbe1ba4b238a4b001e00040a484f1008a205c00c86e50092595c00380a3035a02f403a832b06520b8c16a400f808a205cb2382f30092006400886e90dbe1b94003812d001e0eac0108149042601e415380431dd901e68a6804385c602f2010c47b035a00841538053228d003e02480110dd2001c00781ad048e11ea007c045102e591c525801900221b9402496570dd21b7c1798043001e0a9c8aa913d007e419424e814909e2236c7a34043ac8e292c00c80110dca0124b2b86e90dbe001c22d8455008605242788075923a113407d4045ac8e292c00c80110dca0124b2b86e90dbe001c1ff8075029213c40224075879a0ffc000847b035a116c22a80428093006400886e52c8e0bcc50182fd0092052454b825d1439012600886e52c8e0bcc5018019143a143400c964700221b941798a030dbe1ba417e8a4b09e20ffc0028007008b265c05180fb0471006600886e90dbe1b94b2382f3028e020c02280050092051c00886df2c8e1b9437482f30386) (q (ReplayFast.packedGroup 6 0x3dd495d806c806b024c004887b01b201b406e80d50476029c04d85c50b7e122c24680350de2078450e807d00861264023802d032a049c07040d98012036209dc0430b3a032a049c791012504e61df838081271ba41c140598cce0162043c0870125036615882c10039024e049802c811b16dc2e58336800f001c2d980d880633d24789826b1b85007e00f8031011904de01f80c48057003c00480710002188c097850b005504d625c80e282672ea40038af4825f0f8457a4047808e25cc062412d87ca22d445891a923b6593c094c0032d9d00ce31f87a7192a00ca030c67900c102f605980b12775009e39180270d6101e605e80790189049e4b98585015a027a092c179171903ee07d802c82471934065411b816202cc05e40ad825a02b208cc12d159102a609680a8822f04b40914115825a0492089c12d151904460968126821f055c66440a18142332202dc05b199102460488cc8821b189c66440f381e63322083c5251991040e0a98cc881ff052c66440fd822e332207dc1131991023e0478cc881ef052466440f18b4a095200bc219002d02060e6808081df1acc00040ed801e152a074c0d30761039661782b881bf002428840dd80122fea06cc0071a7103560698d168043002401040d380121ada056c44d01590336226842e8197113421a40c7889a10c2062c47f035902f623b81ac817314540d640b18a3606b2057c471035902ae21081ac814f10940d640a18a4606b204fc46b0359027621381ac8137108c0d6409588de06b2048c0910359024e04a81ac810f027c0d64047888606b201fc441035900de2cf81ac806b0784317402f8892150a015c03f1c89008e0b180090f220c0c16885d50c5d001e00390c52412008a014c3730069008e01180290145008e01780b1001e008c04d89e3165a00dc60e83f9005625dc4bc89191116021c50e97831992011c558801110f202aa023d377008d021e04d802f165a065c4f180b1001e021c664974f01424c1491a8ab1022e270460888ad0d262d0cb2d81ea810f008c007802f016200dc60e83f9005625e49368b2d013615b4b9e853f035a1484053847b000a21ea01bc02f165a4acc04d402f83f601b2015c6c12f15008e01781ad006e027404d802303be01d40438ab08047026cb158a1d001e1684058823f004610240498d6f010e203c00490c5154600aa043c43f2fae4312011c09b2c56287411f843f0a362de400785a101ca0dcc003874907f23324043853f015e036455893e12bc21eac0258d99004614cc8d089cb0c1a3a62043c00f0c3a021c35d92a4815f026cb15800719920dcc01485f90b4214fc0578cd300f24f5a057c0d9143a0e543af83f9047e003c04d8071101e1c141548b370bba25dc3498c111232494c296817f06da157c25582f70aba3a6437e82c106b500de04d802f035a00dc0c680af256600aa058c285164502be4a48075156100de6048173006d00be01780b1015e003c31a802f016202bc01bc1fd218a2ca44d980370cc22ac2058c0af183a07f459940af8b260dca017c02f013902ae03882a90d2500be0518285000e02bc664800f01561f740518285000e02bc014800f00e20aa434981cd013603940038cc9050a065c007887b04de2ac401781ee815f0fe4007844d0012067400080710bce1e149b4897524424fdc3d693a10a7e1bf43488517000a02e42668aa904ee3ffa055c0111562029643d826e8147001c862409d981205cc0fe8b28813701b44cb820515ad02663d3807081270fe41fb8b32810f040c08591850bc9021600482c326ce47842cc80570ca2522410a8079010a271419a833712c61ba48fc4085810a002448a408580f206dc9b3926300ae1944a4484dd23c21664049821526ce05e43c1926300ae1944a4484dd23c2166403c8009010a021c1618336810f4d949b084a3042a00242e585cf12c6279429382ad04e216a4068408580120b0203cc04b00ba01e4328936723c2522493180a709b901ee07b807b1eae0cb4173407980ba012c00480790f061934980948916ee11cc3c886af03c202540dd852d0afa05140ca868705f901ee07b8f8080f3017403c926316d201ec2da85c7066d01ee02e807900f606cc1ae407b80ba012c03c9263086200245b480a308d611cc5bb86190c2a0f3c15e82f516260fc43ae835706ee07c4862407980121abc0f0805d009601ec03c80950a3200b203cc04b001201e203dc04b004601ec0c585eb076501ee083869280f310cc98d879105a101a600486ae80bb001c1b5405980222ac2029c05d000100fe8a58459227500c603480008033456472684592281002600c80072ffe00c413b8009056e03f48d786ad000a031400884c90dd203ba004c0072ffe00c413b8001007e002402981c50dca003c0fb405380121ba4373800f00b1002600c879100121ba4373833280131e445258031000e00fc00c8009066e345c327805314ae015c39a8b7680a75ffc03d82770002021403c81ad054e014a004c03f000e5ffc018827700121e4435686e5295a0f4c0434031800e00fc00c80990f22026c2a783330dce00c4180409b9496001c00c953b18e215ac07e80510dd2132204cc01d01fa119a046d099228e0a7416d40879992021403c81ad025e36fa03dc403228d00c624080cd0f22292c00c887700620a8463b80aa807f) (ReplayFast.packedGroup 6 0x6c03680e30c2a003c001887b0dd22874056825309c5011e02a84b70a92031a01ec05500720ad400183b300e200f406380e30c3201b4a6c887b0dd20bf450e807f0876044c94c80d7079604e4022403d856a015401c80030976041c17e8219076601c4007887b0dd2234450e807f087600b40568067094a092c08440398c9204d2019c64d0246038c39a8034805b0324013c0630229000e11d800326ce017401397e51561009e9b3956300e5002e4cd8104800708ac02b865108260854001800b004e04ec16082ad005a16dc2dd845f0bd20d1c18380cb279a0af4255803301a2011c043846102d100ce0dd81970b5602f4088402d804e4f3400182bd0826493c3288057027608540168199037e021c94480ca804f01f4005c03300060af402b86510826085400580a1096e12b401380cb0ba207344b6899700ae194409d8199230d002e079800b021d00ce0058003006600e407982c3055a1e2c29b829680734f3432880570276085405084b7019601ac8c3403380060af42098033096e12b402f85d0806703cc019800300ae085401c803d055a0b74228830d01f654e201ec0fd055a16aa01cc00b000600f407e82ad00720a5a01ec0030016015c10a82ad08a2057c01cc34701f1002e07b8003057a009c01c800b01e6000c15e80570ca2104c10a810d279a023c0658289005a011c2f480cf2a25002e15e8003001603cc013803900ae194410a803d2f52011e228925d08f900f602b8215003602044cb402780ae104c10a84b7095a03fc927803c8017000c15e80570826085401385e9249e002c25680ff007b1744125896d011e265a005c03900ae000c005403981e600ce161878a804f000c02b8651042a032c048896d001703cc10a80f7055a16ac92e824a8007000c1608026800704842dc822b00ae19440658a1d001600cc03f80392e561cbc2a080031562022c1ca8b8d01d100e694c807c8017194402b80cb08261e5c3c88215129e08ac005803381e6041c013400b801e287415e8113015a49142ce8ab1101e25cc33390f90eb6051a001c03d00060b046d182c31c320ab46fa86790016387412a87a701760524709863b047601848bc8e0712720d1c41b8dc90072039c24b808500e1000e00580031c321b945a28e171bf22ac2001c0471bea00f412a800b1c3a376432187a70cf245e4019893100062fd2023c255001638746ec833b0c8600f415982b11c32368c3d3803b006608a4307867710ca386c4a686df0b4e1c5201ec255007a37641518295054238640348df4807b00f425486e500e900f603680090016387412a809701323862005c06d04aa013470c803d1bea002c15182a71bb2368c01fc04f003b030c08c400b84aa011c43288b7007a37d41568dd90016372419c813c8017011c433883710be224401e8df5055a37641588da30076086400e806d188230fc06d864d00aa153415a878301ca125c70380f101ce02d400580b71b6e0a3418286ed0e6e093401b899b007e04dc30989cb0172045a072c34b2681036e01e8df50562011c02680db10d2208470c8e17029a5a6c3708e1a808f00f46fa82ad1bb20ac46d1803b009a386431f801d04aa22fcb7c82291b92096418b80f1008e386c33b80e51c26036c34d8935127246fc41b892f01ce14d405b93411b6e185449d80e081cb19342a69340808f5abc12c801d188230fc37080e1029a53941be82b50a8a011a01ec04d1c32095433c829d007a376431f80e501de21f444191a9104222fc6e483a30f0503be0778129025a2192094c141009a386401e8dd90c7e095414e81290451053e0db807c825b04b40a0c0e50c9a00f46ec801d04aa0c5c19c93410a9a3722096c8b7009a386412a829d027903be0268e19007a376431f8255053a03c4b6780030452219445b813c81cb09540268e19003a01c43d28e1f0dd2053201ec04d1c32095414e82c101ca384c06d803c81cb03940268e1904aa0a741608da30c9e19e402b87831b9205d40778e0681cb125c01e8e1301ca03be1a4823a81cb125c01e8e1300ae013470c8255053a0b046d1864f042a19e413d801d1c0e05d46e483530a9a4f042fb862106f500f60268e1904aa0a741608da3017600f44188140809b0074036804d0586025c077884b097e13140a640978586039437386e5012e00aa026c2551bb201346fa82b3054201a6a9d8da2809b09546ec82950592368c03686e7027e385200ec06900121e7412a8e19003a0b04156864f1b4637d405d86790292384c0428057006a0d241a98e0702ea372200ece191c2e310461f8dd9029e37d417e801d00ea1ecc3df916b00121e740368255025a0ce4a6c804d1b91053e70c80751bb200241588da30076095437486df1c2a053470d849f0cee29ec18b8339006a1e0c6e4414d9c2a385c70984550c4501d60078e1e80e701d40494007800e01ca0a5c0070575022e003808a8293001c31e4147800e123a0a2c00714e1050e00385588213001c0844141800e0f0a09ec00707c5039e00380e6824f001c57840e9800e2b9206ac007162102ae0038ad28127001c557407b806e031201ac06d01260364008803501a60354046858901d2037405594090d264aec11d807a806b024c069803507e6036439140358d26024c2f680d303c200d406c80dd01aa4ba432682b50916086c1d3812300ae))) (q (q (ReplayFast.packedGroup 5 0x7ba00bc06d0002330c604810b000a003443d8a1d000607d406a86c10061004e281812680170004036800b0912142c099400b800a1ac4006800100060bf414680c90dd60864266801300da4aec0168115013601bc03d800a801b01b403e806d008a003436f801b2c4e001443d8a1d058230c450880e0801b001443d8a1d05920b0400780010dd6028c27094e7001a10040078a1d00da0064270807720ce3edc1348562801b4a74051400580ba004c002801d00e10016036800f000a1774000800d04ee182c00f84cd005e1b6c3728017257608f200fc001000a0034036802513d500760368005000204bc00e86230056142c37284cd00a600fc00f401d815601b409783dd0d26003c2ee860b0a26011448581970c8e48bc14282ab24ca00a2005c80f0016491a009c001006a022406985ed01b2133c246808d09162634009805d00864f3404381368027002443d80d3000217b406c84cf011a4ba406e806d0066012c50e92bb00b238f2000c0130002017400e80f500da008409080ad0332018c98280448043004c000800f0582007450e86e909c1004e0098a1d003b000443d401b80da482402240138026048200cc25905da0112009c51700da01fc03e8045003201c40008015001e13dc35889072e1e004c2cb8ab10cce0102009c07f04b201f402281970042006c00980ad0039008603f807d008a065c013801da2f62ac440786671c91006600080150dd2037a000c06d0dce1ba40078001049203b40b782251496030c25e8a012a2607a4022400180da003c00281210dd21b9c2ee80830002006414e82a7008e00741168020803b01b4026804f08b20074773404f80da00746d7404d80da007477c4047a12e03ac702402594f20092020c00f024e04cc2fa94908007000c060403da032418c12f914a807301940cb80a8802b00f400a8039015e02549b0807c807b011401cc05b002b003c00a8ab1007200f425c84bb096e041c468887b0dd2010450e802d0cce3d2c0988ef8807b01b4026803c808321ec37495e5143900f601e80030082038a01cc047000600e200ac0470006005401cc03900a215a201cc03905fa040c25d94d8802b00f4001805500ae193407180cd002a1cbc38e804f079642d409c9237132d015e01e800302550156146803d0006041c37480550a1e2dd41df91770089015610c864d05f601f2027c2450d261cbc1ad404d809600f40a74025804a004c00d805f00f9011e00980390036003c001804d0976041c17e887b0dd2032450e80ad092601fc0988dc4807b000c02a8039008e00f402b84bb009d017e05f804480af011c01e80550099013e14582fc809b) (ReplayFast.packedGroup 4 0x4cc0a195bb00221644558400380da0114001800b001b0004007813304721244485922f01560014014801100e20aac90480e88017000c036804500ba00140078ab1001601c4004800d014a03a2006c001001e04cc11c8491121a19c40f080231f6a052c349400b800200a45588745026608e4248890d0ce2242c9178197015607843ce950d05564c1c918880f05d203a417282e11b063d142ce9063134a047c08e825304ea0492001c00100ba01b40228197047204cc05580050052003c059933100065124485922f0016006c03882ab01d1000e05981330bf207842c8858715620ba4001809d1445002e000805d008601e2002c06d00fa4acc0514003806e046a000c0a300ba0014000800d10f6287400586df00061ac43c5800f00da5c3ca5b803d027e1ffa005c00b000a1ac4000887b00da2874022807d002601fc00c933f015a2e9c00b4019800a1ac40068001092e37846d482cb1c8238fc080803b0cee0c8453d4017832e0014358800d0002000c17e878b002e01b2009c00100da002c02280050d6201f40cb85fd001a21ec50e800305fa1e2c24480430026031400bc02d03dd004e0028001001a21ec00186b1099a15fc2b9809f2dce16ba005c06d008a0014358800d000221ec3c584cd00da002c66192bb014e004c5d480170072)) (q (ReplayFast.packedGroup 2 0x1b403e8001001e001c00180b1047204cc248890f12322434338890b245e163c002802900da02ac1018093001a2ac400d80e904de0aac0388009002a002c174814b0ce64c3c02486928017003c2ce92632f6a487434940078002001c0364003800200140148239001e01b40558003024e051436084df1216) (ReplayFast.packedGroup 0 0x208e40028029001e01b40018127003603a42b680aa8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42085 : (runProg 6 (evenMask 217) (s42085,get4 s42085 0) p42085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h87 h88 h92 h93 h96 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s42085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3270,Z7460,(R u1 Z3 1)⟩,⟨(R u16 Z784 16),Z4735,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1610 93),(R (R Z5765 u32 32) u96 96),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u16 Z2454 16),Z6814,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z161,Z3524,(R Z7596 u92 92),Z161⟩,⟨(R Z1063 u29 29),(R (R Z4956 u32 32) u96 96),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R Z1889 u116 116),Z6094,(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u113 Z2713 113),Z6939,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3719,(R Z7771 u116 116),(R Z299 u78 78)⟩,⟨(R Z1276 u29 29),(R Z5166 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2056,(R Z6410 u92 92),Z2056,Z2056⟩,⟨Z2949,Z7035,Z2949,Z2949⟩⟩,⟨⟨Z505,Z3976,Z505,Z505⟩,⟨Z1404,(R (R Z5465 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u107 Z2239 107),Z6660,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3103 u92 92) u116 116),(R Z7251 u92 92),(R (R Z3103 u92 92) u116 116),(R (R Z3103 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,(R Z7482 u116 116),(R u65 Z27 65)⟩,⟨Z904,(R Z4767 u78 78),Z904,Z904⟩,⟨Z1768,(R (R Z5787 u32 32) u96 96),Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z6848,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z184,Z3574,(R Z7623 u116 116),Z184⟩,⟨Z1112,(R (R Z5019 u32 32) u96 96),Z1112,Z1112⟩,⟨Z1962,Z6176,Z1962,Z1962⟩,⟨(R u120 Z2763 120),Z6963,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z347 u87 87),Z3773,(R Z7790 u116 116),(R Z347 u87 87)⟩,⟨Z1312,(R (R Z5237 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u120 Z2087 120),Z6506,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2978,Z7098,Z2978,Z2978⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1434 u32 32),(R (R (R Z5542 u32 32) u87 87) u96 96),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2277 107),Z6716,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3169,Z7288,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R (R Z7526 u92 92) u116 116),(R u1 Z44 1)⟩,⟨Z958,(R (R Z4828 u32 32) u96 96),Z958,Z958⟩,⟨(R u107 Z1818 107),(R Z5992 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z6871,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,Z7701,(R u65 Z225 65)⟩,⟨(R u88 Z1133 88),(R Z5086 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1986,Z6308,Z1986,Z1986⟩,⟨Z2807,(R Z6995 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z371 16),Z3821,Z7829,(R u16 Z371 16)⟩,⟨Z1333,(R (R Z5335 u87 87) u112 112),Z1333,Z1333⟩,⟨Z2195,(R Z6554 u92 92),Z2195,Z2195⟩,⟨Z2998,Z7159,Z2998,Z2998⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4376 u87 87),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1504 93),(R (R Z5608 u32 32) u96 96),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2320 109),(R Z6743 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3197,Z7417,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,Z7554,(R u1 Z100 1)⟩,⟨Z997,(R Z4904 u78 78),Z997,Z997⟩,⟨Z1859,Z6058,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6900,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z268,Z3682,(R Z7734 u92 92),Z268⟩,⟨Z1166,(R Z5125 u78 78),Z1166,Z1166⟩,⟨Z2021,Z6336,Z2021,Z2021⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7016,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1361,(R Z5385 u112 112),Z1361,Z1361⟩,⟨(R u43 Z2222 43),Z6597,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3063,Z7206,Z3063,Z3063⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1539,(R (R Z5670 u32 32) u96 96),Z1539,Z1539⟩,⟨(R u45 Z2336 45),Z6787,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3220,(R Z7444 u92 92),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3292 120),Z7467,(R u1 Z9 1)⟩,⟨(R u16 Z792 16),Z4748,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (R Z5769 u32 32) u96 96) u112 112),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2491 49),Z6830,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z165,Z3539,(R Z7600 u116 116),Z165⟩,⟨(R Z1068 u29 29),Z4982,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u109 Z1918 109),Z6112,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),Z6943,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,Z3756,Z7776,Z309⟩,⟨Z1283,(R (R Z5173 u78 78) u112 112),Z1283,Z1283⟩,⟨Z2064,Z6422,Z2064,Z2064⟩,⟨Z2959,Z7071,Z2959,Z2959⟩⟩,⟨⟨Z509,Z3984,Z509,Z509⟩,⟨(R Z1410 u92 92),(R (R Z5470 u32 32) u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),(R Z6682 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3119 45),(R Z7256 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z7487,(R u65 Z31 65)⟩,⟨Z908,(R Z4785 u87 87),Z908,Z908⟩,⟨Z1772,(R Z5854 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z6852,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z188,Z3581,Z7628,Z188⟩,⟨(R Z1119 u24 24),(R Z5048 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1967,Z6198,Z1967,Z1967⟩,⟨(R u120 Z2772 120),Z6968,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z351 u87 87),Z3795,Z7795,(R Z351 u87 87)⟩,⟨Z1316,(R (R Z5270 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2097 u112 112),Z6520,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2985,(R Z7128 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u16 Z576 16),(R Z4157 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1438 u32 32),(R (R (R (R Z5546 u32 32) u87 87) u96 96) u112 112),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u45 Z2307 45),Z6725,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3179,Z7400,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3447,(R Z7530 u92 92),(R u65 Z64 65)⟩,⟨Z970,(R (R Z4860 u32 32) u96 96),Z970,Z970⟩,⟨(R u107 Z1830 107),Z6006,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),(R Z6877 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7714,(R u65 Z232 65)⟩,⟨(R u88 Z1137 88),(R Z5095 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1990,Z6314,Z1990,Z1990⟩,⟨(R Z2811 u56 56),(R Z7000 u92 92),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u88 Z385 88),Z3830,(R Z7835 u116 116),(R u88 Z385 88)⟩,⟨Z1342,(R (R Z5353 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2199,(R Z6564 u92 92),Z2199,Z2199⟩,⟨(R u43 Z3018 43),(R Z7164 u116 116),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4430 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1509 93),(R (R Z5614 u32 32) u96 96),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2324 109),(R Z6754 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3201,Z7421,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,Z7561,(R u65 Z118 65)⟩,⟨Z1004,(R Z4909 u78 78),Z1004,Z1004⟩,⟨Z1864,Z6066,Z1864,Z1864⟩,⟨(R Z2649 u56 56),(R Z6907 u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z273,Z3689,(R Z7738 u92 92),Z273⟩,⟨(R Z1173 u24 24),(R Z5130 u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2038,Z6346,Z2038,Z2038⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7022 u116 116),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨Z1374,Z5402,Z1374,Z1374⟩,⟨(R u107 Z2226 107),Z6608,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3073,(R Z7217 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z761,(R (R Z4578 u32 32) u96 96),Z761,Z761⟩,⟨(R Z1545 u32 32),Z5685,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u109 Z2360 109),(R Z6796 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3236,(R (R Z7448 u92 92) u116 116),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z7474 u116 116),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4753 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2502 49),(R Z6839 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z174,Z3553,Z7608,Z174⟩,⟨(R Z1091 u87 87),Z4993,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),Z6134,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,Z6950,Z2734,Z2734⟩⟩,⟨⟨Z323,Z3761,Z7781,Z323⟩,⟨(R u93 Z1292 93),(R (R Z5186 u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2074 u56 56),Z6436,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2963,Z7078,Z2963,Z2963⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4012 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1417,Z5474,Z1417,Z1417⟩,⟨(R u43 Z2248 43),Z6698,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7261,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,Z7497,(R u1 Z36 1)⟩,⟨Z926,Z4792,Z926,Z926⟩,⟨Z1779,Z5960,Z1779,Z1779⟩,⟨Z2522,Z6856,Z2522,Z2522⟩⟩,⟨⟨Z192,Z3598,(R Z7688 u92 92),Z192⟩,⟨(R u88 Z1124 88),(R Z5066 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1975,Z6218,Z1975,Z1975⟩,⟨(R u120 Z2776 120),Z6983,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z355 16),Z3810,(R Z7803 u116 116),(R u16 Z355 16)⟩,⟨Z1320,(R (R Z5275 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6532,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2989,Z7139,Z2989,Z2989⟩⟩,⟨⟨Z589,(R Z4184 u78 78),Z589,Z589⟩,⟨(R u93 Z1495 93),(R Z5552 u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z6733,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3184,(R Z7406 u116 116),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R Z7534 u116 116),(R u65 Z68 65)⟩,⟨(R Z984 u87 87),(R (R Z4865 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1844,Z6016,Z1844,Z1844⟩,⟨(R u113 Z2558 113),Z6883,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3656,(R Z7723 u116 116),Z244⟩,⟨Z1146,(R (R Z5103 u78 78) u87 87),Z1146,Z1146⟩,⟨Z1994,Z6322,Z1994,Z1994⟩,⟨(R u120 Z2818 120),(R Z7004 u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z392,Z3847,Z7841,Z392⟩,⟨Z1352,(R (R Z5375 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2203,Z6574,Z2203,Z2203⟩,⟨(R u107 Z3035 107),(R Z7192 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4554 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1515 93),Z5629,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2328 109),Z6763,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3205,Z7436,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,Z7584,(R u65 Z128 65)⟩,⟨(R u88 Z1016 88),(R Z4918 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1876,Z6072,Z1876,Z1876⟩,⟨(R Z2653 u56 56),Z6915,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z286,Z3707,(R Z7750 u92 92),Z286⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2046,Z6366,Z2046,Z2046⟩,⟨(R u113 Z2921 113),Z7026,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z480,Z3880,Z480,Z480⟩,⟨Z1383,Z5416,Z1383,Z1383⟩,⟨(R u107 Z2230 107),Z6628,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3077,(R Z7238 u92 92),Z3077,Z3077⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4586 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1563,(R (R Z5755 u32 32) u96 96),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6802,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3258,(R Z7452 u92 92),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z7478,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4760 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,(R (R (R Z5780 u32 32) u96 96) u112 112),Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z6844 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3561,(R Z7618 u116 116),Z178⟩,⟨Z1102,(R (R Z5014 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1953,Z6156,Z1953,Z1953⟩,⟨(R Z2756 u56 56),Z6958,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z333,Z3765,Z7786,Z333⟩,⟨Z1308,(R (R Z5198 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2079,Z6448,Z2079,Z2079⟩,⟨Z2972,Z7088,Z2972,Z2972⟩⟩,⟨⟨(R u107 Z547 107),Z4076,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1427,Z5485,Z1427,Z1427⟩,⟨(R u107 Z2270 107),Z6708,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7271,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3388,(R Z7522 u92 92),(R u1 Z40 1)⟩,⟨Z933,Z4798,Z933,Z933⟩,⟨Z1784,Z5976,Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z6863,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3604,(R Z7693 u92 92),(R u1 Z199 1)⟩,⟨Z1128,(R Z5079 u78 78),Z1128,Z1128⟩,⟨Z1981,Z6296,Z1981,Z1981⟩,⟨Z2785,Z6991,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z362 16),Z3816,Z7819,(R u16 Z362 16)⟩,⟨Z1324,(R (R Z5317 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2176,(R Z6540 u92 92),Z2176,Z2176⟩,⟨Z2994,Z7144,Z2994,Z2994⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4274 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5580 u87 87) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6739,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3191,Z7412,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z87,Z3463,Z7543,Z87⟩,⟨Z989,(R Z4871 u112 112),Z989,Z989⟩,⟨Z1853,Z6042,Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6895,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z3674,Z7729,Z262⟩,⟨Z1162,(R (R (R Z5110 u78 78) u87 87) u112 112),Z1162,Z1162⟩,⟨Z2006,Z6328,Z2006,Z2006⟩,⟨(R u120 Z2868 120),Z7008,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z406,Z3860,(R Z7845 u116 116),Z406⟩,⟨(R Z1356 u92 92),(R (R Z5380 u32 32) u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2212 43),Z6588,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),Z7198,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4562 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1519,(R (R Z5665 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u45 Z2332 45),(R Z6783 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z7440,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z154,Z3517,(R Z7590 u92 92),Z154⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z4942 u32 32) u96 96),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1885,(R Z6082 u116 116),Z1885,Z1885⟩,⟨(R u49 Z2688 49),Z6935,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3713,(R (R Z7762 u92 92) u116 116),(R Z295 u78 78)⟩,⟨Z1257,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1257,Z1257⟩,⟨Z2050,Z6388,Z2050,Z2050⟩,⟨(R u113 Z2937 113),(R Z7030 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z489,Z3884,Z489,Z489⟩,⟨Z1399,Z5441,Z1399,Z1399⟩,⟨(R u107 Z2235 107),Z6646,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3099 u116 116),Z7246,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u16 Z778 16),Z4616,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1590,(R (R Z5760 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6810,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3263,(R Z7456 u116 116),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3276,Z7461,(R u1 Z4 1)⟩,⟨(R u16 Z786 16),Z4738,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1611 93),(R (R Z5766 u32 32) u96 96),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u16 Z2455 16),Z6815,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z162,Z3525,Z7597,Z162⟩,⟨(R Z1064 u29 29),Z4958,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1890,Z6098,Z1890,Z1890⟩,⟨(R u113 Z2714 113),Z6940,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3722,Z7772,Z300⟩,⟨Z1278,(R (R Z5167 u78 78) u112 112),Z1278,Z1278⟩,⟨Z2058,Z6414,Z2058,Z2058⟩,⟨Z2950,Z7036,Z2950,Z2950⟩⟩,⟨⟨(R Z506 u78 78),(R Z3979 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1407 u92 92),(R (R Z5466 u32 32) u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2240 107),Z6670,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3104 u92 92) u116 116),(R Z7253 u92 92),(R (R Z3104 u92 92) u116 116),(R (R Z3104 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,Z7483,(R u65 Z28 65)⟩,⟨Z905,Z4768,Z905,Z905⟩,⟨Z1769,(R (R Z5788 u32 32) u96 96),Z1769,Z1769⟩,⟨(R u113 Z2513 113),Z6849,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z185,Z3575,(R Z7625 u116 116),Z185⟩,⟨Z1113,(R (R Z5020 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1964,Z6178,Z1964,Z1964⟩,⟨(R u120 Z2764 120),Z6965,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z348,Z3774,Z7791,Z348⟩,⟨Z1313,(R (R Z5248 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2088,(R Z6514 u116 116),Z2088,Z2088⟩,⟨Z2979,Z7103,Z2979,Z2979⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1435 u32 32),(R (R (R Z5543 u32 32) u87 87) u96 96),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2278 107),(R Z6721 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3171,Z7289,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,(R Z7527 u92 92),(R u1 Z45 1)⟩,⟨Z959,(R (R Z4839 u32 32) u96 96),Z959,Z959⟩,⟨(R u107 Z1819 107),Z5994,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),Z6872,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z7702,(R u65 Z226 65)⟩,⟨(R u88 Z1134 88),(R (R Z5088 u78 78) u87 87),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1987,(R Z6309 u92 92),Z1987,Z1987⟩,⟨(R Z2808 u56 56),(R (R Z6996 u92 92) u116 116),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z376 u24 24),Z3823,Z7831,(R Z376 u24 24)⟩,⟨Z1338,(R Z5337 u87 87),Z1338,Z1338⟩,⟨Z2196,(R Z6556 u92 92),Z2196,Z2196⟩,⟨Z2999,Z7160,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4382 u32 32) u87 87) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1505 93),(R (R Z5610 u32 32) u96 96),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2321 109),Z6745,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3198,(R Z7418 u116 116),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,Z7556,(R u65 Z115 65)⟩,⟨Z998,(R Z4905 u78 78),Z998,Z998⟩,⟨Z1861,(R Z6062 u92 92),Z1861,Z1861⟩,⟨(R u113 Z2617 113),Z6902,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z269,Z3684,(R Z7735 u92 92),Z269⟩,⟨Z1167,(R Z5126 u78 78),Z1167,Z1167⟩,⟨Z2022,Z6340,Z2022,Z2022⟩,⟨(R u120 Z2880 120),(R Z7017 u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨Z1362,Z5387,Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z6598,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3065,Z7212,Z3065,Z3065⟩⟩,⟨⟨(R u16 Z730 16),(R (R (R Z4570 u32 32) u96 96) u112 112),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R (R Z1540 u29 29) u32 32),(R (R Z5671 u32 32) u96 96),(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u45 Z2337 45),(R Z6788 u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3232,(R Z7445 u92 92),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u120 Z3295 120),Z7468,(R u1 Z12 1)⟩,⟨(R u16 Z795 16),Z4749,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5771 u32 32) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z6833,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z166,Z3540,Z7601,Z166⟩,⟨(R u93 Z1076 93),(R Z4986 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1924 109),Z6116,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),Z6944,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z310,Z3758,(R Z7777 u116 116),Z310⟩,⟨Z1284,(R Z5175 u78 78),Z1284,Z1284⟩,⟨Z2067,Z6426,Z2067,Z2067⟩,⟨Z2960,(R Z7072 u92 92),Z2960,Z2960⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4009 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1411 u92 92),(R (R Z5471 u32 32) u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2245 43),(R Z6686 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3134 109),Z7258,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,Z7488,(R u65 Z32 65)⟩,⟨Z920,(R (R Z4789 u32 32) u96 96),Z920,Z920⟩,⟨Z1774,(R Z5867 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z6853,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z189,Z3582,Z7629,Z189⟩,⟨(R Z1121 u24 24),(R Z5057 u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,Z6206,Z1969,Z1969⟩,⟨(R u120 Z2773 120),Z6969,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z352 u87 87),Z3797,Z7796,(R Z352 u87 87)⟩,⟨Z1317,(R (R Z5271 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6526,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2986,(R Z7136 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u16 Z577 16),(R Z4166 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1439 u32 32),(R (R (R Z5548 u32 32) u87 87) u96 96),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u45 Z2309 45),(R Z6726 u116 116),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3180,(R Z7401 u92 92),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7531,(R u65 Z65 65)⟩,⟨Z971,(R (R Z4861 u32 32) u96 96),Z971,Z971⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6879,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,Z7716,(R u65 Z233 65)⟩,⟨Z1138,(R (R Z5097 u78 78) u112 112),Z1138,Z1138⟩,⟨Z1991,Z6316,Z1991,Z1991⟩,⟨(R Z2812 u56 56),Z7001,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z386,Z3842,(R Z7836 u116 116),Z386⟩,⟨Z1343,Z5360,Z1343,Z1343⟩,⟨Z2200,(R Z6566 u92 92),Z2200,Z2200⟩,⟨(R u107 Z3028 107),(R Z7166 u116 116),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4432 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1510 93),(R (R Z5615 u32 32) u96 96),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2325 109),Z6755,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,Z7422,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,Z7563,(R u65 Z125 65)⟩,⟨Z1005,(R (R (R Z4911 u32 32) u78 78) u96 96),Z1005,Z1005⟩,⟨Z1867,Z6067,Z1867,Z1867⟩,⟨(R Z2650 u56 56),Z6908,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z277,Z3690,(R Z7739 u92 92),Z277⟩,⟨Z1174,(R (R Z5133 u78 78) u112 112),Z1174,Z1174⟩,⟨Z2041,Z6348,Z2041,Z2041⟩,⟨(R u120 (R Z2887 u116 116) 120),Z7023,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨Z1375,Z5405,Z1375,Z1375⟩,⟨(R u107 Z2227 107),Z6616,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3074,Z7218,Z3074,Z3074⟩⟩,⟨⟨Z764,(R (R Z4580 u32 32) u96 96),Z764,Z764⟩,⟨(R u93 Z1550 93),Z5705,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2361 109),Z6797,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R Z7449 u92 92),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z7475,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4754 u78 78) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5776 u32 32) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6841 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3555,Z7612,Z175⟩,⟨Z1095,Z4994,Z1095,Z1095⟩,⟨(R u109 Z1936 109),Z6136,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2743,Z6953,Z2743,Z2743⟩⟩,⟨⟨Z328,Z3762,(R Z7782 u116 116),Z328⟩,⟨(R u93 Z1293 93),(R Z5190 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2075 u56 56),Z6438,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2965,Z7079,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z531 43),(R Z4031 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1421,(R Z5476 u112 112),Z1421,Z1421⟩,⟨(R u43 Z2249 43),Z6700,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),Z7263,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,(R Z7512 u92 92),(R u1 Z37 1)⟩,⟨Z930,Z4793,Z930,Z930⟩,⟨Z1780,Z5962,Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6857,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z193,Z3599,(R Z7690 u92 92),Z193⟩,⟨(R u88 Z1125 88),(R Z5070 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1976,Z6226,Z1976,Z1976⟩,⟨Z2777,(R Z6987 u116 116),Z2777,Z2777⟩⟩,⟨⟨Z357,Z3811,Z7814,Z357⟩,⟨Z1321,(R (R Z5276 u32 32) u96 96),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6534 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2990,(R Z7140 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z593,(R (R Z4214 u32 32) u96 96),Z593,Z593⟩,⟨(R u93 Z1496 93),(R (R Z5554 u87 87) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6734,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3185,Z7407,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,Z7535,(R u65 Z69 65)⟩,⟨(R Z985 u87 87),(R (R Z4866 u32 32) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1847,Z6026,Z1847,Z1847⟩,⟨Z2575,Z6886,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3665,(R Z7725 u116 116),Z247⟩,⟨Z1159,(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),Z1159,Z1159⟩,⟨Z1995,Z6324,Z1995,Z1995⟩,⟨(R u120 Z2819 120),Z7005,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u88 Z395 88),Z3854,Z7842,(R u88 Z395 88)⟩,⟨Z1353,(R (R Z5376 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2204,(R Z6582 u116 116),Z2204,Z2204⟩,⟨(R u107 Z3037 107),Z7193,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4556 u32 32) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u93 Z1516 93),Z5630,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2329,Z6779,Z2329,Z2329⟩,⟨Z3206,Z7437,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7586,(R u65 Z130 65)⟩,⟨Z1018,(R (R Z4927 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1878,Z6074,Z1878,Z1878⟩,⟨(R Z2654 u56 56),Z6916,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z289,Z3708,(R Z7752 u92 92),Z289⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2047,Z6368,Z2047,Z2047⟩,⟨(R u113 Z2924 113),(R Z7027 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,⟨Z1385,(R (R (R Z5421 u32 32) u87 87) u96 96),Z1385,Z1385⟩,⟨(R u107 Z2232 107),Z6630,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3078,Z7239,Z3078,Z3078⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4588 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R (R Z5756 u32 32) u96 96) u112 112),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6805,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3260,Z7453,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R Z7479 u116 116),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4763 u78 78) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R Z6845 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z180,Z3566,Z7619,Z180⟩,⟨Z1103,(R (R Z5015 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1955,Z6164,Z1955,Z1955⟩,⟨(R Z2757 u56 56),Z6960,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z335,Z3767,(R Z7787 u116 116),Z335⟩,⟨Z1309,(R Z5203 u112 112),Z1309,Z1309⟩,⟨(R u120 Z2081 120),(R Z6496 u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2973,Z7091,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4082 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1428,(R Z5489 u112 112),Z1428,Z1428⟩,⟨(R u107 Z2271 107),Z6710,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7277,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3390,(R Z7523 u92 92),(R u1 Z41 1)⟩,⟨Z934,(R (R Z4803 u32 32) u96 96),Z934,Z934⟩,⟨(R u43 Z1789 43),Z5978,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),Z6865,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3606,(R Z7695 u92 92),(R u1 Z200 1)⟩,⟨Z1129,(R Z5080 u78 78),Z1129,Z1129⟩,⟨Z1982,Z6298,Z1982,Z1982⟩,⟨Z2787,(R Z6992 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z364 16),Z3817,Z7822,(R u16 Z364 16)⟩,⟨Z1325,Z5319,Z1325,Z1325⟩,⟨Z2177,(R Z6542 u92 92),Z2177,Z2177⟩,⟨Z2995,Z7152,Z2995,Z2995⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4286,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1500 93),(R Z5585 u87 87),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2317 109),Z6740,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3193,(R Z7413 u92 92),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z7545,Z88⟩,⟨Z991,Z4880,Z991,Z991⟩,⟨Z1856,Z6044,Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z6896 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3675,Z7730,Z263⟩,⟨Z1163,(R (R Z5112 u78 78) u87 87),Z1163,Z1163⟩,⟨Z2017,(R Z6330 u116 116),Z2017,Z2017⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z7011 u116 116),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z7847 u116 116),(R u1 Z414 1)⟩,⟨Z1358,(R (R Z5381 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u43 Z2213 43),Z6592,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),Z7200,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z688,(R (R Z4564 u32 32) u96 96),Z688,Z688⟩,⟨Z1536,(R (R Z5666 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u45 Z2333 45),Z6784,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3210,Z7441,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z158,Z3519,(R (R Z7592 u92 92) u116 116),Z158⟩,⟨Z1042,Z4946,Z1042,Z1042⟩,⟨(R Z1886 u116 116),(R Z6084 u116 116),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u49 Z2694 49),(R Z6936 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z296,Z3715,(R Z7764 u92 92),Z296⟩,⟨Z1258,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1258,Z1258⟩,⟨Z2051,Z6398,Z2051,Z2051⟩,⟨Z2942,Z7031,Z2942,Z2942⟩⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,⟨Z1400,(R (R Z5444 u32 32) u96 96),Z1400,Z1400⟩,⟨(R u107 Z2236 107),Z6650,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3100 u92 92) u116 116),Z7247,(R (R Z3100 u92 92) u116 116),(R (R Z3100 u92 92) u116 116)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4676 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1591,(R (R Z5761 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6811,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3264,Z7457,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3290 u32 32) u56 56),(R Z7463 u116 116),(R u1 Z5 1)⟩,⟨(R u16 Z788 16),(R (R Z4741 u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1614 93),(R (R Z5767 u32 32) u96 96),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2456,Z6817,Z2456,Z2456⟩⟩,⟨⟨Z163,Z3528,Z7598,Z163⟩,⟨Z1065,(R (R (R Z4969 u32 32) u87 87) u96 96),Z1065,Z1065⟩,⟨(R u45 Z1892 45),Z6100,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z6941 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z303,Z3733,Z7773,Z303⟩,⟨(R Z1279 u29 29),(R Z5169 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2060,Z6416,Z2060,Z2060⟩,⟨Z2952,Z7068,Z2952,Z2952⟩⟩,⟨⟨(R Z507 u78 78),(R Z3980 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1408 u92 92),(R (R Z5467 u32 32) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2241 107),(R Z6674 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3108 45),(R Z7254 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,Z7484,(R u65 Z29 65)⟩,⟨Z906,(R (R Z4774 u32 32) u96 96),Z906,Z906⟩,⟨Z1770,(R Z5791 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6850,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z186,Z3578,(R Z7626 u116 116),Z186⟩,⟨Z1114,Z5021,Z1114,Z1114⟩,⟨Z1965,Z6182,Z1965,Z1965⟩,⟨Z2768,(R Z6966 u116 116),Z2768,Z2768⟩⟩,⟨⟨(R Z349 u87 87),Z3793,Z7792,(R Z349 u87 87)⟩,⟨Z1314,(R (R Z5268 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u120 Z2091 120),(R Z6516 u116 116),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2983,Z7119,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4151 u32 32) u78 78) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1436 u32 32),(R (R (R Z5544 u32 32) u87 87) u96 96),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u45 Z2299 45),Z6722,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3173,Z7292,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R Z7528 u92 92),(R u65 Z62 65)⟩,⟨Z960,(R Z4844 u112 112),Z960,Z960⟩,⟨(R u107 Z1827 107),Z5996,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z6873,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,Z7703,(R u65 Z227 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1988,(R Z6310 u92 92),Z1988,Z1988⟩,⟨(R Z2809 u56 56),(R Z6997 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z380,Z3824,Z7832,Z380⟩,⟨Z1339,(R Z5338 u87 87),Z1339,Z1339⟩,⟨Z2197,(R Z6560 u92 92),Z2197,Z2197⟩,⟨(R u43 Z3005 43),Z7162,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4384 u32 32) u87 87) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1506 93),(R (R Z5611 u32 32) u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2322 109),Z6747,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3199,Z7419,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R Z7557 u116 116),(R u65 Z116 65)⟩,⟨Z999,(R Z4906 u78 78),Z999,Z999⟩,⟨Z1862,(R Z6064 u92 92),Z1862,Z1862⟩,⟨(R Z2626 u116 116),Z6903,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z270,Z3686,(R (R Z7736 u92 92) u116 116),Z270⟩,⟨Z1168,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1168,Z1168⟩,⟨Z2032,Z6342,Z2032,Z2032⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7018,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨Z1365,Z5389,Z1365,Z1365⟩,⟨(R u43 Z2224 43),Z6599,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3067,Z7214,Z3067,Z3067⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4571 u32 32) u96 96) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1541 u29 29) u32 32),Z5672,(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,⟨(R u45 Z2338 45),Z6789,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3234,(R Z7446 u92 92),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3301 120),(R Z7469 u116 116),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4750,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5772 u32 32) u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2496 49),Z6835,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z167,Z3542,Z7602,Z167⟩,⟨(R u93 Z1077 93),Z4988,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1925 109),Z6118,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),Z6945,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z314,Z3759,Z7778,Z314⟩,⟨(R u93 Z1286 93),(R (R Z5184 u78 78) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2072 u56 56),(R Z6430 u116 116),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2961,Z7073,Z2961,Z2961⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4010 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1415,(R (R Z5472 u32 32) u96 96),Z1415,Z1415⟩,⟨(R u43 Z2246 43),Z6694,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3137 109),Z7259,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R Z7491 u92 92),(R u65 Z34 65)⟩,⟨Z923,Z4790,Z923,Z923⟩,⟨Z1775,Z5954,Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z6854,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z190,Z3585,Z7631,Z190⟩,⟨(R u88 Z1122 88),(R (R Z5059 u78 78) u87 87),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1970,Z6210,Z1970,Z1970⟩,⟨(R u120 Z2774 120),Z6970,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z353,Z3799,Z7797,Z353⟩,⟨Z1318,(R (R (R Z5272 u32 32) u96 96) u112 112),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6528,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2987,Z7137,Z2987,Z2987⟩⟩,⟨⟨Z579,(R Z4168 u78 78),Z579,Z579⟩,⟨(R u93 Z1493 93),(R (R (R Z5549 u32 32) u87 87) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z6727,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3181,Z7402,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7532,(R u65 Z66 65)⟩,⟨Z982,(R (R Z4862 u32 32) u96 96),Z982,Z982⟩,⟨Z1837,(R Z6010 u116 116),Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6880,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3653,Z7721,(R u65 Z237 65)⟩,⟨Z1140,(R Z5099 u78 78),Z1140,Z1140⟩,⟨Z1992,Z6318,Z1992,Z1992⟩,⟨(R u120 Z2815 120),Z7002,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u88 Z389 88),Z3843,Z7837,(R u88 Z389 88)⟩,⟨Z1350,(R (R Z5373 u32 32) u96 96),Z1350,Z1350⟩,⟨Z2201,(R Z6568 u92 92),Z2201,Z2201⟩,⟨(R u107 Z3031 107),Z7189,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4474 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1513 93),(R (R Z5616 u32 32) u96 96),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2326 109),Z6758,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3203,(R Z7434 u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z7564,(R u65 Z126 65)⟩,⟨Z1009,(R Z4912 u78 78),Z1009,Z1009⟩,⟨Z1870,Z6068,Z1870,Z1870⟩,⟨(R Z2651 u56 56),Z6910,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z283,Z3691,(R Z7740 u92 92),Z283⟩,⟨(R u88 Z1239 88),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2043,Z6350,Z2043,Z2043⟩,⟨Z2893,Z7024,Z2893,Z2893⟩⟩,⟨⟨Z475,Z3877,Z475,Z475⟩,⟨Z1381,(R Z5411 u112 112),Z1381,Z1381⟩,⟨(R u107 Z2228 107),Z6620,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3075,Z7225,Z3075,Z3075⟩⟩,⟨⟨Z767,(R (R Z4582 u32 32) u96 96),Z767,Z767⟩,⟨(R u93 Z1552 93),(R (R Z5753 u32 32) u96 96),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2363 109),Z6800,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3246,(R Z7450 u92 92),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z7476,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5777 u32 32) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6842 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,Z3557,(R Z7613 u116 116),Z176⟩,⟨Z1100,(R (R Z5012 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1939,(R Z6152 u116 116),Z1939,Z1939⟩,⟨Z2754,(R Z6954 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z330,Z3763,Z7783,Z330⟩,⟨Z1304,(R Z5191 u78 78),Z1304,Z1304⟩,⟨Z2076,Z6442,Z2076,Z2076⟩,⟨Z2968,Z7081,Z2968,Z2968⟩⟩,⟨⟨(R u107 Z542 107),(R Z4032 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1422,Z5481,Z1422,Z1422⟩,⟨(R u43 Z2250 43),Z6704,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3145 109),Z7264,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,Z7513,(R u1 Z38 1)⟩,⟨Z931,(R Z4794 u112 112),Z931,Z931⟩,⟨Z1781,Z5970,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z6858 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3601,(R Z7691 u92 92),Z194⟩,⟨Z1126,(R Z5076 u78 78),Z1126,Z1126⟩,⟨Z1979,Z6230,Z1979,Z1979⟩,⟨Z2778,Z6988,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z358 16),Z3813,Z7817,(R u16 Z358 16)⟩,⟨Z1322,Z5278,Z1322,Z1322⟩,⟨Z2155,(R Z6536 u92 92),Z2155,Z2155⟩,⟨Z2991,Z7141,Z2991,Z2991⟩⟩,⟨⟨Z606,(R (R Z4216 u32 32) u96 96),Z606,Z606⟩,⟨(R u93 Z1497 93),(R Z5559 u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6735,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3188,Z7408,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,Z7536,(R u65 Z70 65)⟩,⟨Z986,(R (R Z4867 u32 32) u96 96),Z986,Z986⟩,⟨Z1849,Z6028,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6888,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z251,Z3671,(R Z7726 u116 116),Z251⟩,⟨Z1160,(R (R Z5107 u78 78) u87 87),Z1160,Z1160⟩,⟨Z1996,Z6325,Z1996,Z1996⟩,⟨(R u120 Z2821 120),Z7006,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u88 Z398 88),Z3858,(R Z7843 u116 116),(R u88 Z398 88)⟩,⟨(R Z1354 u92 92),(R (R (R Z5377 u32 32) u96 96) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2205,(R Z6584 u116 116),Z2205,Z2205⟩,⟨(R u107 Z3041 107),Z7195,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4558 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1517 93),(R (R Z5663 u32 32) u96 96),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2330 45),Z6780,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3207,Z7438,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z7587,Z139⟩,⟨(R u88 Z1021 88),Z4934,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1881,Z6078,Z1881,Z1881⟩,⟨Z2681,Z6932,Z2681,Z2681⟩⟩,⟨⟨Z292,Z3710,(R (R Z7754 u92 92) u116 116),Z292⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨Z2048,Z6372,Z2048,Z2048⟩,⟨(R u113 Z2928 113),(R Z7028 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,⟨Z1397,(R (R Z5433 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R Z6634 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3079,Z7242,Z3079,Z3079⟩⟩,⟨⟨(R Z775 u80 80),Z4589,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1572,(R (R Z5758 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6808 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3261,Z7454,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R Z7480 u116 116),(R u65 Z25 65)⟩,⟨Z883,(R Z4765 u78 78),Z883,Z883⟩,⟨Z1755,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6846 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z181,Z3570,Z7620,Z181⟩,⟨Z1104,(R (R (R Z5016 u32 32) u96 96) u112 112),Z1104,Z1104⟩,⟨Z1956,Z6168,Z1956,Z1956⟩,⟨Z2759,(R Z6961 u92 92),Z2759,Z2759⟩⟩,⟨⟨Z341,Z3769,(R Z7788 u116 116),Z341⟩,⟨Z1310,(R (R Z5212 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2082,Z6498,Z2082,Z2082⟩,⟨Z2975,Z7094,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4084 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1429,(R (R (R Z5511 u32 32) u87 87) u96 96),Z1429,Z1429⟩,⟨(R u107 Z2272 107),Z6712,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3158,Z7282,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R Z7524 u92 92),(R u1 Z42 1)⟩,⟨Z936,(R (R (R Z4816 u32 32) u87 87) u96 96),Z936,Z936⟩,⟨(R u43 Z1792 43),Z5986,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),(R Z6869 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R Z7696 u92 92),(R u1 Z206 1)⟩,⟨Z1131,(R Z5081 u78 78),Z1131,Z1131⟩,⟨Z1984,Z6300,Z1984,Z1984⟩,⟨Z2802,(R Z6993 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z366,Z3818,(R Z7823 u116 116),Z366⟩,⟨Z1326,(R (R (R Z5330 u32 32) u87 87) u96 96),Z1326,Z1326⟩,⟨Z2178,(R (R Z6550 u92 92) u116 116),Z2178,Z2178⟩,⟨Z2996,Z7155,Z2996,Z2996⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4330 u32 32) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1501 93),(R (R Z5588 u32 32) u96 96),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2318 109),Z6741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,Z7414,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R Z7552 u116 116),(R u1 Z89 1)⟩,⟨Z992,Z4881,Z992,Z992⟩,⟨Z1857,Z6046,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6897,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z264,Z3677,Z7732,Z264⟩,⟨Z1164,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1164,Z1164⟩,⟨Z2018,(R Z6332 u116 116),Z2018,Z2018⟩,⟨(R u120 Z2874 120),Z7012,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3862,Z7851,(R u1 Z417 1)⟩,⟨(R Z1359 u92 92),Z5382,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2214 43),Z6594,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3047,Z7201,Z3047,Z3047⟩⟩,⟨⟨Z696,(R (R Z4566 u32 32) u96 96),Z696,Z696⟩,⟨Z1537,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1537,Z1537⟩,⟨(R u45 Z2334 45),Z6785,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z159,Z3521,(R Z7593 u92 92),Z159⟩,⟨Z1045,(R Z4947 u112 112),Z1045,Z1045⟩,⟨(R Z1887 u116 116),Z6086,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u113 Z2708 113),Z6937,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3716,(R Z7765 u92 92),(R Z297 u78 78)⟩,⟨Z1270,(R Z5157 u78 78),Z1270,Z1270⟩,⟨Z2053,Z6400,Z2053,Z2053⟩,⟨Z2946,Z7032,Z2946,Z2946⟩⟩,⟨⟨Z500,Z3886,Z500,Z500⟩,⟨Z1401,Z5446,Z1401,Z1401⟩,⟨(R u107 Z2237 107),(R Z6654 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3101 u92 92),(R Z7248 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4704 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1592,(R (R Z5762 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6812,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3265,Z7458,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3291,Z7464,(R u1 Z8 1)⟩,⟨(R u16 Z790 16),(R Z4746 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1617,(R (R Z5768 u32 32) u96 96),Z1617,Z1617⟩,⟨(R u49 Z2490 49),(R Z6829 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z164,Z3531,Z7599,Z164⟩,⟨(R Z1067 u29 29),(R (R Z4981 u32 32) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1913,Z6110,Z1913,Z1913⟩,⟨(R u113 Z2719 113),Z6942,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z3735,Z7775,Z308⟩,⟨(R u93 Z1281 93),(R Z5170 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2062,Z6418,Z2062,Z2062⟩,⟨Z2958,Z7069,Z2958,Z2958⟩⟩,⟨⟨(R Z508 u78 78),Z3983,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1409 u92 92),(R (R (R Z5468 u32 32) u96 96) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2243 43),(R Z6676 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3117 45),(R Z7255 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,Z7485,(R u65 Z30 65)⟩,⟨Z907,Z4781,Z907,Z907⟩,⟨Z1771,(R Z5845 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2515 113),(R Z6851 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z187,Z3579,Z7627,Z187⟩,⟨Z1115,(R Z5024 u112 112),Z1115,Z1115⟩,⟨Z1966,(R Z6194 u92 92),Z1966,Z1966⟩,⟨(R u120 Z2771 120),Z6967,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z350 u87 87),Z3794,Z7793,(R Z350 u87 87)⟩,⟨Z1315,(R (R Z5269 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u120 Z2094 120),Z6518,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2984,Z7126,Z2984,Z2984⟩⟩,⟨⟨Z565,(R (R (R Z4152 u32 32) u78 78) u96 96),Z565,Z565⟩,⟨Z1437,(R (R (R Z5545 u32 32) u87 87) u96 96),Z1437,Z1437⟩,⟨(R u45 Z2300 45),Z6724,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3176,Z7398,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R Z7529 u92 92),(R u65 Z63 65)⟩,⟨Z962,(R (R Z4859 u32 32) u96 96),Z962,Z962⟩,⟨(R u107 Z1828 107),Z6002,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R Z6874 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3639,Z7704,(R u65 Z231 65)⟩,⟨(R u88 Z1136 88),(R Z5094 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1989,(R Z6312 u92 92),Z1989,Z1989⟩,⟨(R Z2810 u56 56),(R Z6999 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u88 Z382 88),Z3825,(R Z7833 u116 116),(R u88 Z382 88)⟩,⟨Z1341,(R (R Z5342 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2198,(R Z6562 u92 92),Z2198,Z2198⟩,⟨(R u43 Z3009 43),(R Z7163 u116 116),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z639 u29 29),(R Z4388 u87 87),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R u93 Z1507 93),(R (R (R Z5612 u32 32) u96 96) u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2323 109),Z6751,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3200,Z7420,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R Z7560 u116 116),(R u65 Z117 65)⟩,⟨Z1003,(R Z4908 u78 78),Z1003,Z1003⟩,⟨Z1863,Z6065,Z1863,Z1863⟩,⟨Z2648,Z6906,Z2648,Z2648⟩⟩,⟨⟨Z272,Z3688,(R Z7737 u92 92),Z272⟩,⟨(R Z1169 u24 24),(R Z5129 u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2035,Z6344,Z2035,Z2035⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7021,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z469,Z3874,Z469,Z469⟩,⟨Z1368,Z5394,Z1368,Z1368⟩,⟨(R u43 Z2225 43),Z6600,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3070,Z7216,Z3070,Z3070⟩⟩,⟨⟨Z750,(R (R (R Z4572 u32 32) u96 96) u112 112),Z750,Z750⟩,⟨(R (R Z1542 u29 29) u32 32),Z5678,(R (R Z1542 u29 29) u32 32),(R (R Z1542 u29 29) u32 32)⟩,⟨(R u45 Z2339 45),Z6792,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3235,(R Z7447 u92 92),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3313 u96 96) u112 112),Z7473,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4752 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5773 u32 32) u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),Z6837,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z172,Z3543,Z7604,Z172⟩,⟨(R u93 Z1088 93),(R (R Z4992 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1930 109),(R Z6132 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,(R Z6949 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z320,Z3760,Z7779,Z320⟩,⟨(R u93 Z1287 93),(R (R Z5185 u78 78) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2073 u56 56),Z6434,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨Z2962,(R Z7077 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z512,(R (R Z4011 u32 32) u96 96),Z512,Z512⟩,⟨Z1416,Z5473,Z1416,Z1416⟩,⟨(R u43 Z2247 43),Z6696,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3139 109),(R Z7260 u116 116),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z7492,Z35⟩,⟨Z924,Z4791,Z924,Z924⟩,⟨Z1778,Z5956,Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z6855,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z191,Z3587,Z7632,Z191⟩,⟨(R u88 Z1123 88),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1973,(R Z6214 u116 116),Z1973,Z1973⟩,⟨(R u120 Z2775 120),(R Z6982 u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z354,Z3800,(R Z7798 u116 116),Z354⟩,⟨Z1319,(R (R Z5274 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6530,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2988,Z7138,Z2988,Z2988⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4172 u78 78) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5550 u32 32) u87 87) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2311 45),Z6730,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3182,Z7405,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z7533,(R u65 Z67 65)⟩,⟨(R Z983 u87 87),(R (R (R Z4863 u32 32) u96 96) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1838,(R Z6012 u116 116),Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6882,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3654,Z7722,(R u65 Z239 65)⟩,⟨Z1141,(R Z5101 u78 78),Z1141,Z1141⟩,⟨Z1993,Z6320,Z1993,Z1993⟩,⟨(R u120 Z2816 120),Z7003,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u88 Z391 88),Z3845,Z7839,(R u88 Z391 88)⟩,⟨Z1351,(R (R Z5374 u32 32) u96 96),Z1351,Z1351⟩,⟨Z2202,Z6572,Z2202,Z2202⟩,⟨(R u107 Z3033 107),Z7191,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4476 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1514 93),Z5622,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2327 109),Z6760,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3204,Z7435,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R Z7578 u92 92),(R u65 Z127 65)⟩,⟨(R Z1014 u24 24),(R (R Z4916 u78 78) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1874,Z6070,Z1874,Z1874⟩,⟨Z2652,(R Z6912 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z285,Z3694,(R (R Z7749 u92 92) u116 116),Z285⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2044,(R Z6362 u92 92),Z2044,Z2044⟩,⟨(R u49 Z2902 49),Z7025,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,⟨Z1382,Z5415,Z1382,Z1382⟩,⟨(R u107 Z2229 107),Z6626,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3076,Z7226,Z3076,Z3076⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4584 u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1554 93),(R (R Z5754 u32 32) u96 96),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6801 u116 116),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3255,(R Z7451 u92 92),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z7477,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4759 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R (R Z5778 u32 32) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R (R Z6843 u92 92) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z177,Z3559,Z7617,Z177⟩,⟨Z1101,(R (R Z5013 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1943,Z6154,Z1943,Z1943⟩,⟨(R Z2755 u56 56),Z6956,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z331,Z3764,Z7784,Z331⟩,⟨Z1307,(R Z5192 u78 78),Z1307,Z1307⟩,⟨(R u120 Z2078 120),Z6446,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2970,Z7086,Z2970,Z2970⟩⟩,⟨⟨(R u107 Z545 107),(R Z4068 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1423,(R Z5483 u112 112),Z1423,Z1423⟩,⟨(R u43 Z2252 43),Z6706,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7266,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,Z7520,(R u1 Z39 1)⟩,⟨Z932,Z4797,Z932,Z932⟩,⟨Z1782,Z5972,Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z6860,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3602,(R (R Z7692 u92 92) u116 116),(R u1 Z195 1)⟩,⟨Z1127,(R (R (R Z5078 u32 32) u78 78) u96 96),Z1127,Z1127⟩,⟨Z1980,Z6232,Z1980,Z1980⟩,⟨Z2780,Z6990,Z2780,Z2780⟩⟩,⟨⟨Z360,Z3814,(R Z7818 u116 116),Z360⟩,⟨Z1323,(R Z5304 u112 112),Z1323,Z1323⟩,⟨Z2175,(R Z6538 u92 92),Z2175,Z2175⟩,⟨Z2993,Z7142,Z2993,Z2993⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4236 u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1498 93),(R (R Z5578 u87 87) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),(R Z6738 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3189,Z7410,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,Z7538,(R u65 Z71 65)⟩,⟨(R Z988 u87 87),Z4868,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1850,Z6034,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6892,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z261,Z3672,Z7728,Z261⟩,⟨Z1161,(R (R Z5108 u78 78) u87 87),Z1161,Z1161⟩,⟨Z2003,Z6326,Z2003,Z2003⟩,⟨(R Z2839 u87 87),Z7007,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z401 u80 80),Z3859,(R Z7844 u116 116),(R Z401 u80 80)⟩,⟨(R Z1355 u92 92),(R (R Z5379 u32 32) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2206,Z6586,Z2206,Z2206⟩,⟨(R u107 Z3042 107),Z7196,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4560 u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1518 93),(R (R Z5664 u32 32) u96 96),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2331 45),Z6782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3208,(R Z7439 u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z141,Z3512,(R Z7588 u92 92),Z141⟩,⟨(R u88 Z1027 88),Z4939,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1884 u116 116),Z6080,(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u49 Z2682 49),Z6933,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3712,(R (R Z7759 u92 92) u116 116),(R Z294 u78 78)⟩,⟨Z1254,(R (R (R Z5154 u32 32) u78 78) u96 96),Z1254,Z1254⟩,⟨Z2049,Z6386,Z2049,Z2049⟩,⟨(R u113 Z2934 113),(R Z7029 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,⟨Z1398,Z5435,Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z6638,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3090,Z7244,Z3090,Z3090⟩⟩,⟨⟨Z776,Z4600,Z776,Z776⟩,⟨Z1589,(R (R Z5759 u32 32) u96 96),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6809,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3262,Z7455,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R Z7481 u116 116),(R u65 Z26 65)⟩,⟨Z894,(R Z4766 u78 78),Z894,Z894⟩,⟨Z1756,(R (R Z5786 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6847 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3572,Z7622,Z182⟩,⟨Z1105,(R (R Z5018 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1959,Z6174,Z1959,Z1959⟩,⟨(R u120 Z2762 120),Z6962,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z344,Z3771,(R Z7789 u116 116),Z344⟩,⟨Z1311,(R (R (R Z5225 u32 32) u87 87) u96 96),Z1311,Z1311⟩,⟨(R u120 Z2085 120),Z6502,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2976,(R Z7097 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u107 Z554 107),(R Z4124 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1433,(R (R (R Z5522 u32 32) u87 87) u96 96),Z1433,Z1433⟩,⟨(R u107 Z2276 107),Z6714,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3162,(R Z7283 u116 116),Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R Z7525 u92 92),(R u1 Z43 1)⟩,⟨Z941,(R Z4823 u87 87),Z941,Z941⟩,⟨(R u107 Z1815 107),(R Z5990 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z6870,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R Z7700 u116 116),(R u65 Z221 65)⟩,⟨(R u88 Z1132 88),(R (R Z5083 u78 78) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1985,Z6306,Z1985,Z1985⟩,⟨Z2805,(R Z6994 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u16 Z368 16),Z3820,Z7828,(R u16 Z368 16)⟩,⟨Z1327,(R Z5333 u87 87),Z1327,Z1327⟩,⟨Z2192,(R (R Z6552 u92 92) u116 116),Z2192,Z2192⟩,⟨Z2997,(R Z7158 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4332 u32 32) u96 96),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1503 93),Z5590,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2319 109),Z6742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3196,Z7415,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z7553,(R u1 Z91 1)⟩,⟨Z993,(R Z4895 u112 112),Z993,Z993⟩,⟨Z1858,Z6050,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6898,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z3680,(R Z7733 u92 92),Z267⟩,⟨Z1165,(R (R Z5122 u78 78) u112 112),Z1165,Z1165⟩,⟨Z2020,Z6334,Z2020,Z2020⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7015,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,Z7852,(R u65 Z437 65)⟩,⟨Z1360,Z5383,Z1360,Z1360⟩,⟨(R u43 Z2218 43),Z6596,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3052,(R Z7205 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z724,(R (R Z4568 u32 32) u96 96),Z724,Z724⟩,⟨Z1538,(R (R Z5669 u32 32) u96 96),Z1538,Z1538⟩,⟨(R u45 Z2335 45),Z6786,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3213,Z7443,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z160,Z3522,(R Z7595 u92 92),Z160⟩,⟨Z1046,Z4951,Z1046,Z1046⟩,⟨(R Z1888 u116 116),Z6088,(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u113 Z2712 113),Z6938,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3718,(R Z7768 u92 92),(R Z298 u78 78)⟩,⟨(R Z1275 u29 29),(R (R Z5160 u78 78) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2054,Z6406,Z2054,Z2054⟩,⟨Z2947,Z7033,Z2947,Z2947⟩⟩,⟨⟨Z501,Z3890,Z501,Z501⟩,⟨Z1403,(R (R Z5464 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u107 Z2238 107),Z6658,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3102 u92 92) u116 116),(R Z7250 u92 92),(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4733 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1595 u29 29) u32 32),(R (R (R Z5763 u32 32) u96 96) u112 112),(R (R Z1595 u29 29) u32 32),(R (R Z1595 u29 29) u32 32)⟩,⟨(R u16 Z2450 16),(R Z6813 u116 116),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3267,Z7459,Z3267,Z3267⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42085 ok42085)
