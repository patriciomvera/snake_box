import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s40633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833459) (lf 8707601874500905631764) (lf 57349)) (node (lf 8412526037914533249156) (lf 131954482479128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592317) (lf 954876376337989656) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 1135006070466150452) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869320014209028) (lf 3285391) (lf 1153055656032239652) (lf 79791760605869320014209028)) (node (lf 7315365933) (lf 109964249792584) (lf 7315365933) (lf 7315365933)) (node (lf 8560262142083443769540) (lf 918829986595848220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 139646433427552) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198828687) (lf 3350935) (lf 1099005860212703292) (lf 113811198828687)) (node (lf 1466419) (lf 8855193839290336739344) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 131949449314332) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 1004400584578973734) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671579283) (lf 3342703) (lf 10671579283) (lf 10671579283)) (node (lf 105565331554472) (lf 92367030124568) (lf 105565331554472) (lf 105565331554472)) (node (lf 1728663) (lf 927833888658145320) (lf 1728663) (lf 1728663)) (node (lf 141303419347153) (lf 1099008065611399276) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1335431) (lf 14020088513050675347548) (lf 1071938082557100052) (lf 1335431)) (node (lf 127005338427527) (lf 107214597963804) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747322053) (lf 1135039055815114776) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 7600959383852160712768) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3227925) (lf 1153049059096592422) (lf 2885804043)) (node (lf 7449600047) (lf 1135039055815114787) (lf 7449600047) (lf 7449600047)) (node (lf 59928820162629) (lf 1135006070465789980) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 1044957718224109576) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956873) (lf 3490125) (lf 8781695128555888640080) (lf 9731956873)) (node (lf 64325524299827) (lf 918813495263854608) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858284177) (lf 810734800788160542) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826572574823) (lf 1004407181917274154) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8191210140077751713934) (lf 3187075) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 137450900242586) (lf 927837185984806936) (lf 137450900242586) (lf 137450900242586)) (node (lf 8120901705) (lf 918828888426643500) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 8707601867903835865096) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 1139548161054703836) (lf 8707610890496253411364) (lf 10000343173)) (node (lf 7046766601) (lf 783715955963707422) (lf 7046766601) (lf 7046766601)) (node (lf 13490512007) (lf 1080950779503951900) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 9298239982621621616704) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758734469) (lf 3211559) (lf 8707746001783609655338) (lf 13758734469)) (node (lf 131404458745999) (lf 954842291477086224) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480325) (lf 1080969471201902620) (lf 15906480325) (lf 15906480325)) (node (lf 7181262891) (lf 1044957718626762766) (lf 7181262891) (lf 7181262891))) (node (node (lf 46730922074117) (lf 3424599) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443154597) (lf 112155286536216) (lf 16443154597) (lf 16443154597)) (node (lf 1728659) (lf 9371864810638310735902) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 122608297689148) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6510092317) (lf 79169333723152) (lf 6510092317) (lf 6510092317)) (node (lf 35738356211743) (lf 1135006070465789976) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 8855301942174068244526) (lf 2056413) (lf 2056413)) (node (lf 134706483601589) (lf 936823494652952584) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134560903) (lf 9445881518900173848766) (lf 1098968476816998436) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 1144021519413788718) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877768) (lf 810742494416699420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 9372081008709192351820) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590043142) (lf 3162419) (lf 1044939574134423612) (lf 81605370723245044590043142)) (node (lf 4362444841) (lf 954842291477118992) (lf 4362444841) (lf 4362444841)) (node (lf 131405532717199) (lf 1144026463994478620) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 950352990869733412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691192343) (lf 3342691) (lf 3691192343) (lf 3691192343)) (node (lf 16577388723) (lf 927828389891653656) (lf 16577388723) (lf 16577388723)) (node (lf 729171) (lf 9297942731852075089960) (lf 729171) (lf 729171)) (node (lf 62129856913489) (lf 1004417078864248894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88253503491431971867082756) (lf 107213926793240) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200686117047) (lf 1080969471201902616) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321693) (lf 7822284277342989189172) (lf 6510321693) (lf 6510321693)) (node (lf 8523800631) (lf 1153052355618258952) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 90119) (lf 16980599019) (lf 7010510426915794632724) (lf 90119)) (node (lf 30239724199943) (lf 13087211544) (lf 30239724199943) (lf 30239724199943)) (node (lf 17248559295) (lf 1135020364117164056) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 1135006070466347060) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3547567) (lf 855775192826740774) (lf 92918464454789)) (node (lf 15906218155) (lf 113262784675918) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769480) (lf 1080959575597105180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642343) (lf 116009886015530) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581174410) (lf 3260741) (lf 140753326932028) (lf 7600842271574581174410)) (node (lf 11289920812058490978322) (lf 783705506442493968) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750395921) (lf 139646433427484) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590605) (lf 1004410480183771174) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 12886393000) (lf 810742494416699416) (lf 12886393000) (lf 12886393000)) (node (lf 2023623) (lf 92367030583336) (lf 2023623) (lf 2023623)) (node (lf 1153054011731837136) (lf 140753864745076) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 1597579) (lf 14020088509751603462204) (lf 9002866873271107174420) (lf 1597579)) (node (lf 8486322021408760414342) (lf 113262784528412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 1144052852273938456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 918839883542921280) (lf 1892515) (lf 1892515))) (node (node (lf 1269899) (lf 3490073) (lf 1153055656166457382) (lf 1269899)) (node (lf 61027123585067) (lf 1144052856904466556) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249124504285601153092) (lf 927841584031383580) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789159081) (lf 140752454746120) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114358941237384) (lf 3457359) (lf 1153052360450097232) (lf 114358941237384)) (node (lf 33538661720085) (lf 1080943082923098128) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 7527136360068471586846) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438094895) (lf 1004417077522071594) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6509813789) (lf 3416479) (lf 6509813789) (lf 6509813789)) (node (lf 68723839311917) (lf 95665565057048) (lf 68723839311917) (lf 68723839311917)) (node (lf 778333) (lf 1080958476085887020) (lf 778333) (lf 778333)) (node (lf 68727597867109) (lf 7674593206973476683784) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1351813) (lf 14093884496544902529118) (lf 8560054952304818077732) (lf 1351813)) (node (lf 11342766217) (lf 89620801847326) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 774711497837576220) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 8855355999663247949896) (lf 7852564549) (lf 7852564549))) (node (node (lf 112161729937546) (lf 3162411) (lf 1153035865225297962) (lf 112161729937546)) (node (lf 1071961176664260750) (lf 1134986279256260624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806795) (lf 918844280247222300) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726059) (lf 140752454795278) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 3318163) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 131948911755288) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1080950779504492574) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407143362735) (lf 127557509644348) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 6510092305) (lf 864780748316999696) (lf 6510092305) (lf 6510092305)) (node (lf 34638307647519) (lf 927841584031383576) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826971) (lf 918829987938271278) (lf 1826971) (lf 1826971)) (node (lf 134705544077493) (lf 140746615652360) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208351879) (lf 141304358904001) (lf 1153025969217847332) (lf 11208351879)) (node (lf 15772000427) (lf 954870335466537012) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 918828887084204060) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 1135020364117311566) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 3391797) (lf 140750239547452) (lf 87420906365063)) (node (lf 7583834157) (lf 1134986279256293392) (lf 7583834157) (lf 7583834157)) (node (lf 8781650092566125265038) (lf 113257751363612) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 1004407181514620964) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12282159251) (lf 3309929) (lf 12282159251) (lf 12282159251)) (node (lf 12282290327) (lf 86869471903768) (lf 12282290327) (lf 12282290327)) (node (lf 729111) (lf 8855247895680004816936) (lf 729111) (lf 729111)) (node (lf 7584194665) (lf 1099000917779185732) (lf 7584194665) (lf 7584194665))) (node (node (lf 88255274414894044026257412) (lf 107214463729688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 927851479636181016) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 7527172400960118521908) (lf 8389369933) (lf 8389369933)) (node (lf 17114783927) (lf 765690006005432334) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 8560054943508725055508) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 107212987154460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 116556286296088) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 954863183003811894) (lf 942183) (lf 942183))) (node (node (lf 756683911430455428) (lf 3293449) (lf 1062940778772791334) (lf 756683911430455428)) (node (lf 3154468903) (lf 1144030866671910996) (lf 3154468903) (lf 3154468903)) (node (lf 5302214667) (lf 819754091852234780) (lf 5302214667) (lf 5302214667)) (node (lf 62129453998121) (lf 1004393985495842824) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1140973577) (lf 3293511) (lf 8781695118660283990078) (lf 1140973577)) (node (lf 16308936883) (lf 810727104206766096) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 756691605259616286) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167116) (lf 1062972118746890278) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86441664369572064459407374) (lf 3252619) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819194011) (lf 94564442800152) (lf 12819194011) (lf 12819194011)) (node (lf 1777753) (lf 9298239969427482083368) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 9002677715489687502856) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1089541) (lf 141304224719085) (lf 9003083046053221351444) (lf 1089541)) (node (lf 22542605918217) (lf 13087014940) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 810734797835190300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 9371873836529263165504) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3490079) (lf 1044928579018129450) (lf 13624270987)) (node (lf 96218744414351) (lf 774698303697911824) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 100063611633692) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 950352989393338382) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403094675) (lf 3342673) (lf 1153051262549065832) (lf 10403094675)) (node (lf 11363464594523139899412) (lf 86863432089624) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1080978823360118928) (lf 8855301933377975222302) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192090831) (lf 1071972721200316458) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 4362330129) (lf 3359103) (lf 4362330129) (lf 4362330129)) (node (lf 68723570810909) (lf 864790088797028376) (lf 68723570810909) (lf 68723570810909)) (node (lf 680011) (lf 9298239971626505338924) (lf 680011) (lf 680011)) (node (lf 66528305913909) (lf 7231889363602151653384) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221798021) (lf 115457101795695841518534718) (lf 9002812838871671652388) (lf 13221798021)) (node (lf 15637749925) (lf 1134999473396146216) (lf 15637749925) (lf 15637749925)) (node (lf 57729259986953) (lf 918826688060915740) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 109959216627784) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3309867) (lf 9003083058147849257002) (lf 25840603766799)) (node (lf 3154485265) (lf 774698303697944592) (lf 3154485265) (lf 3154485265)) (node (lf 100949364644900102929465414) (lf 1080973869248479260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 950363984912433172) (lf 16846250155) (lf 16846250155))) (node (node (lf 98966046916740) (lf 3473761) (lf 98966046916740) (lf 98966046916740)) (node (lf 11437260579116744491030) (lf 756691601501437976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510330671253) (lf 9298239963929923944478) (lf 121510330671253) (lf 121510330671253)) (node (lf 8855513644349823500462) (lf 130856044576828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 417827) (lf 10938974232) (lf 417827) (lf 417827)) (node (lf 11732417495893667069982) (lf 100063611633688) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2056395) (lf 95665565466670) (lf 2056395) (lf 2056395)) (node (lf 1103514964915290292) (lf 1153029265873731592) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7305658333200028598407) (lf 141304291786944) (lf 1153035864822644772) (lf 7305658333200028598407)) (node (lf 3020251173) (lf 107214598307894) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 1080958476085461020) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1135023662652194900) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124972175) (lf 3506487) (lf 1071964470836232252) (lf 113810124972175)) (node (lf 7583637521) (lf 7084261372214724771856) (lf 7583637521) (lf 7583637521)) (node (lf 53331750412365) (lf 1080980466318344220) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 1062965521542905892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 819742003734659206) (lf 3244397) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322675) (lf 783718697226534936) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 8855301938875533361192) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107241) (lf 1062977070374420584) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99517145063557) (lf 107215269134360) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 1135017065582231576) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 7600977391653600460852) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988264583272) (lf 1062927584633257998) (lf 1693419988264583272) (lf 1693419988264583272))))) (node (node (node (node (lf 1335429) (lf 68727732084845) (lf 1153019371074240532) (lf 1335429)) (node (lf 100616656707719) (lf 107214061027356) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 8053850136) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1135007169977778230) (lf 1892581) (lf 1892581))) (node (node (lf 900812294115631238) (lf 3244303) (lf 8781505954281794551846) (lf 900812294115631238)) (node (lf 4228243495) (lf 138549404860512) (lf 4228243495) (lf 4228243495)) (node (lf 15772278987) (lf 954862082686615580) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487591464) (lf 122604673794056) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 139273) (lf 3457353) (lf 1153049061109858372) (lf 139273)) (node (lf 8929043885775664726162) (lf 8855301925681393827856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858317001) (lf 7084333437505344225310) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298226494919463764140) (lf 140752454991910) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 999886538786652302) (lf 3449251) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 104465551409306) (lf 1144008871808172056) (lf 104465551409306) (lf 104465551409306)) (node (lf 5973385241) (lf 810742497369554988) (lf 5973385241) (lf 5973385241)) (node (lf 16846348531) (lf 738665109706276872) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 2483200005) (lf 9445872513900345131228) (lf 747687702123823140) (lf 2483200005)) (node (lf 57727112241161) (lf 138546786885660) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 918821190502694940) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1080969471202164800) (lf 1876069) (lf 1876069))) (node (node (lf 13758734475) (lf 3260709) (lf 140748897353770) (lf 13758734475)) (node (lf 131403384971407) (lf 864770297587499024) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432133) (lf 918839882200645660) (lf 14027432133) (lf 14027432133)) (node (lf 7449976939) (lf 122605076447246) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 1153055660864077932) (lf 7748434236364146507923)) (node (lf 16443154611) (lf 98959536390168) (lf 16443154611) (lf 16443154611)) (node (lf 696403) (lf 918821191845249054) (lf 696403) (lf 696403)) (node (lf 132507192058031) (lf 140751649718314) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 4362313753) (lf 3473791) (lf 4362313753) (lf 4362313753)) (node (lf 11658900736126696652828) (lf 954862082686615576) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 104576584825608356753915930) (lf 7084369475098456277038) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434676543674628493180980) (lf 1153014972222357512) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 2617368583) (lf 141304358887615) (lf 936838887815741476) (lf 2617368583)) (node (lf 1400875) (lf 95668451147822) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1080956277062172700) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1080976068271931468) (lf 15906676933) (lf 15906676933))) (node (node (lf 81604190059559036492267526) (lf 3211569) (lf 1153049059901898802) (lf 81604190059559036492267526)) (node (lf 7583686697) (lf 864770297587531792) (lf 7583686697) (lf 7583686697)) (node (lf 100949364644899552838074382) (lf 112156629106716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930667) (lf 1044957719029415956) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 116560313360516) (lf 3195235) (lf 116560313360516) (lf 116560313360516)) (node (lf 11437512784544503480342) (lf 819741997224149016) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8117540287063797563540) (lf 7527055300772736909352) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974385) (lf 17181597756) (lf 1974385) (lf 1974385))) (node (node (lf 1466531) (lf 107212987154456) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 918839882200645656) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 819754094670823476) (lf 1810525) (lf 1810525)) (node (lf 8121147507) (lf 9002947931467330224136) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 8781713118765142343716) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 107215269396544) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 810743593928343580) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 131949449314400) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198697611) (lf 3244349) (lf 1071971067906097212) (lf 113811198697611)) (node (lf 11216124825265393434640) (lf 7084306408210998558736) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 62127843434569) (lf 131948912312348) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639725) (lf 140751649669156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (node (lf 12953510069) (lf 927833887449874456) (lf 12953510069) (lf 12953510069)) (node (lf 2023641) (lf 9371846801737359360040) (lf 2023641) (lf 2023641)) (node (lf 132507192074449) (lf 1099005867393450088) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 125906229502117) (lf 116559171977240) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833759) (lf 1080976068271767576) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 8855392017465150701620) (lf 794719) (lf 794719)) (node (lf 1693419988130267224) (lf 6272631656766815633428) (lf 1693419988130267224) (lf 1693419988130267224)))))) (node (node (node (node (node (lf 90117) (lf 8523833451) (lf 9002749779680795328532) (lf 90117)) (node (lf 8412526040113556504708) (lf 8053350424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592317) (lf 113256140750872) (lf 4362592317) (lf 4362592317)) (node (lf 2089183) (lf 1144013269855109172) (lf 2089183) (lf 2089183))) (node (node (lf 92918464454791) (lf 3293443) (lf 765703200144965670) (lf 92918464454791)) (node (lf 11068532865973856059428) (lf 927853686511222860) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7969930299079227113608) (lf 927837185984806940) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1144052852273938528) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 3547567) (lf 140753058463804) (lf 6420178585566483398790)) (node (lf 63225610018867) (lf 774698307187736592) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843418185) (lf 1135039055815114780) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091597) (lf 116009617293350) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671579275) (lf 3408241) (lf 10671579275) (lf 10671579275)) (node (lf 105565331554472) (lf 1134999473395925016) (lf 105565331554472) (lf 105565331554472)) (node (lf 1827015) (lf 954855486422417448) (lf 1827015) (lf 1827015)) (node (lf 141303419314385) (lf 1099008066416705644) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1597575) (lf 14020088513050675347516) (lf 1098959680723976212) (lf 1597575)) (node (lf 6715398561535624495238) (lf 105564055535644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 1144046255204073496) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 900825485033406528) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3277077) (lf 1153051258119880742) (lf 5033287691)) (node (lf 7449468943) (lf 1135039055815114819) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114947140) (lf 1144013269854748700) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 1062972116733624328) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940559) (lf 3359055) (lf 1153049061915164752) (lf 14026940559)) (node (lf 29140480991253) (lf 8855355968876922372112) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595473) (lf 8855247890182446678046) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826572574799) (lf 950367284923760682) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080612377) (lf 3219847) (lf 2080612377) (lf 2080612377)) (node (lf 1126004372394033306) (lf 954858784151683096) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 5973286937) (lf 8855355984270085161004) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867123) (lf 9002749773083725561864) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 11074084997) (lf 1153060609204256988) (lf 1153012775078117412) (lf 11074084997)) (node (lf 11342766245) (lf 864780749256523806) (lf 11342766245) (lf 11342766245)) (node (lf 15503843527) (lf 86869471903772) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1135012667536113728) (lf 7852630117) (lf 7852630117))) (node (node (lf 94567664795780) (lf 3227943) (lf 1153029268155433002) (lf 94567664795780)) (node (lf 855780147877691534) (lf 79171279847440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906611405) (lf 105561169854492) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 1062972117136277518) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 3473751) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 113254932381720) (lf 16443154581) (lf 16443154581)) (node (lf 1744981) (lf 927828391100006430) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 122608700391484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4362280977) (lf 107212047613968) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956087) (lf 1144013269854748696) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 864786794020339758) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 1044909887320457224) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208302727) (lf 9408965512754617893054) (lf 140748494700580) (lf 11208302727)) (node (lf 11745468587) (lf 819754091852234787) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 819749693805658140) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 954876377143345230) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3195187) (lf 1062953972912341052) (lf 87420906365067)) (node (lf 3020234769) (lf 79171279880208) (lf 3020234769) (lf 3020234769)) (node (lf 8781650092566125297862) (lf 954876376337989660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792429613) (lf 1004396186398179364) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3691241495) (lf 3178857) (lf 3691241495) (lf 3691241495)) (node (lf 12819292327) (lf 954849988058529816) (lf 12819292327) (lf 12819292327)) (node (lf 778329) (lf 7084360464600666636328) (lf 778329) (lf 778329)) (node (lf 7584211049) (lf 1071979319612260414) (lf 7584211049) (lf 7584211049))) (node (node (lf 88255274414894044227608610) (lf 95668450738200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691307167) (lf 105561169854488) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241820749) (lf 864790090944610356) (lf 6241820749) (lf 6241820749)) (node (lf 17114783987) (lf 1153055654153191432) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 155655) (lf 2072827) (lf 9002758786880050085908) (lf 155655)) (node (lf 88858040197222780681601030) (lf 138549404860440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17181450430) (lf 1144027563506122776) (lf 17181450430) (lf 17181450430)) (node (lf 876645) (lf 864791190456238134) (lf 876645) (lf 876645))) (node (node (lf 110510650499205) (lf 3178761) (lf 882796790993616934) (lf 110510650499205)) (node (lf 15906218149) (lf 116559172075604) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443753096) (lf 95665565057052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500754985) (lf 1004380791356112904) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574581174406) (lf 3293509) (lf 140753461166140) (lf 7600842271574581174406)) (node (lf 12282405043) (lf 8855220860888101011472) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 1144052852273938460) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590573) (lf 1004417077253636134) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 4093878293) (lf 3506545) (lf 4093878293) (lf 4093878293)) (node (lf 12886376616) (lf 819749693805658136) (lf 12886376616) (lf 12886376616)) (node (lf 1630359) (lf 1134999473396383784) (lf 1630359) (lf 1630359)) (node (lf 1153054011731804368) (lf 639585917903945736) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 1335443) (lf 141304224768245) (lf 9003056024455457079316) (lf 1335443)) (node (lf 8486322024707295297670) (lf 116559171977244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 756691601501437980) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 8855355995265201438784) (lf 1990891) (lf 1990891))) (node (node (lf 1400971) (lf 3522841) (lf 855777391849996330) (lf 1400971)) (node (lf 61026049810447) (lf 79166716444688) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285802504260) (lf 954863182198259740) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1080992019110461640) (lf 950340894765252622) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3422724115) (lf 3490127) (lf 1153055658985029712) (lf 3422724115)) (node (lf 64325524299813) (lf 79172891050000) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178546321) (lf 7600923336363444011038) (lf 132505178546321) (lf 132505178546321)) (node (lf 110621361578709332567834670) (lf 1044951123436044330) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2080579601) (lf 3441021) (lf 2080579601) (lf 2080579601)) (node (lf 68723839311901) (lf 1135002771930857496) (lf 68723839311901) (lf 68723839311901)) (node (lf 761939) (lf 94566053838892) (lf 761939) (lf 761939)) (node (lf 68727597867093) (lf 8560036922513145774088) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1613957) (lf 14093884496544902398014) (lf 8707628904894762926116) (lf 1613957)) (node (lf 15637749927) (lf 878297596123529256) (lf 15637749927) (lf 15637749927)) (node (lf 44535120453701) (lf 783718697226534940) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 927851480844189768) (lf 7852564517) (lf 7852564517))) (node (node (lf 112161729888388) (lf 3195179) (lf 8707908131370195288106) (lf 112161729888388)) (node (lf 1071961176664227982) (lf 1143993478645219344) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806791) (lf 927851479636181020) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846282987) (lf 1004393986301149204) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638307680295) (lf 8053293080) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 86869472444446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773255855) (lf 127558314950716) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 303139) (lf 79171280199696) (lf 303139) (lf 303139)) (node (lf 69823216672815) (lf 954863182198259736) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728715) (lf 927837187193028654) (lf 1728715) (lf 1728715)) (node (lf 1135041812513980628) (lf 7674701293364533772296) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355835527) (lf 141304224686273) (lf 8707745998485074772004) (lf 13355835527)) (node (lf 15772016811) (lf 98966986031156) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 927836086473162780) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 1144027563506270286) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387271) (lf 3522869) (lf 936856480001851452) (lf 96216999387271)) (node (lf 7583670289) (lf 1143993478645252112) (lf 7583670289) (lf 7583670289)) (node (lf 8781650092016033906830) (lf 1135020364117164060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 1004410480049553444) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546503) (lf 3342697) (lf 10671546503) (lf 10671546503)) (node (lf 16577388711) (lf 1134993975837704216) (lf 16577388711) (lf 16577388711)) (node (lf 974919) (lf 9297969753449839362088) (lf 974919) (lf 974919)) (node (lf 7584194641) (lf 1062972121565462608) (lf 7584194641) (lf 7584194641))) (node (node (lf 99517413531813) (lf 100066497314840) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 109957605818392) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 900818887963639860) (lf 6241755165) (lf 6241755165)) (node (lf 16577781943) (lf 882783596854083598) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 8707628896098669903892) (lf 1106053)) (node (lf 100617059377319) (lf 107213658325020) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 1135023662652096536) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 9371900852629469298742) (lf 942187) (lf 942187))) (node (node (lf 900799099506311300) (lf 3326217) (lf 1098969576328626214) (lf 900799099506311300)) (node (lf 4228243499) (lf 131952334995552) (lf 4228243499) (lf 4228243499)) (node (lf 13893214411) (lf 864790088797028380) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 950352988990685192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 3375433) (lf 8781713133058793504830) (lf 44531361898505)) (node (lf 12282388627) (lf 819734303461523472) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 774706003769131038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368016167084) (lf 1071979318001647654) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421577519247) (lf 3375481) (lf 87421577519247) (lf 87421577519247)) (node (lf 16845889707) (lf 1080958476085461016) (lf 16845889707) (lf 16845889707)) (node (lf 6510288981) (lf 9372026945722454507560) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 1153002877594271752) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 141304224719069) (lf 1153052356423565332) (lf 1409359877)) (node (lf 57727112241189) (lf 131952334995484) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 819741997224149020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 954868680561950784) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3178789) (lf 1062942977796046890) (lf 13624500363)) (node (lf 131403384971431) (lf 783705503086870544) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980293) (lf 1135007169977434140) (lf 13758980293) (lf 13758980293)) (node (lf 1080992019110232232) (lf 1004396184921784334) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013707411) (lf 3375445) (lf 1153052362060709992) (lf 12013707411)) (node (lf 11363716799950764785684) (lf 92361661317144) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1080978823360086160) (lf 864777997927317534) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192090799) (lf 1071979318270083114) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6509813777) (lf 3383707) (lf 6509813777) (lf 6509813777)) (node (lf 68723570745373) (lf 900818886352863256) (lf 68723570745373) (lf 68723570745373)) (node (lf 1007699) (lf 9372026947921477763116) (lf 1007699) (lf 1007699)) (node (lf 68727329169461) (lf 7674611221371986198536) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1105927) (lf 141304358985967) (lf 1153019372147982372) (lf 1105927)) (node (lf 128104447385737) (lf 94568939520044) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 927833887449874460) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 927853679867445324) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 3326251) (lf 1062947375842558002) (lf 43432789811215)) (node (lf 7583686701) (lf 783705503086903312) (lf 7583686701) (lf 7583686701)) (node (lf 100948774286038799349235726) (lf 1135017065582231580) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 1004407180440879124) (lf 15772246187) (lf 15772246187))) (node (node (lf 116558232961156) (lf 3490145) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544503578662) (lf 774706000279355416) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134705007206549) (lf 7822194198753371848744) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762365821102) (lf 130856849883196) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1351843) (lf 4496523288) (lf 1351843) (lf 1351843)) (node (lf 11732696719620923899950) (lf 1135007169977434136) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1663131) (lf 1135002771931267118) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 8560226073697495678984) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1122313) (lf 141304157569216) (lf 8707908128071660404772) (lf 1122313)) (node (lf 4094009387) (lf 1144021519950659638) (lf 4094009387) (lf 4094009387)) (node (lf 114912455598217) (lf 94566053412892) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 1144030862041153620) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198713999) (lf 3522871) (lf 140750642249788) (lf 113811198713999)) (node (lf 7583834129) (lf 711647912404434960) (lf 7583834129) (lf 7583834129)) (node (lf 62127843434573) (lf 116556286296092) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 1062972118612672548) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1677910037) (lf 3260781) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 864783491727163416) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777875) (lf 7527172394363048755240) (lf 1777875) (lf 1777875)) (node (lf 141303419363565) (lf 1071984268823871592) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 125906229469349) (lf 112161125400600) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 927853678659469336) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 918833286473154612) (lf 16980353229) (lf 16980353229)) (node (lf 1693419988264583256) (lf 1071934784022216718) (lf 1693419988264583256) (lf 1693419988264583256))))) (node (node (node (node (lf 1597573) (lf 68727732019261) (lf 855765297222090772) (lf 1597573)) (node (lf 127005875314855) (lf 98966985670684) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 138546787385368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1144014369366736950) (lf 1925349) (lf 1925349))) (node (node (lf 900812294115631236) (lf 3293455) (lf 9002866883166711824422) (lf 900812294115631236)) (node (lf 3154436111) (lf 138551552344160) (lf 3154436111) (lf 3154436111)) (node (lf 13893197963) (lf 98962489376796) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205353373736) (lf 1004407179635572744) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435957257) (lf 3375437) (lf 9003074065242245660740) (lf 5435957257)) (node (lf 1482805) (lf 7527172381168909221904) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 783713203023888414) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007367613317292) (lf 116009885728810) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 999903581552459926) (lf 3473785) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 137451705614506) (lf 810743593928343576) (lf 137451705614506) (lf 137451705614506)) (node (lf 6510288969) (lf 8855247897879028072492) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 7231862342004387381256) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 1153060609606975724) (lf 7010510435711887654948) (lf 4630683653)) (node (lf 2751766537) (lf 138546787147804) (lf 2751766537) (lf 2751766537)) (node (lf 98531217785703672605851654) (lf 927828389891653660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 105561170116672) (lf 7315726437) (lf 7315726437))) (node (node (lf 11611021445) (lf 3309861) (lf 9002866885365735079978) (lf 11611021445)) (node (lf 105015105872015) (lf 900799095143333904) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832771277) (lf 927847081589604380) (lf 14832771277) (lf 14832771277)) (node (lf 8255283307) (lf 1004407180038225934) (lf 8255283307) (lf 8255283307))) (node (node (lf 1220629) (lf 3539285) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 100059182235672) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745107) (lf 8855355976573503766558) (lf 1745107) (lf 1745107)) (node (lf 140203907735759) (lf 140752455024682) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6509797401) (lf 3506559) (lf 6509797401) (lf 6509797401)) (node (lf 95509714830349899516968988) (lf 98962489376792) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1827037) (lf 7527136368864564609070) (lf 1827037) (lf 1827037)) (node (lf 112434676557187076642734132) (lf 7674647250169005228040) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 4764852231) (lf 9445881521099734106334) (lf 1044925280483246116) (lf 4764852231)) (node (lf 10994466657705893576714) (lf 107214061436974) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874249) (lf 92367030124572) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 112158239883340) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370651179753903570950) (lf 3244337) (lf 8781713126461723738162) (lf 81605370651179753903570950)) (node (lf 4362461201) (lf 900799095143366672) (lf 4362461201) (lf 4362461201)) (node (lf 131405666967755) (lf 1080976068271767580) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792478797) (lf 1062965520469164052) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 3228003) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 864777994168942616) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406036) (lf 7600842277067709333544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 17180647484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351717) (lf 92369915805720) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 927847081589604376) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 8855256909476329340980) (lf 6510321749) (lf 6510321749)) (node (lf 8523817079) (lf 1153035862943596552) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 79791760605864921497911300) (lf 3227907) (lf 9003074047650059616292) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 1080969471201927232) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013001) (lf 819750793317302300) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 1135039055815114848) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 3277117) (lf 140751447654460) (lf 96217938911367)) (node (lf 11216124835161132335120) (lf 7527028265980833103888) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 44535523123217) (lf 8053850140) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307900154029) (lf 140752454975524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080612379) (lf 3211631) (lf 2080612379) (lf 2080612379)) (node (lf 12282405033) (lf 954855485616750616) (lf 12282405033) (lf 12282405033)) (node (lf 1777815) (lf 7600977385056530694184) (lf 1777815) (lf 1777815)) (node (lf 141303419363537) (lf 140753059438696) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6641602578041397330052) (lf 116561319460888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551768223) (lf 112158239719448) (lf 140200551768223) (lf 140200551768223)) (node (lf 778319) (lf 9298113875234985246772) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 6567779561946705330196) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 155653) (lf 17114833147) (lf 1153011674492731412) (lf 155653)) (node (lf 1368103) (lf 10939727896) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 1080977167783411736) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 1080962874669400116) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 3350935) (lf 7010528451209908797478) (lf 110510650499207)) (node (lf 11611234469) (lf 954875284275494988) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 954858784151683100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1135039055815180400) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600770206283894702214) (lf 3195205) (lf 1071986461069115452) (lf 7600770206283894702214)) (node (lf 11289650596080848748562) (lf 8855211853688846254096) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 44535388905489) (lf 1144046255204073500) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091565) (lf 122606687060006) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1302683) (lf 3441009) (lf 1302683) (lf 1302683)) (node (lf 12886393012) (lf 1144006672784883736) (lf 12886393012) (lf 12886393012)) (node (lf 2023647) (lf 8855392010868080934952) (lf 2023647) (lf 2023647)) (node (lf 1153054011731837160) (lf 140753327874156) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1204363) (lf 14020088513050675216444) (lf 140747420958740) (lf 1204363)) (node (lf 8486322024707362447522) (lf 107215269134364) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377215173) (lf 138546787581976) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 8855337980866691924032) (lf 1990887) (lf 1990887))) (node (node (lf 9814001136677396004875) (lf 3375385) (lf 9003083055948826001446) (lf 9814001136677396004875)) (node (lf 25841409253391) (lf 1135039060579942512) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458500) (lf 864791188308672540) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132506789388457) (lf 1071979315988381704) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114908697059465) (lf 3408207) (lf 8781713142954398154832) (lf 114908697059465)) (node (lf 64324987412517) (lf 8855364976076177129488) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 819742000042917918) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 1004410480452206634) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080612369) (lf 3375485) (lf 2080612369) (lf 2080612369)) (node (lf 35738221977645) (lf 95663954444312) (lf 35738221977645) (lf 35738221977645)) (node (lf 8120901657) (lf 8855364991469339918380) (lf 8120901657) (lf 8120901657)) (node (lf 66528306159669) (lf 1153011673687425032) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 13221568645) (lf 2089087) (lf 765702100633337892) (lf 13221568645)) (node (lf 92919941079177) (lf 89620801650718) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 1134993975837704220) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 7600977402648716738632) (lf 7315693637) (lf 7315693637))) (node (node (lf 112159850840196) (lf 3309863) (lf 8560226092389193351210) (lf 112159850840196)) (node (lf 1071961176664260774) (lf 1080943082922508304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 1135012667535654940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 1071979316391034894) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 116553869918232) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 9371873817837565493278) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452495) (lf 116012436029500) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6509764625) (lf 711647910458277904) (lf 6509764625) (lf 6509764625)) (node (lf 69823350956079) (lf 864791188308672536) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827019) (lf 9371810776238875213870) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 1062924286098374664) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13355786375) (lf 141304359002353) (lf 8707718976887310499876) (lf 13355786375)) (node (lf 129204361732267) (lf 819754092724666420) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595147973) (lf 864785690750451740) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1080977167783559246) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 3227955) (lf 1071961172301299772) (lf 96216999387275)) (node (lf 7583670313) (lf 1080943082922541072) (lf 7583670313) (lf 7583670313)) (node (lf 8191291231262545068174) (lf 113256140750876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 116009483075620) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691175943) (lf 3211625) (lf 3691175943) (lf 3691175943)) (node (lf 12819292311) (lf 86867861291032) (lf 12819292311) (lf 12819292311)) (node (lf 729159) (lf 7822230227550390878248) (lf 729159) (lf 729159)) (node (lf 7584211025) (lf 1044951125180874820) (lf 7584211025) (lf 7584211025))) (node (node (lf 88255274378863047984037892) (lf 107214061027352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117039) (lf 1135012667535654936) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369941) (lf 864790092555223092) (lf 8389369941) (lf 8389369941)) (node (lf 16577880247) (lf 738668408241160206) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548871) (lf 17114816755) (lf 1153012774004375572) (lf 548871)) (node (lf 88859811120685952419553314) (lf 139648916504600) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 116554675683352) (lf 565315) (lf 565315)) (node (lf 942181) (lf 918834385984782390) (lf 942181) (lf 942181))) (node (node (lf 110512261111941) (lf 3211529) (lf 936839987327369254) (lf 110512261111941)) (node (lf 129753983303844) (lf 116561319559252) (lf 129753983303844) (lf 129753983303844)) (node (lf 5302231115) (lf 1135002771930857500) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 1004384089891045384) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574514024582) (lf 3342661) (lf 140753863868476) (lf 7600842271574514024582)) (node (lf 100617462112403) (lf 6715425569931664982032) (lf 100617462112403) (lf 100617462112403)) (node (lf 62128917192777) (lf 6420223629252828135454) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 1044957720237375526) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 3178869) (lf 1302559) (lf 1302559)) (node (lf 12819259563) (lf 864785690750451736) (lf 12819259563) (lf 12819259563)) (node (lf 2023575) (lf 1144006672785342504) (lf 2023575) (lf 2023575)) (node (lf 1153054011597586640) (lf 7674485120582419595272) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 1597587) (lf 141304224768237) (lf 1153049057888632852) (lf 1597587)) (node (lf 1384489) (lf 116561319460892) (lf 1384489) (lf 1384489)) (node (lf 125908377182341) (lf 774706000279355420) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 927847082797678656) (lf 1925315) (lf 1925315))) (node (node (lf 1663115) (lf 3359007) (lf 882798990016872490) (lf 1663115)) (node (lf 61026049777679) (lf 711647907975200784) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 100062001020956) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992019110461608) (lf 1004392886386851854) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 82814444134824463330082835) (lf 3211601) (lf 8781713156148537688168) (lf 82814444134824463330082835)) (node (lf 64325524299797) (lf 1134986279256850448) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360118984) (lf 7822284265248361283614) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 110620845065368920025317422) (lf 1044957720505810986) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4362330137) (lf 3473789) (lf 4362330137) (lf 4362330137)) (node (lf 33538661785629) (lf 1144009971319816216) (lf 33538661785629) (lf 33538661785629)) (node (lf 761931) (lf 1135001672419639340) (lf 761931) (lf 761931)) (node (lf 68727597867061) (lf 1153012773199069192) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11074183301) (lf 14093884496544365527102) (lf 1153014974101405732) (lf 11074183301)) (node (lf 128104447402121) (lf 107213658783784) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 864783491727163420) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 8855365006862502707272) (lf 6778560549) (lf 6778560549))) (node (node (lf 112161729937540) (lf 3244331) (lf 1153049059365027882) (lf 112161729937540)) (node (lf 3154485289) (lf 711647907975233552) (lf 3154485289) (lf 3154485289)) (node (lf 61028331806735) (lf 954873077803057180) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 950352989795991572) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 138546786828312) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974708232082422267924) (lf 1134993975838244894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9372026984762366017742) (lf 129756532932668) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 319523) (lf 107212048171024) (lf 319523) (lf 319523)) (node (lf 69823216672799) (lf 100062001020952) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 954858784957300782) (lf 2056403) (lf 2056403)) (node (lf 1135041812513980596) (lf 7674728314962298044424) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11208417415) (lf 141304291885296) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 107214464090164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 954857684640038940) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1080980466318442580) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431687) (lf 3359031) (lf 1044942872669356092) (lf 113809185431687)) (node (lf 4362412049) (lf 6198817656675055681552) (lf 4362412049) (lf 4362412049)) (node (lf 1712209) (lf 1144027563506122780) (lf 1712209) (lf 1712209)) (node (lf 110016824868412175078228012) (lf 1004417077119418404) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282224791) (lf 3178861) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 1144001175226662936) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 7379562412976084877352) (lf 581655) (lf 581655)) (node (lf 7584161873) (lf 1071979320820219984) (lf 7584161873) (lf 7584161873))) (node (node (lf 95119098552453) (lf 107214597963800) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 1080973869248479256) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 8855337974269622157364) (lf 8389369885) (lf 8389369885)) (node (lf 1144050111280365750) (lf 936826793187835918) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 801722101559345172) (lf 1138821)) (node (lf 96218610196615) (lf 94568939094044) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663171) (lf 1144030862041055256) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 1080963973644025910) (lf 942147) (lf 942147))) (node (node (lf 7379454313395251101828) (lf 3358987) (lf 140748628918310) (lf 7379454313395251101828)) (node (lf 3154468879) (lf 10939727968) (lf 3154468879) (lf 3154468879)) (node (lf 15772262603) (lf 900818886352863260) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820840) (lf 1004396184519131144) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 139279) (lf 3408201) (lf 9003083069142965534782) (lf 139279)) (node (lf 16308953267) (lf 7600923328666862616592) (lf 16308953267) (lf 16308953267)) (node (lf 101553901350691461298454544) (lf 6641611579735509680158) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8855504637150434525356) (lf 1098994318696153126) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 105014032031887) (lf 3408249) (lf 105014032031887) (lf 105014032031887)) (node (lf 12013887643) (lf 94566053412888) (lf 12013887643) (lf 12013887643)) (node (lf 5973385289) (lf 6641611587432091074604) (lf 5973385289) (lf 5973385289)) (node (lf 16846332147) (lf 6125057697579801018376) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2483101701) (lf 141304224653533) (lf 1153055654958497812) (lf 2483101701)) (node (lf 2751782921) (lf 10939727900) (lf 2751782921) (lf 2751782921)) (node (lf 8412670172895966150788) (lf 864777994168942620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 954868682172563520) (lf 1597603) (lf 1597603))) (node (node (lf 11611021451) (lf 3195173) (lf 1071950177185005610) (lf 11611021451)) (node (lf 105015105904783) (lf 810727101253746704) (lf 105015105904783) (lf 105015105904783)) (node (lf 15906480331) (lf 1144014369366392860) (lf 15906480331) (lf 15906480331)) (node (lf 1080992018976014504) (lf 1004400582968360974) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013723795) (lf 3391829) (lf 1153055660595642472) (lf 12013723795)) (node (lf 12148170917) (lf 94560953008152) (lf 12148170917) (lf 12148170917)) (node (lf 1080978823225868432) (lf 9371810767442782191646) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 140203907735783) (lf 1098994318964588586) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6510092319) (lf 3408255) (lf 6510092319) (lf 6510092319)) (node (lf 11658630518499183001628) (lf 918833285130780696) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1007691) (lf 810743596881182766) (lf 1007691) (lf 1007691)) (node (lf 64328208916533) (lf 8560054936911655288840) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1006706695) (lf 141304358953199) (lf 855774093315112996) (lf 1006706695)) (node (lf 15637749897) (lf 878300895061114926) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 954855485616750620) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 8855365009061525962828) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863553039) (lf 3457325) (lf 1098976173398392882) (lf 43433863553039)) (node (lf 4362461225) (lf 810727101253779472) (lf 4362461225) (lf 4362461225)) (node (lf 100949364644900102929465358) (lf 927853678659469340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 1004410478975811604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 116560313360530) (lf 3514795) (lf 116560313360530) (lf 116560313360530)) (node (lf 11437512784544503578646) (lf 783713199668314136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704470204565) (lf 774711501327269928) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762097385646) (lf 134155384815676) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1368227) (lf 13086457880) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 1144014369366392856) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 1144009971320225838) (lf 2056347) (lf 2056347)) (node (lf 1135041811574325428) (lf 8707800026287440527368) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 9003056033251550101540) (lf 40134926082057)) (node (lf 7315234859) (lf 918839888039215168) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906181) (lf 1135001672419213340) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1080980466855444564) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 3178813) (lf 1044949469739221052) (lf 96217938911371)) (node (lf 11215908652483279650832) (lf 8855148803294062952464) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 44535523155985) (lf 1135023662652096540) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873069) (lf 1071979317867429924) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677893641) (lf 3309933) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322663) (lf 900812289282998296) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827033) (lf 900812290893873192) (lf 1827033) (lf 1827033)) (node (lf 132507192107217) (lf 1071984269629177960) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 125905424130181) (lf 112163272884248) (lf 125905424130181) (lf 125905424130181)) (node (lf 105015642808479) (lf 954875276826345496) (lf 105015642808479) (lf 105015642808479)) (node (lf 138553297895628) (lf 927840485727911988) (lf 138553297895628) (lf 138553297895628)) (node (lf 13872496543863466164312) (lf 1098956382189092878) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1138823) (lf 68727329366109) (lf 1044916484390223892) (lf 1138823)) (node (lf 127004935774343) (lf 107214463729692) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115941660810297348) (lf 139646433230872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9372080996614564446262) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3358995) (lf 1153025969352065062) (lf 1138699)) (node (lf 7449468967) (lf 139648916504672) (lf 7449468967) (lf 7449468967)) (node (lf 8634004080183119200394) (lf 1080962874132037660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 950373879711924232) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957257) (lf 3391821) (lf 1153051260133146692) (lf 5435957257)) (node (lf 33538661834789) (lf 900799096754339856) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858316945) (lf 7084360459103108497438) (lf 114912858316945) (lf 114912858316945)) (node (lf 1957999) (lf 122606955495466) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459918) (lf 3506553) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 137451705614490) (lf 819750793317302296) (lf 137451705614490) (lf 137451705614490)) (node (lf 8120967257) (lf 819749696624312364) (lf 8120967257) (lf 8120967257)) (node (lf 16846315699) (lf 7674584199774221926408) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630814725) (lf 1153060609606975708) (lf 7674593222366639472676) (lf 4630814725)) (node (lf 7046766629) (lf 139648916504604) (lf 7046766629) (lf 7046766629)) (node (lf 13893181639) (lf 954849988058529820) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 1135012667535917120) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758505093) (lf 3326245) (lf 7674728333653995716650) (lf 13758505093)) (node (lf 131404458746023) (lf 918813493921251344) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906513101) (lf 954868679756480540) (lf 15906513101) (lf 15906513101)) (node (lf 7315742763) (lf 1004410478573158414) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004497941) (lf 3359063) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 105557411463192) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 918821193455861790) (lf 1728707) (lf 1728707)) (node (lf 140203907735727) (lf 1004410480989077554) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4362313745) (lf 3539327) (lf 4362313745) (lf 4362313745)) (node (lf 1564735) (lf 1080962874132037656) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 7600923345159537033262) (lf 1810643) (lf 1810643)) (node (lf 139104664576213) (lf 855758700152324104) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4765048839) (lf 9445881521099733975230) (lf 1062939679261163556) (lf 4765048839)) (node (lf 10994736874783114616866) (lf 1080971124630487086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 99135164195684672269221896) (lf 1134999473395925020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 1135019264605683788) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723237347941498886) (lf 3309873) (lf 1153055656971763762) (lf 81605370723237347941498886)) (node (lf 7583834159) (lf 918813493921284112) (lf 7583834159) (lf 7583834159)) (node (lf 114912858300559) (lf 112158239719452) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 1062972117538930708) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080579607) (lf 3260771) (lf 2080579607) (lf 2080579607)) (node (lf 12282388647) (lf 900806791724777496) (lf 12282388647) (lf 12282388647)) (node (lf 9002984002601856041108) (lf 783718700582027304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946257) (lf 17181696060) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29140078370853) (lf 107213658325016) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691372719) (lf 954868679756480536) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321741) (lf 9371765743541136310324) (lf 6510321741) (lf 6510321741)) (node (lf 8121147495) (lf 1153049057083326472) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 1153051257985663012) (lf 79791760605869319544422404)) (node (lf 4094009381) (lf 918844288233209928) (lf 4094009381) (lf 4094009381)) (node (lf 128107132035209) (lf 864786790262095900) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1144046255204073568) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 3162431) (lf 1062977062656868412) (lf 113810124955783)) (node (lf 11216124835161132302352) (lf 7600815242275805528080) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 62128917192783) (lf 138546787385372) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 950352991003951142) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946378259) (lf 3285391) (lf 1946378259) (lf 1946378259)) (node (lf 12953510057) (lf 92365419511832) (lf 12953510057) (lf 12953510057)) (node (lf 1728711) (lf 918826689403387944) (lf 1728711) (lf 1728711)) (node (lf 141303419347177) (lf 1071986467847127148) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8412526040113757855906) (lf 10939531288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9371810785588483047582) (lf 1135019264605519896) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1040479) (lf 1080962874132398132) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 738671706776043540) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 548869) (lf 16980599027) (lf 747678906030800916) (lf 548869)) (node (lf 30239724216359) (lf 8053612568) (lf 30239724216359) (lf 30239724216359)) (node (lf 532541) (lf 113257751363608) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 9298239976024551850036) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111943) (lf 3514795) (lf 9002776811174164250662) (lf 110512261111943)) (node (lf 130303739125925) (lf 1144026468625399884) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 95663954444316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 122606687248422) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3227973) (lf 1099008059235991612) (lf 7600842263877932630150)) (node (lf 11289920813158069854242) (lf 7600842263873569800208) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 62128917192781) (lf 138546787581980) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 1004407181648838694) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269907) (lf 3457393) (lf 1269907) (lf 1269907)) (node (lf 12215287976) (lf 783720896249823256) (lf 12215287976) (lf 12215287976)) (node (lf 1826967) (lf 1080956277062631464) (lf 1826967) (lf 1826967)) (node (lf 1085498367919587536) (lf 140753462091886) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335435) (lf 14020088513050138345532) (lf 8781505944386189901844) (lf 1335435)) (node (lf 8486285992611741450374) (lf 112161125400604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111478853765) (lf 139646433427480) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 7600977398250670227520) (lf 1892547) (lf 1892547))) (node (node (lf 1171595) (lf 3424537) (lf 1153052357631524902) (lf 1171595)) (node (lf 61026049810471) (lf 1144046259834699888) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504266) (lf 918834384642424860) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 128108474212521) (lf 1099000913752653832) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14026940553) (lf 3440975) (lf 1153051260938453072) (lf 14026940553)) (node (lf 64324987412501) (lf 954842292282884112) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 7379562407478526738462) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856700463) (lf 950373881993625642) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 4362330141) (lf 3391869) (lf 4362330141) (lf 4362330141)) (node (lf 68723839311925) (lf 1080959575597105176) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564368585) (lf 954857685445673004) (lf 14564368585) (lf 14564368585)) (node (lf 64329148440629) (lf 747672308961034248) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1220741) (lf 69826975227967) (lf 7674611236765148987428) (lf 1220741)) (node (lf 128104447402149) (lf 107212987695134) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 1144001175226662940) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 918844281589432392) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891648376964) (lf 3326247) (lf 8707800044979138199594) (lf 918828891648376964)) (node (lf 1071952929991475342) (lf 79172890460176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1695823) (lf 1144019866924613660) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1098994317085540366) (lf 15906726091) (lf 15906726091))) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 6442680344) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632900) (lf 954849988864278558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452463) (lf 122609505796156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6510092313) (lf 878294295977984016) (lf 6510092313) (lf 6510092313)) (node (lf 69823350956063) (lf 918834384642424856) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 8855337970971087274030) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 1071931485487333384) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10134610055) (lf 141304359002305) (lf 8781505953182282924068) (lf 10134610055)) (node (lf 11611234443) (lf 864790095440904244) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 900814488306286620) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 113257751511118) (lf 7986815079) (lf 7986815079))) (node (node (lf 113809185431691) (lf 3277107) (lf 1098982770468175932) (lf 113809185431691)) (node (lf 4362444817) (lf 79172890492944) (lf 4362444817) (lf 4362444817)) (node (lf 8781650092566125297806) (lf 1080977167783411740) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 122606552842276) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671546515) (lf 3228009) (lf 10671546515) (lf 10671546515)) (node (lf 16577454263) (lf 1080950779503951896) (lf 16577454263) (lf 16577454263)) (node (lf 974937) (lf 810740298346299432) (lf 974937) (lf 974937)) (node (lf 62129722695761) (lf 1062972120760156228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88255274414891845003001860) (lf 98966985670680) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117023) (lf 1144019866924613656) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820701) (lf 9298023803242437673012) (lf 6241820701) (lf 6241820701)) (node (lf 17114783975) (lf 747675607495917582) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 17114816747) (lf 765693304540315668) (lf 155659)) (node (lf 88859811084653856798556166) (lf 89620801110044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 1080980466318344216) (lf 581699) (lf 581699)) (node (lf 876647) (lf 927841585239539766) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3227913) (lf 1044926379994873894) (lf 110512261177481)) (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 1144009971319816220) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642281) (lf 1004392885984198664) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3211591) (lf 8707908142365311565886) (lf 1187857)) (node (lf 12148170899) (lf 7527082309176361648144) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 7084306415907579953182) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127393965) (lf 1062965521677123622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 4228112399) (lf 3228021) (lf 4228112399) (lf 4228112399)) (node (lf 12819259547) (lf 954857684640038936) (lf 12819259547) (lf 12819259547)) (node (lf 9076798002143725928598) (lf 1080956277599633448) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1990771) (lf 7674512142180183867400) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 139105067245805) (lf 1153051256911921172) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 10939531292) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 783713199668314140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 8855365002464456196160) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3473695) (lf 936842186350624810) (lf 11476787339)) (node (lf 105015105904807) (lf 756683904919994384) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432139) (lf 1080963973643681820) (lf 14027432139) (lf 14027432139)) (node (lf 8855486620552901755048) (lf 1004393985898496014) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 3293521) (lf 9003074085033454960744) (lf 10134659219)) (node (lf 64324987297813) (lf 1143993478645809168) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 864777996316704798) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140203907735787) (lf 1062965521945559082) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6509813785) (lf 3506557) (lf 6509813785) (lf 6509813785)) (node (lf 68723570810925) (lf 819754091852234776) (lf 68723570810925) (lf 68723570810925)) (node (lf 1007709) (lf 1144008871808598060) (lf 1007709) (lf 1007709)) (node (lf 66528306044981) (lf 765686707470549000) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 13221666949) (lf 14093884494345342271550) (lf 801730897652367396) (lf 13221666949)) (node (lf 11342749833) (lf 1080956277062393896) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 900812289282998300) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1080973869248675912) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3260715) (lf 1153051258388316202) (lf 1171471)) (node (lf 4362461229) (lf 756683904920027152) (lf 4362461229) (lf 4362461229)) (node (lf 61028197523471) (lf 109957605818396) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 1004396185324437524) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 3440993) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 139646432673816) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771093) (lf 1144001175227203614) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372026984762366017710) (lf 129757338239036) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 352291) (lf 2349039640) (lf 352291) (lf 352291)) (node (lf 69823216607263) (lf 1080963973643681816) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728667) (lf 1080959575597514798) (lf 1728667) (lf 1728667)) (node (lf 1135041812513849524) (lf 8707745983091911983112) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13356032135) (lf 141304291885248) (lf 8707800041680603316260) (lf 13356032135)) (node (lf 1417261) (lf 1135014320561684532) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 94564442800156) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 116556286394452) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938927759) (lf 3424567) (lf 1062957271447273532) (lf 96217938927759)) (node (lf 7583834153) (lf 6420178585559972954128) (lf 7583834153) (lf 7583834153)) (node (lf 44535523156041) (lf 116554675683356) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623227781164) (lf 1044957720103157796) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12282159239) (lf 3195245) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841239) (lf 774711497837576216) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 864783493874843688) (lf 974871) (lf 974871)) (node (lf 13577312605488510992464) (lf 1062977069569114216) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 125905692598437) (lf 105564055535640) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 109959216431128) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 9298059832039456702516) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164312) (lf 1044913185855340558) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 9002812830075578630164) (lf 1204357)) (node (lf 127005338443943) (lf 95668450738204) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 131948912312344) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 100063611977782) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812293645844612) (lf 3162383) (lf 8707718977986822127654) (lf 900812293645844612)) (node (lf 7449468971) (lf 13087211616) (lf 7449468971) (lf 7449468971)) (node (lf 13758980235) (lf 927840484519739420) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 116007604027400) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957263) (lf 3424585) (lf 9003056050843736145988) (lf 5435957263)) (node (lf 16308920467) (lf 864770299735310352) (lf 16308920467) (lf 16308920467)) (node (lf 101553901350691461164236816) (lf 6715398556030482104350) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9298240007368015970476) (lf 1099000915765919782) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 105014031999119) (lf 3424633) (lf 105014031999119) (lf 105014031999119)) (node (lf 16845791403) (lf 1135001672419213336) (lf 16845791403) (lf 16845791403)) (node (lf 8120901717) (lf 783720899605282860) (lf 8120901717) (lf 8120901717)) (node (lf 16443662515) (lf 6272631650169745866760) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 139104664527069) (lf 6272640672762163413028) (lf 4630585349)) (node (lf 7046766631) (lf 13087211548) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 900806791724777500) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9298113881832055013440) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758505099) (lf 3227941) (lf 1098971775351881770) (lf 13758505099)) (node (lf 131404458746027) (lf 819734300642705424) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323589) (lf 900825483422728220) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 116008006680590) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 3424597) (lf 1153052362329145452) (lf 12013756563)) (node (lf 12148170901) (lf 95660598853656) (lf 12148170901) (lf 12148170901)) (node (lf 1728595) (lf 900806793335734302) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 1099000916034355242) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1946361873) (lf 3441023) (lf 1946361873) (lf 1946361873)) (node (lf 11658900736126696718380) (lf 927840484519739416) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1007643) (lf 8855247898978539700270) (lf 1007643) (lf 1007643)) (node (lf 112434676557187077582389300) (lf 8707628889501600137224) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 2617319431) (lf 141304358953151) (lf 882795691481989156) (lf 2617319431)) (node (lf 1044928033423917192) (lf 900827139535339566) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166948361) (lf 92365419511836) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 954875277631717452) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 3178801) (lf 140749434224690) (lf 43433863667727)) (node (lf 3154452497) (lf 819734300642738192) (lf 3154452497) (lf 3154452497)) (node (lf 100949364644900102929432590) (lf 954875276826345500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1044951121959649300) (lf 1941613) (lf 1941613))) (node (node (lf 954862087049461892) (lf 3162467) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512780695877238806) (lf 810734797835190296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 7084333443002902364200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372022478413690945710) (lf 17180549180) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1400995) (lf 89620801110040) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 900825483422728216) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 7527091336166825705524) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023543) (lf 8781587002582412951560) (lf 2023543) (lf 2023543)))) (node (node (node (lf 79790579942186610048679940) (lf 3195139) (lf 1153049058962374692) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 105564055797824) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 1144008871808172060) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 9298239993616737894484) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 3195197) (lf 1062963868517138492) (lf 113810124955787)) (node (lf 11216124835161132335144) (lf 6420223621556246741008) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 53331750412361) (lf 1144030862041055260) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639757) (lf 1099000915631702052) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330573011789929414664) (lf 3342701) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 918826688060915736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 8855337967672552390696) (lf 1777863) (lf 1777863)) (node (lf 141303419363561) (lf 1099005866588143720) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99517413499013) (lf 113262784528408) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833775) (lf 112156629106712) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 954862083492184116) (lf 1826911) (lf 1826911)) (node (lf 1693419988264484952) (lf 140747018305550) (lf 1693419988264484952) (lf 1693419988264484952))))) (node (node (node (node (lf 1204359) (lf 68727329366077) (lf 1062930883168141332) (lf 1204359)) (node (lf 127005875364007) (lf 100066497314844) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 131949449314328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 7527172407557188288576) (lf 1876163) (lf 1876163))) (node (node (lf 1812062219) (lf 3178773) (lf 8560226090190170095654) (lf 1812062219)) (node (lf 4228243471) (lf 139651063988320) (lf 4228243471) (lf 4228243471)) (node (lf 1679437) (lf 98964099989532) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1004417075240370184) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 663569) (lf 3457357) (lf 8707908152260916215888) (lf 663569)) (node (lf 33538661834773) (lf 8855337954478412857360) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178595529) (lf 7527082316872943042590) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574827) (lf 950363986388828202) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 999903581552427150) (lf 3539321) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 137451705548954) (lf 864786790262095896) (lf 137451705548954) (lf 137451705548954)) (node (lf 6510288921) (lf 864785692898099244) (lf 6510288921) (lf 6510288921)) (node (lf 9224480056519836713138) (lf 8560027915313891016712) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1122437) (lf 1153060609606910172) (lf 8560036937906308562980) (lf 1122437)) (node (lf 57727112224777) (lf 139651063988252) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 86867861291036) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 1144019866924875840) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758734481) (lf 3162407) (lf 8560172049193664806954) (lf 13758734481)) (node (lf 131403384938639) (lf 927820693310210064) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738501) (lf 105559559241756) (lf 14832738501) (lf 14832738501)) (node (lf 7449960491) (lf 1004417075643023374) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 109955994845208) (lf 12148056213) (lf 12148056213)) (node (lf 1990867) (lf 9298077834343338311710) (lf 1990867) (lf 1990867)) (node (lf 132507191861423) (lf 104459175182396) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6509797393) (lf 107212047581200) (lf 6509797393) (lf 6509797393)) (node (lf 35738356211759) (lf 98964099989528) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810635) (lf 864786792409727022) (lf 1810635) (lf 1810635)) (node (lf 139104664576181) (lf 882780298319200264) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 9597689991) (lf 9445881521099197104318) (lf 1071946878650122276) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 1135002771931029550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527523827993837576) (lf 783720896249823260) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 1144026463994642508) (lf 16443547813) (lf 16443547813))) (node (node (lf 81605370723245044590043146) (lf 3326257) (lf 882809985133166652) (lf 81605370723245044590043146)) (node (lf 7583686673) (lf 927820693310242832) (lf 7583686673) (lf 7583686673)) (node (lf 131405666967695) (lf 1135019264605519900) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930605) (lf 1004393987374891044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1677910023) (lf 3309923) (lf 1677910023) (lf 1677910023)) (node (lf 12282388631) (lf 918821190502694936) (lf 12282388631) (lf 12282388631)) (node (lf 9003002017000365523092) (lf 8855220874082240544808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211053) (lf 1004410481794383934) (lf 7584211053) (lf 7584211053))) (node (node (lf 55528894308389) (lf 94568939094040) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691372703) (lf 105559559241752) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 7379562419573154644020) (lf 8389402717) (lf 8389402717)) (node (lf 8121147447) (lf 1153051256106614792) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 79791760605869320014209030) (lf 3260675) (lf 1153052357497307172) (lf 79791760605869320014209030)) (node (lf 7315234853) (lf 927851487487967304) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906121) (lf 900815587817930780) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 138546787582048) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198697607) (lf 3211583) (lf 1071984262045827132) (lf 113811198697607)) (node (lf 11216124835160998084624) (lf 756683908678221840) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 53331750412305) (lf 139646433230876) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823949) (lf 1004396186532397094) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1946378251) (lf 3309935) (lf 1946378251) (lf 1946378251)) (node (lf 12953493673) (lf 1080956277062172696) (lf 12953493673) (lf 12953493673)) (node (lf 2023635) (lf 8855355982071061905448) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 1071986468652433516) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8412490009117514285188) (lf 13087014936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 1144026463994478616) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 98964100350004) (lf 778271) (lf 778271)) (node (lf 8389615723) (lf 8560027921910960783380) (lf 8389615723) (lf 8389615723)))))))
set_option maxRecDepth 524288 in
private def p40633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80414383351f660db47dd81cf0f2204ac18491b511ca264446641f990863e3c7e091db1fb207d47ea8643103e1edc5288fd30ed2358c6d88aa1154a0cd40fc8fbb0f2204ac52f88e110ea25b44c686ef0f72127c8fb4a5f83ea0c22528c7b723b63f647e08fd5103e190c0e9865504021ab419a86630ce63eec7eb914303a21e4435c8aa30dd2185c4b689a112ad1ede8ed8fd91f823f5440f864310863e3c0fa81d30eb21edc7e986550eee08047eb83350d723eec37481d10f2204ac6b4896c8f6f476c7ec8fc11faa207c7c781f50d0e1e1c6b183351f7607443c8812b0f6e29447e5840106120edc8f788e094a3476c7ec87911f82207c3218a5114be04ac8ed8fd90f2207447e0881f0c8607d418488e110ea26343dc85451f9a0a148ce4a5fa3b63f643c881d11f82207c3218fb306da358452f868b23ad29460e8828f056e0af47d98fa9046e19ac52891d68f6f476c7ec879103a23f0440f864303ea1edc4c68d6990ea23841844d638d0e07d48f18d6b090a35a2421cfc123b63f640fa81d3067e478c10086550cb63f4c2428fd5103e210c3c68d631ad635a66f786931c11358e19f8fc103ea21ac2038d631bca1a4c6ef48439faa1da419f81f51bda35a43498e04907720ec2e088429aa7354c38b85ef0abd47e633c86aca3ef150c2a284351f9947d62088434a3e721643a751c9a3b63f647e08fd5103e190c8e486eea3e319cc35751ef934223d28f6c49f018947ae37482f723d347944b751e780d2089a8f2c9a311b1477632f81d3068207f28edc65f03a601241a0820086db3ecc8bf829506da01a47c6436d9f66074c147917f052e089c33f8fd683eb0db40fa4885910a25da8e8c9a1117d0db60e68fa90486073c1b68fb2a373074c8dc436d850a47820fac31b03a607d41b691b984de47721b6c31b03ea074c1b6865b040201347e08f8f065a0c7c7ec91b91f750db618d81f503a647440fa91db1fb247841428fb31faa190c18d81d30c3a19547e987691f820c84196881f1f763e3c8a9913f12da0db443a88c92369478e0e980510cc208028f0c31b23bf074c8eec04903f5476e18d91d583a6197c8e8c049040147263ac876922863f4c8d8c6730d5907d68ed828503e90c0e46b91c883eb476c8ea82511fa6090c7d4866b23a207d47dd822d1f6646c48da8303119621e4460820f001a47747ea863b23ad477614591db809207d47dd831b03a6080c32f8fd906423f028ecc87d1185475e8e586bd11a6258630b888512c14756137831b03a6012410191d38cb63f541408fc0a3a34744121917ea3a30a3c0e982431f52473e14e829b1fae3e3436780af239b0a1413651cb8d7a09728e4c40705ed471e38891b78d8a1b1c2eb51b584de46d21b6cfb322fe0a4c1b68fcaa3633ecc137822d236d07d60fa91b11f1d470e17b91bb917e268446b51b18266013418d815083eb07d47d982852386197c7ec832d1f8107d618d81d3237607d413a8fd52323012432d820283eb0c6c8d88349237609447e98259048645fc11681d32386187432d81f523220c647ea849f004a1af43b4825d1192031c43a810f238b235c17c51c3863647060e991bf8092080a8ddc259045a0c6c13781ef048609447d4917f1fa619ac8dd8fd50d7a18ec3b4825d119221d44b1896d0d2a454c40b87ad1fb246f63cb87cca3770c6c7e0832d1fb246e63cb87cd10623f6a8d8c259045a46c413791b7848609447d4917f1fa619ac10688c110f2232c8dac25d23671af41458fd4a3630c6c12c822d03a6090c1288fa922fe3f4c335820d118221e446580490406196c7ea86bd04ea09728d7c9a3119546b60958304a35710440288661086146a642c8870a34f150c2a28fcd082201443308432a34b268446451a39182268c47151a1803a09b28cfc991120d46760e980510cc207fa8cdc049018546664c888b6a32f191c01c81e892b721f44ad8616a32b0a6c14e8f8d1fae02bc8c9c6cf04d9464631c865b1faa1af43b4825d231f1bac38dc8c9134225b238bc7170c361c6a8c6c1cf00b20a9410748ad936622b28c5c6732295042e32986aa8213042400e810aa3133e747e083291f1d461e281868d223d3ffe8c38fff065a416a8c3c32b065e40728c2c0570cd6083a8c1c0b30bad460633f86c30ead24664c48918a2ff3ea41488fb28d6b2d745b3868d16d11ace35a86190d653e7e11b822f1f3d45663009158a2fb07340e581cf206d45ee1599176a2f311d4232858ea2ef1b3c3a846d18da209b28bac60307fa3ba23ccc58f0bae1e6431b880f0fd945ce1d09171902a204c31b516fa29e06848b6c183005d122e21f8441045512162458577090945ae20885550cba10d28b4c85710e1459e36686cb0bad45964a6869b935224d234cc69b0c121a628b1c48d0949221e443892aa2c3180421e84930a3213928afc26305914576405915b84c60e7a8acc43d09d1455e408885ea2ab202c420492d892613123aac6250c561e743a888628ea71d543118752873724144d1892c87330e6c2ea8398a2a71af437451518cca1afc396514f82ce06040d0514d857e08aa8a5c6510d55452637b87090c6d451e37c870b0c6d45160c2819a8b5316943f945638a72158c2d4854aa2873f5c3af8fd4a28302a405685d68553073c154825ca27f04cc18c513d8396079289dc0470189) (q (ReplayFast.packedGroup 6 0xc6c19b833911fa3f026a9cfd51fae450c552c6b90dd123f60f78f9d039609f47c7803903c222dc4c888f9116a268c46c8fd911923ea474e8db11bde3f547d986c9071a37b47e586590c9e10047e6825705ee0edc2a28759102e0a246a943d391fa232445f81ef1f3a072c1a48aa506b6082c33186090c1e19b47e58001001201647eb8f8d1bbe079412f88b51f66268c36782b911b23f0420082f707a61d64422874e9bbf07bc6db8f9c8db33ea40ec81ef1f3a1b6418c861d0c561e5c7ec8db703de3e7432588c9039637bc7d9838d1f963f04200832b03c622d445b89a31322236447c82f71b620edc3ac8ddf1fa937be46488bf04ba096c3078009041d37b61c68fcb08020bdc1db87591bbf205c14487129b6307bc7ce81cb23963ecc1c68fcb1f82100440f83b68db3232409986d903de3e746d88db784fa3f026d8c1ef1f3a3e3c01c81cb04ba3ecc1c68fcb1f82462420081e1116e264447c818b07691b660f78f9d02663e3c01c8017004a232445f8fa90396182c307820f001236547d9838d1f963f048c4827d0802079c45a88b71346264446c88f905ee0bd41db810f0db2030c1448fd49b2b072c138825a9ac71d643884aa583de3e740e5834906ba3ea4117820c94ab0ce41af81350631263e3ac86ac92f7169c2c749678c9e1ab243ec7710d5d21e6037822890eb013c8b541f9863607540f78f9d1f82462418e832b1f763f641ae8797227d07be0fc824303dd1ee64c8896686071b0c38941f58312061c01741ef9f82101c0fc822d0f720c0c7d98fa922fe09447e9866b03de366c43a88d705ee1da47ea828b03f209447e9822d0f720c0c7d98fa922fe19ac0f78d9b10ea235c17b87631fae1da47ea86c30cb61d6447a8aa50e2507be0f7833506063ecc0e986bd1faa196c8df830323663eca0f7cfa903f209447e9866b060645fc7d981cf045a07d47dd8db11196233443c887d11822394107800b03de184c18441ef9f523eec0fc822d06063ecc0e7917f04a23f4c3358db1119621e4460820d06963f2c8c68f8d119221d446b87b912f607bc1608fd70ec60bdc2038fc083df07e40f581ed03de0c0c8bf8fb3039e3ea411682511fa619ac7dd8db1119621e4460820f00a6002c466887d11ca358c0fa81d314aa00bc184878f0f22061c7ec83a110161f324bdcdb1119a21f4472830322fe1ee40fa897b131e36524bdcfa903f208b41818fb3039e45fc1288fd30cd636c44658879118208341a58fcb231a3e34107805312f6232443a88d71ac61ee41608fd70ec60be4396810f098e0fbc0824db19f5207e41288fd30cd60c0c8bf8fb30f7208b40fa81cf04ba096c3098009001e083c8d183089b37073c45f88c9041e002412f4d6b903e3f626b4c5f31079359646691d92319358e7d481f91ac619ac1288fd29ac702741818fb3039e1ee48bf825b119621e44608fa903f208b48c680a71f193586158806904da188c1154aa5902e1ee40fa83b71f812a860c3839c94bf19cc3bb91f291c722fc4d088d705e921de43b8010860707e41218fa906063eec19a8aa1154a238c1438a5e954b098c0fc82511fa62a847eb876306063eec19a87b903ea074c6cd91910f0d2a861818fbb066a07e41288fd304863ea433581cd0f7208b40fa86cf15463e3402c829b041e22fc43a88d711ea2a8415b8fcb04c63f0420082f7076e1d643b488171faa196c3894aa38d9e074c05782b923992a8614288e294bf07e41288fd31faa1da41218fa903ea3f5c3c3829d1b6d29464c888f891c71ee40fa81d3232a3652181c303131e07e41218fa911c60d2c7e582511fa61ee40fa81d3050a012405582030c36196c1368fd5056e1da43c38d9a931f07e41218fa9039a07d41a0833f1fb23e3c3c8895d82560c22471c30303f2090c7d481cd03ea074c18391ad0f223e3c7ec804d068a197c1428202860707e411682431f5209447e9866b11c621e4460898d03a6473c181488187fe0e12181c1f9045a090c7d482511fa619ac47188791182263447088750f7207d44408fd9068236541438fc11faa1da4181488183f2090c7d488e310f223040e6822d04a23f4c335820f00b23e34057800d131a239c440895d03a618f43c886170d6e47324c6c1cd051e0834107834b00b23f2c15a8f8c8f73474c13781d30092080c3dc83411fb11ee61378fc105023f541398fb303a6012410180ab131e3f3452881f903ea19241218251066a0cfc7d484851f763e3c0e691a70f2204ac18488e110ea227c4c6814b07661ee2528c03b067e3e3a4c7c0490982032a455c99112e122268dd82fc908704547c647bb882210d626084348f6f10343248545083d1bbe2d3855a83f3074c0fc826f0dde01240ff46efa3a607e602481f88c2b2684470436d911222aa0fccfdb23b63f647e0836d1faa207c32188431f1e07d40e98e9d03f21bbc30986150f223eec19a91e304023f3432a854500763f4c3b486e912e221f4483898f083a1eec3498d650be2157a377d1db1fb23f041b68fd5103e190c4218f8f03ea074c3778fbb066a478c0fd82011f9a19542a28fd30f721da44c7887d050a25c48a98fb28ddf210c7c781f503a204ac6b491db1fb23f041b68fd5103e190c4218f8f03ea25b44c687b90a8615147e684110cc210d424f91c886db210c7c791db1fb207d40e9865b03fe) (ReplayFast.packedGroup 6 0xacc7eb87630e560bdc1e191ad1f1a3e3a21ac98d03de3e740e5895d086a18e432981e9007a3f3221ac1df131a25740fc8fcb1f82100468a8fa9051e0f4c7dd81ef1f3a072c6b58f8f119e10d43c78817076e23d44d088c904ba210a3c7c3d31f7607bc7ce81cb0f1e0c2400281e90c9a192c7e68fd90686450a3c7c3d31f761e3c3c88fd906861f3221ac1cb0c16184c21a48cf83be26344ae920305e234547d4810f051e07bc7ce81cb11ce25f44b988cf1f1a182c0f48031000629547d980ab01860acc1448fd70d723f527c6c1df021e0a3c0f78f9d039609747d980470156030c0628289093e3f5432386ea9ad726344ae8d151f52092c33c81ef1f3a072c8cb8fd50d5a1df47ed495d9fb63f044c681f91f96100445b899111f20edc6b588b31342232468a8fa9049619e40ef828f03de3e74356877d1faa2574421cfb30562210a6b5c64f0ca235ac7ea48a992aa22a26f7c0ab0185366e02391410185077e0fc8fcb080a077a68ac1ef1f3a08bc1e98fbb03f23f2c1a5828f0396480c45989a1117e2384105800b0609077e0fc8fcb051e0f4c7dd81ef1f3a072c68a8f8d03be3ea415f82b11fae3ecc35f825d1196268c46c82f505f608b411e87591bdd077e1a5822f05ea236c4c881df1b35450e32e85550fa937be7e991431aa719e44b34d15851e26347e08d1511ae23644d089a3119223dc1da8def1f66033c094818b1f1e011c0558263018534564c6828f03de3e7417a82fb045a08bc11e87591f523f4c33c86ad0c72193c32991431f9a0acc01e8d151f6526361e98fbb03de48147ce49778ca21ab2461c64f0e29077e30686090396230c472820d03be0c1a4aec1cb04f2472a0fcc1ef1f3a25747d9827103f125764c681ef1f3a0abc1178fa883f326340f78f9d039607e44c888cd045e3ea415e82bb23ed07e64ae88e5116e263411681ef1f3a072c117823d1f523f4c1b182bd057619e47eb8f8d23e6234c480897703f23f546a9916b1fb21944356878908120e0c18d8343232e3e3a8b5c81f1f8107e61e98fbb03de3e740e581f91fb20c943c8843583d2001418441f983de3e740e5843503f207a24aec8e5131a0f4c7dd81ef1f3a072c30681df22d625747c7516b83de3e743258fd90c8e3f543268fcd009e45aa4c6c3d31f7607bc7ce81cb131a3ea415782bd05763ecc7eb8f8d04e247cc4668991116e481a6cdc1cb116e230c0f28001041526367e0898d1f660f4c7dd81ef1f3a0c7413b898d1f6607bc7ce920323de22cc7c689a10582366c7eb498d87a63eec0f78f9d056e3f5c336898d117e26844598db707a63eec0f78f9d240f480c902c31d1f81480e0f78f9d039607840f18031007a00e4323864b1f9a3e3c7ea8fd922d713048b5520185ea47fe8f288b4a3fb19e48fe40cd8cae1c62064c0c9002a0332528ca51116d468633f86cf234208aa8fec069045547ee32e87cc9b371afc6cd51f79fae3e348f9c6bf0556028412f51ef80b20a940e591ef041e182430781e3236646fa8f7c1cb117e23044d089a31166232c0f1860b237d476e08191d780ce163a47dc97d11f5474e0df8b3ca39f2df40df8b32a39b2b3c0dd8afea39319cc3a751bf81420a9412f4d9b854e19b46cd51b58bae450425980caa367469445951a783b20ce43cb83189217252448551a38c9e46c28cad1d11165464632787150c461ab28c4c0cb22ff12d426185d69d3b10fc2444e0998622ce40d78c9a9bdb04cc6efc04702a12a963ad8aa49b63110401748fd881a151420e43d383de3e741e9822f1f5208b41ae81d9047a3f4c33c822900d23e34011801f044a0a3c0e588fd06320c6c19b83391f1e3f047ec80390c96345413e8fb303d209ac45988b70c6e26844c8864f119223e46d88fd49a2b072c13880a104b623344c888b703d123f6188838687a70f4c1ae8d15051e377c7d988fd1c1237b47e04e0983de3e74312867f0cf23f5c7e986411d3923f6009801f00d223f47c68797062238247ec4ddf87a6345414781ef1f3a0acc1578fd71f963f0413e8ddf0eb2450c3b18fd30c9e092c8fc4d1586ba07640f78f9d1a2a23f4111822b049619fc7e98fd70c821d8c74e8fb3071a3f047e5827d0542377a74ec1d903de3e740e58271052e1afc12e88cd132222dc0f181e5063600e489f8f8e91fb0d740ec81ef1f3a004c00e801f00d20c647c6831b06723f047ec88fd116622d445b89a11346264446488d911f23a747d99153852a02846ca4e9d83de3e7413e838d1f960a7c2008db105ea3f540878289018534561ae81d91d3e189418b8797062208ac7ec801300da01a47c68e091f660e341ca81f91f96068414f818f1a2938260f78f9d0c96072c14a82710142096c4668991116e078c19781511f1d37be0508a549bdb07bc7ce827106ba076447e88b31342232452a80a11f1a453415d8fd71f960aa635f82a89bbf23f420088b523ca0bda52ac1ef1b2a3e721e9cfa907a645fc14c838d1f950f4e1e989a111663f0447ec1ef1f3a072c13e86d91fb20ce43cb88fd1faa191c0f181e5231200f47e6865d0aaa1f4247ec1d90f2e295419c81ef1f3a072c74e8e9f0cae10d40f081e523121934320913f1f9a3f4c1b08411009e15548bc8432886b195c0f78f9d006200f401c8fcd1f1e10442aa84348db3072c325832b03c50f4e7d483d30db2))) (q (ReplayFast.packedGroup 6 0x25aa498c90112612436480890c8877252421d492f929224ba44dc949113522464a48890914725f445146179342185a4a0c9a112f1225e4d088968c2f255c30b493f92be185a488c9590c2d16e64a385b88ae3250c2b8490f928215c244ec9450ae1225649f85708877244421d487f921e10ea096c89d0259029644a80a4802321fc008487b90f60042108c1cd0421485e2fc9216826b0ce43cb813506be0c627e9c5a70bde3f4a427c5fd109d16a63ef85a88f6f00ec3db51fd83aa47f28f9c1cf23e5479e0ea91e68f1f075c3c7448b83aa122a8bdc67f22f51b460eb86d0a2af180c8ab420383a6080a100c1d3040110ce20884328f3f14fc3cf41398a8204e20fec1d303f907fe0e981fe83f7074c0fd422983aa08a2115c1d50455089e0ea8226844b0754112422383aa088a2afc53b0abd156629d85588abb14ec2ae449d882a1272217c411085d10c6208843089cb1804272426d83ae09b2273c60109cd138e30084e289d3180427444eb8c0213aa431c60310c5216e301885a90bf180c42f431983b20c6289fc1d9227d067e302819e833318140cc419b8c0a066a42ec60310b921863018860a48f0fac9234fdb8fc63f6a8a7c605229d068630281a0a54f10fc2c752a58a0e1b7489352a3887a4a862908488a53f1234251529d81de4a6e0c283ef033b18140ce5299a45a1fca94bc03f01214a560398176a527149c24152918ca21f2c947c6250d594a362ef87fd0fb63122945c16106b124863e187bd1f1d241e3789228830718140c148e18f662382455c6eb1156241a473c9551241238629c85ed0762238222ec43922c61174473891ca513195435748e1904a051447052878b4a1eac91e9285a4721fd2941c0e301d200ba91ec5a50bda48f2624c59d18914a063ef87f2a4ff1f6c3fe85ed07621eb4624d24f1049269e4ca87ee926b1f6c3fe85970f561fcc4ca89a9126a269c624527d9012201c31b527b8b86175442049179332245a8a2c1a72289499640283fb24c949e63fb8993136326cc2fe89b1109523964c888e49faf181421e85211fad49de3ef87f68aaf02f401745498a721522212c5571fa6109438a5275887211824c2c99713322612441c0111292220a939c64f0c6d0f4e30183d29273255449c49239366248a938c6730e9949be4058f9c960b0bbc1768b04a4db00fc0614db783ae36da935c3cb24b949963019264a4d315a42b38358a4cf14e42cb81450f62179c2a54fd38a763f4a421c53b10854996432873d10bd261e4c48986a4c717cc3818838a4c317cc41c525f8d1e1fda377c53b0be21f1c37751458382344a495c605228923c62f9883e91df17f447888ef12aa266449589b709aa16d44285257a4b2495a92ec20706b1496e28f9158a4b307040dc8b90a4af367c5c6c1bb1719495638192538be62102928c7c10c6d493e3f9923ba476269a926c5a50bda14e409f87ab0a96492e91c87f2a47b14e409f923ca493053c0a6802ea48f18140b68185034149162f88840a487124c2eb51e58bca479291dc9a9132947963fe87db0a72165c3d5923a9197232c8f282f4a447180c4339222a48317042e1839ca47f14e491ec7ab0a95233e30288ce87a70fb41e9523b8a9624d449c89a912aa26544da89af0fde21243ad8820a4731a6c4ca52378f621fca91ac7db119148ce29c84190a8d48c63fe895ca45f00fc06348ed936623b23a1c743245148b66b58992a45710e449ec9b3127a15c2914c7e30fce18da913c30106a948964dc8929931224a2911c80510b948863e385f11079487e3d687f29aab0f6c2054c498bda14e43d588250316152a5b7cc491aaa06ec5b7521d8c0a0fcc8a2521b8b42486634687f6926f45c449b52178b361434303521581e24582909c53f0bad24de1f4839d073e0c5449b52118a4613a2906c6052419483e2c2858d241b0f648a2520b81e64582904c5d51079481e1959052a40b0d54901c99911dd229e4cc88a6a3ef202c41e51978c060f9c42e85d50335464e407880d0c6d45ae0238151228700940654fdb8a7e20343cf4fd98c0620441f988629faf03c4272455b8a7617bc2ad4fd58a76156a7e9c4210aad3f3632787129f9714ec2ab495392aa254a461c6c30ee2230a04dc4410b1d026604c8013013521f6339864f10f93eee3a187470c6d3ea618583989f3b0c2c1ce4f8f8e5e1cd431b4f8d8c0a0f7c0b6819a8307060c071819891e7240c47948bf917e24d26dbc6c904d936564a58d6b936626c268ac80b14ab17cc381883e931b17f43f083c3109525ce0c28605228a0e740b3816d063125762fe87e1079a212a49bc26b0c6d24564d489a691c326ac470854a91eb24dc41289991355239e4d4891491c3266449b48cf87d605b48a248c98bfa1ff443c884b134e22fe4d489b49163255445848b792a625544ce48798ffa20920f2c03d03c9210e2f784210ab11e3e05582b323251a0e03d8681917e268444546118d061a042c744358d9e1d3a1e9c8110fd221720f7c1d50d0621e20efc1ef1f3a36dc0ef41f9808e032a0efc28f07a63eec0f78f9d0396077c4c68d151f5210d47e9823d240622cc4d088c911c207e4184800f1b2a210a0fcc98d03de3e7421a8fd3047a480c45b899112e222d44d188d9116626844bc88e1119234547d481f91f960a3c1e98fbb0396184c308825d1f66) (q (ReplayFast.packedGroup 6 0x1c1441d53ab820206729d4c3cb0e4e409a9d3c62b0e29262e246898aa74b1f7c9b553a38dca209a9d0c6a90a56121270ec7df0fb638729cfc7ad0f5637da9cec27104fe09f48594171825e05c29cdc04d08f3197c10144518b3a11e2226c539089a24cc49d869b127a0db44ca817708a21fd29ccc70505194e5e02791f4a64f03cc09445638fc22f422a6c84f245a1fda226c5390ac615349938177114a0db449e899f08994c9e2278459264d36564278d950c0d11e62cb85a5181911a623c84690b1d4e5633b86750b1d4e4e2ed854aa72330442cf8e6ea717305c9c58d48a47348e42a553518fe616a42cb8c0ca40f19449a84a51839e09c40f243bb94a20eea86ed0dd2722481c86b539186420c9483150dda1024374886538f8b3a30549be87b11f114d0e9a18176a71b1f8449fc93f0c0d4e2632d9388a71706ac59453898516080a7c4c5db24953e167c2881f1f114e1e3ef924aa70b1eb49c1c7fd253217fa709c7db0fbe384a9c0c7f326ff22dc303537d8fb61f7c5ea537b8fb61f7c70d5379873a1b441cc537786fe05529bac3af0dca441a9b9c0a1052a096a9b8c11505fd4dbe1448db6a1bb0c7486e536d87ae456a4dec2690c6d23ce47989bca6d7165c3d585e5249523ae475899ea6d31ec43d68c12a6cf15ec0cd52058fc248144db5365a35e23629b1c935178637749b0c7df24994d7e21e851f09114d7642e885f0fc6241c7c7935b8f8a20ea9acc8850dd54d5e381892c93631cf442f493f9362252a0acc5f30e0613120aac159002e0552390c7ab0fe505fe0a287b1249505f62db817d02fe1c84424417f8b6e05fc4248883127d4d56392884ea6a702bc017496b815e25aa9a8c64f10754d3e08084eaa69b02bc36848e18ffa238249fc71f127d4d2e36782b304d94d261888636a68f02ac1365345882a175a9a1c07309094d061ed873d22ad113622687f4a67f1cec271533d8b1a0682937c18524dd4cee3ed87f28d4f1a843538636a6731b0c31b533790220e7299ac2bf0ea14cce135839ea6630c041028356a65f243445e47458e8a1d0431b532d8cb210c297ccd6b25f2213406783bd033d4cae0a29024a6530ec481153278fde4c9644e899ca64718943e653218f2a1f3298fc0a701854c764088862a63716242445319887a138a98bc5b5094d4c5615c9176920f1bf448353138e0614a43c6442f809610ba988c04b261f1974219530d8872312207dc1a101eb03d407d802ea61701a442553098d2649da983c0f1025124b628d892ca60b0c543cf53038fc24842980c66123e94bfe4948950a5fb149c2418423016e00ba97dc4170a914be66b589230ffa1c8c424856b09ad4bde3618714a5eb0fe40cd524ba496152a979c16102ed4bc60258430a5df17f40b087e1113a26ec42452ed89a2489442452eb814e031a974c58d03354b9e25385b51041086e10d87eb0d094b963f483f910c54b8e0398486a5c3017c04952d78ffa1f6c96b52df87e622ba96ec01f02a122be408885c813724a4457406780ce026a96dd27d0bad4b66392884ca5af1c8c42452d58846120a969c04701854b468a4849509894b3e2da8848a59b02342138482a597169493f52c98d7218ec34b86eb128e2592957c7db0ffa243c44e89b71356267495752c78ffa4b163ed8848a587257491685a8a58300940a852bf8ca2452c186c6250f9505a60b4830c910f221c4d752bd8fb617fa95dc729109d13868b384e109394ae621e84e4a56f10e426952b58cae1c4a959c4950bad4ac604786a9025212140258999814e032a0b7c16f13314abe42487ef10421c7434386d70f0d4ab60ce858d0baa218a955d22509a1262e268876f110e262a954c167005d49ae3ed92118ffa17fa8e5c18503310c361868138a37f124c27147d586861f3e3ea861d0f9d459689e91ff05fd367e320913c98cb176c3d5860722ca152a5c6cd9f171a31928d6c167027146863f4885ca30b194c21851758156032a8b7c6dd0edd45363d585a89f3f014433082029ac3201442d49219242216a624c48d09a12c167e58fd5029e10c2552c49309c926ce39283cb109d26a602080450ab1268e0b789a180ca163a4ccc169005d246e25184d11246246a212c53b0849265e2ef8c48932318148b747558f361d524c4c7e124d52606302917492fb0b8458249798c0248424b7c8671aa9079632681e492d7075c6b0495f8c762a924acc1cd237d255e0eb91a092ab08d47cf41d183a246b24a4c2392309240e0e791ca84170734105484b83aa4532183c1d1060d0c260e88308860b0744182420f839a083a106c1cd0419097e0e7825e84b7073c12d4261839e098212ec1cf04b9106e206841a883b103420e441f881a107a2a6c5390a99078e0e581e283d3072c0f444d38bf6134a2a5c5390a95151e29c85468c0f17e430345ff8bfa212a0c8c5ff032121362fe884c909317f442448518bfa214226cc5fb09b1135e2fd84d689a317ec26844d58bf613520f3c1cb03cd07860e581e091d7240c475489d92aa227243dc99110f522864c888a0911f264444749119346244243bc9a310ed24164d1890491ef268c47b48b5934622d24a3c9a312dd247e4c4891e91ab262446a490f9332243a4a2c999132d24764d4891c91d326a447445b9936616e2096c9b3025902964d980a4920324044c049439202) (ReplayFast.packedGroup 6 0x50c0e281af199a0df44ae8cb3186632d456b8c65030a06749f6886901e232bc27e8ca892bb176c2a5869b132a16a244ec7b10bb6050c2a5869b132a33342d48f890fae488c65a4741a00e102c1bf895d0f9e023454585db10961ec429c8451014a0df459d87df0fe6264c4ca899d1ad61a6c4a985470c0e1d0408f8aaa8e83105c5a6837d167617e43a08b4910d2384c5a78b3f2462112c598889d02b648323a0c4ed13a227543ac850709fa14344368b4116862cfc2499161087a023c07680e709c612143a080bd0d4e00bc18b8fda92bb401c0468a8b0bb6212c3d88451014a0df459d87df0fe6264c4ce88ad11da35ac4a9860712de2d3c205886b1692141c27e85110a1a2d045a18aab167e124c7eb8b3102c62572805c1b31555401e0468a8b10961ec422880a507b20f6c8038143035e3334623500787b6212c54587b108a202941be937d16760f6c5a787f3132635ac47688ad07ae0f641de884f0bfe16dc5988b3702c6064415683589f2318ac3e84e13811e4e82666c7db1f112a2e04680a515162d140d783d918792a2e1be884b1516333404680a519562d140d781c502c230f45708e1312de33da709c80b030a102c1ce819d10d60c0406780ef01e233c46428ce311df1c941e584fd11de0d526d3c86b14a933363eb92231c252a2e0468a8b10961144052837d0bbe1eb46558a2d14562d140d781c50b5230f4570899d030a30440cd819d01e2038c4a9857b0b1605ac671802f0c0e13dc04484ed09e2333496a8cd69517029467a484b90960294679484b811a02949bb93cb10962a2c6834c118302059c0cd4a8b90162d2c1be8cb1146a0dfc0e28ae712de06bc621818507b225cc0ce86250c56342407780f1191633a4503c75707961ca4813484b814a2d2c1be93cb011a4ddc1bf88170f661f3c0d781c518862b9c0c2920d07b205ac0ce902901de322c14c82a1201640c433f884a940b1f841aa487786420d52046c0a519f602940468cee8f4f1b940bf408d88a202941be87b10f4e050c0468877195a30fc3ef896f19fe281434d899526a128162a585af2585280e997841a90ef0df4052887719590236052837d195a1e9c0a187b108a202949bb837f0fbe058443b8a31145e0614907920d07b207b4405819d02d6488c4b9839d073e33fc3cb80af0bfa40a4017844d0796333c643808d01de3e4408c8ae290ef1f7c3d38143014a4dac67e47b5830246b23d3c0a5168d07b60b3920c82ff1fcc91d8828814b0df40bf81ed014a1e9c9bd845103464f6c60647a792de07b40bf8451014a0df40d18c0d179a4da42f38145270d07b60d480a482ff02940d480a502fb068c60c40a5814a05fc0be81bb1a9505f60be937702fe4f2c05283d906fe06ec54a840b03da0ec41d68e7f1b56219c4358185101625cc8ae8e811cf218943158dd10e4a1d3c9db41ed9cde406c0db8b2b0f4e3a0443387cf03da39fa3d3c3cb278e37423aac1b7165505f61be817f02fa0292248c5f30e1e20fa0bec1bb1c2d02960bf8b6907b208b41bf937706fa2f4460c80a5081504b60df8ac6814b30442c985f90bce14e45028a091406281c9e5875510ce21ac6138c1f0fc22a2c4a5894d11da35ac34d854b0f4e1ed490681851016056c0b58167033a0e741cf893d019e0c0412c80af06aa0d5c01783cb0ce201740188ba9041e05f408088c1025a301c43b849101492a2e3039217037e13f42838bef158e301c90a8bfa8eab30449e593c283db1ecc811417fa6ee0dfc1be845102fe10245458da7181a27e45b1860503da21a4907818510223f640ce8973073a0e7c15c81bf0eaa03c456041ed86fa0dfc9bb84091b4e401c4fd89f9181a2f2c2288c1527ae48340c2880b10d605ac0b3819d12e60e741cf8c0f0c4a18ac3cb80af005e40845d1843504da0f2c39281ed222a0cbc833502181de4f72803cc0d1796401c433886b271e06140ce93dd181e03c40778c010ea64ea45d150078f9e304c9b493289b4f11443d885e724ce0514925869b0fbe4df44ca894d179a21a43fc86070eda2f3a545c13d15161ec42f3924b0fbe06ec9bd88670f9e4ca470c4a8b8376351c708920d030a05ac0b3819d151a2a2c09e93d901c603c4077802f1b9a401c1d680bb1b4d401e80d83cb05420a4c14c8e732042403c803886922f505fe20583db08160f641be840b02fe4f7c0dd8d46a7bf0df420593df02ff11441ed937d07b22d945b185e102fd4fce34b807b27e322444b453ef8a564ac29f6c811241e21729efc1450f6206ec9bd93dea7d706042eb53e989be14c29f3c03f01894f9627893e3891a13529f0c1b703762c4a9efc4510bce492a9eec1bf15814f6e3d885e7028a492a9ecc1b7164f06ec59353d7982649fc60a53d59076005c8d353d38e0a20fa9e8c26307314f3e405839ca79b061c18c53cba79633cc0a18b4aa79704f40a28c10a7931e7418c52a982d64aa29e3c185278b03bc0ce53c38f9e30943d99328a7830f64205495d86fa2cec1e6895d06b2213c2db82050e3a1c940c88b37019e0f5c16553bfa26a05d49dec2551fc54eee0b0815d18654ee63ef87db19694ede1e59026a76b0f8c077819ea76715e42bd9196a64b4c943fb48eb91d60cca9d8c40b07ca1d42974c5c30b820f9c97493af87ce2172915c5fb24554a1e3ef9286a50b165c942854aa75b)))) (q (q (ReplayFast.packedGroup 6 0x40d62e085c3073d40ce131828ca06314ac3548488a0531ff4810c7f3245a21226ffcd1f14c937c629988430a6137a68a78ddd034226442e9844509c937762c5816b09ca376e24d802e9087169c4214dd78d8e1272586c5a709111e9e31186aa8bf30dfc5dd85f9161a2c443d380bd1be51e9e1bf808d0bf22eec5868b111936068c690837d1bb237fc2d287a69a3f0f8c07793b51a3e06723d3cc9b0bd61f7c02380bb009636646eb85590be238041d987a69baf15ec9064d1f8af6170c536c047009615622fcc37f17762c3458885f914d921463948439091a4aac4284a6d86fe2eec5368a6b1936068c6908a65982229922fcc3d90bf12486402890712412ee63278256961f08541614b0d836e326a532d28312b91e9e2ae85590f4217c43d38e0094c74ba49d792230ab23f54406842d0f992576608819f033a05ac8b64839a4522182072c0e501d600ba3ffc089010600ba3ecc049271117e669081a319350236046837f0bf22ee46ff8df706fa376441c87d91c011f7605381068fb31f7c9268c9a8bf32ee41bf808d0bf22a2a3a1d1930db721743a1885e8bf32ee441c808d06fe40a436d85db0bf22ee4046837f06fa06ec3ec894f128a453464847d9977207140d781bb0b3e02341bf8607242e13b428384fd0fb2325c64a9161186203c456a47d99a3e2c3c6f890211bd11b6e046837f0db517e6046837f0bf21b6e4ae8bb88bf32ee42cf837f10721f3c046837d045a176c2fc894d129e1a6c48a894520621eac8a687f30a8e152c3fc8a6314ca376c3ec87dd0fb605046ee88690db610642298dd7225614a40e28b0c8db718fc34b896312ca185c48287ff08361b6c4105031977220e4046837f205306ec65045f9977220e4046837f037617e46505027811e04a22fccbb9037602341bf85f91939408604793068bf31eac5dc859f0bb606ec1bf808d06fa17e42a3869b132a16a464845f98f560dfc41c87cf26ee40849b590350ade17e2810c7ab1772167c2ed860706fe20e43e7808d045a05040b981750bf24efc7f1863f08a6092412790a9210219ac6fac1e71bd71a5c64fc943117917e63d58bb9038a167c2ed8607037614e42fc808d06fe21a420b84ed19462b5470992af089632525dcc37f10721f3c046837d177e2eec5dc8baf178211442ed87df0f561fcc4ca899d0d36254c2a38607193e2d5c6668bbd1bd621a49b18b389bd7105c08f8ab51c262ecc2298455277a44d2666d2170a0e144427e8bb3176a333455a4c9f86fe24ce0d48b38907302341bf883917762ce4499837f011a20e45df8bbb193e2ef459c837d08a24f0420481bf156a24ac4058c111772176c4f489e70af6162c0b58deb0c0e485c2838bb3176a023c97e4deb82d6162c2bd8baf0fbe279c4a7894524321fdc5d98687030a25cc047819d0c3a1894244848701de149c8fa80510456095a666d215176d32d60df8ab4993f21ac1bf808d10722ce45dd93c1126706a45ab484b923a458a41cc08d06fe212c64d808d06fe212c6ff84511bee179c09f8c9f10d6068c6908839136a35ac34d92fb126520e664f886b011a0dfc4258df706fa37640b08dff0fbe14e42288839126632d49328e030bfa24f4666843707c6384c0778deb033a10e42e98df50e7e13aa499c13f0bce24cc2a58549036e1e845888e131bd610646f985f30e06498c2948ed18ba2131265ac37f109602346da837d1bb205846ff87df11da25bc70183cb06aa0d6418083d9053a21443fd8ed0907321ac6fb813f0bce05845368a6b082e1524499893b11da0db40bb81b700e62c4465a80ef01e236d46fa90211c0620141f393af10be20e43f387e30e5e197431b50218e520f2c428835520371fec180900787b23b460c2839c996b04a425c852b085d327e046837f109637dc09f85e706fa37646ff8451196a327c20b8549126635ac0d18d21036e2c4480383e707c63b446da500794da29ac41c8ed1278e36d2769c185033920e6433880510724ebc42f86c30cb248a2768cdfd0fbe26cc7014c9f811a0dfc4258c9f1be637dc09f85e71bfe0df46ec87df08a206dc0d18b111a42401c7688deb0832152434d89950fed3b460478ed107c64ed4077858d1f1204a4911824b0d42148416582c30d9e1d32768c08f06fe02346fe837d1bb24ddc6da920d0af6162c2c684830a4237d43938ed124463b4a768c4091da1401e1bf808d1bfa37fc343868d1bd6023c9068f898af6162c2434ed39c0636d43a993b69da340cc20583e707c61d4a65ac37f109602346fb813f0bce0df46ec8dff0fbe11443d0924a993f0dfc425808d1bfa37dc09f85e706fa37646ff87df26ee327c3d09285036e1a1c3468b111bd6023c2938484993f17cc64f840910ce380c8aa882d196a0f2c1e68db51a4206140ce80ef199b06dc5884cb5827e068c7698ed11a4206148bf4c9f8be647da425c37f011a212c545c1bb193d25760dd8c98909702341bf837d1096029241cc80510ce4ba441c484b82c202341bf81bb109625740d781c51515319622280ed09c92a2e3ef808d06fe30c456a88ef901606141ec819d073a102c06780ef01e20c044358c79192e23bc64e495d8376328a425c84b113b219c205484b87ce1d060d78c30814b06ec648408d86fa0294046884b08a22a2c8038741113a212c2288a8b011a1d0480380a50f62) (q (ReplayFast.packedGroup 6 0x1eca2ac88f11b5514e10794518d2e513e4a188c6a89b017c08254498c022bfc57e84f115f5510e0f5943da892510ca1e8c56a8931814a248c2aa897512c6888b51038a2bb2a25d44b035e06cc557544b96fa06ac57f54438346510aa24c605288f34440dd8b50a88b2ccca21c1a916f9510662b943f985650f60d78b32a8771814a1acd0d286a3572a1cc335074150de0508295285750ac17a54358352312a88ac67f23cd42ee3008605015e01a4086456f8ade445414b90ba8adf0a4c15090d086a730b459a81af18dd0d461a9856f06a150ce05782b104d950c6138942f806a44f299ac6c30cfe1dd426f9334a85b1afc14b82f928574d9412f542780b2509aa14c2b904d9509e3359425853646ee17c91bb041d508e304860f0dd5508603d890d11254f161f193c4a60f1ca442644d3887213dc2694e558e4e13f426a4e4d807e04849834c759c9a392427b8e54972f31d40dd8b969c8b141c722541f89e613e47234e4589fa14347224e4d89e21404726541d8d861c42a0dc7370886138aa0cc5ef0926146c37f94178852131296dc5f325b5505623b8653008a10caa09c59b09ee181aa08c59b281f177c303540d97ae3f4c5ec540b80d22a2aa04c16d07be067aa03c4fd0e46501442485670ad6181c97f84d0a80b26e44dd892912a613442b28606a8070114329847708615006364865b050e1c529ffc2850092032a9fec1bb16b14fee62381bb16d9294e0dd8b6682fb294c6a5817d19f5294e5298c4327f306ec5b450218fb640824e3c9c7149a07144ee53f78be217cc8fa53f58032009c2f980caa7bf112435553dd8cb2197441d53db99a21a3c62753d798b21a346274f95847a08dc1208f94a7974124858827120b54126139827d20914d1e36793469717318c6ce81bb17154f1e0c793c39a362d540dd8c2ea77f196c41d53bd8026007c0a953b78b3a141c9c053a98ee2259a9d0c0290036032a832d3a120ca0a0482a53a184fa09fc871538f8cb607fa9c4c1d50452008c8a3538795fe315c0db8b7ca6ff0acc11253778cbe07f29a6c08d070d4c2e0528386a5ab00640614dffa7c22f32666d37f0fed294e0d48a15835e2d2a4efca5313be06ec50a4b879b2e317c0dd8b86996b196c0fe47ed8cfe4c2a2fcc6750fd9158e422937d0ac512ae25585090a222fe2255cac50a0e2af207bc48104aa120a052c08d06fe0df42fc92d5014a2efc5d78b570b3a1f7c9a68409182203dc435886917822f0c2ef87fd196a13b425587a1234e1fcc81489950e3a245441086d7030a0e743c386a5264132d6052837f269a03dc4348bc310d62f043fe85f90bbe102496a8b5706fa2ebc5df87df0b3a27a44f3808d196a24fa5d9c1bf167112ae4f489e709da12ac5da8fd31766143c27b8ab5176e29940788089025112ae27689e913ce13c42808509176e2ecc55a843d0b4e4b3453240f7a69a10241bf80a525aa2d5c1be89e913ce02345de80f710da17c4608818510160e741cf920d033a469c057857b02d63f547e5804f005d03de9a6840925aa0dfc0528b5718220df45d78bbf0fbe17e42ce89e913ce02344338bc10bbe12ac66685c10b8617bc4a5894f033a066c5da8923128a033c2bd858b0b1a05ac283921b10c62ecc38e93e3176e03dc26f92cd005d12ae2ef859d199a25344a7891d128a1fcc90d87a11766169c7e98fcb176a105c28386dd095532d61e58b9b167237fc65a4ccd999a181a9a6c37f014a4b549e08b56814b17e40e2934d01494d9e2ee8606a6c70f9c532535f8bba141c30353518bba1404303534d837617e207ec0fd01ee00ba994c04b260f029c06252fd8f423f4a911c0ab018902961bf80a515a910ee2078669087625a434b4d1f8a5e32563c684df0f09298e0ea81d304ad2876026855e91df170c9b3855c814b17e496a837f014a06ec61840a5814a17e4046837f06fa0f9c6088c950af6162c2c6816b2446298c477918b143a022468f919704ae08ac545861926423f540278fcaa32f0134028855891df15ec2c5858d14c605ac05283e70bf20dfc2e085c325d2218c0ce886901de03c48cb92fd11de299297ec6270c5a1d428cbc37d151631e2531c0a507ce023453185c10b864ba4431819d10d219cc07780f10ea2186c317862d0d56299409192cc94c702941f39223182217e4046837f231628745318651085a3f2a531c08d06fe011c1f392231faa156453187cd084e21a431286aaa317188400c863302a21f347ea4c95814a0f9c2fc808d06fe32548c588ef1439462e025804707ce066c2ea85c30abe15642bc85a7232e218c434918a992b0df405283e7276a066c2ea819f01d22a2c2fc837f11de31e450eca6503762872545c22b0fce19fc43148ef8376286a052c5f906fe0df405285f906fe2a2c0b085f90b3e0dfc3ef81bb11de328a63cc0890092095a477cc791376254c1bf8a1d14364b5461885f9011a0f64906818511de29942bd858b033a328407885df192e181c27684f7259a325263cc37f143a286c96a8c310bf202341ec88ef1bfe328463c87fd079617fa97dc4211c25248641f892110794b562fc837f035e24ca955c5a726bd4a1634f87390f154a0e2d884d0a4cb16d42685219833e174c2c584eaa35b4d341ce516d8f2e453632b87cca0cf3f2c8338fd4a153469c840cfd51f9604cc833c04f02a1) (ReplayFast.packedGroup 6 0x45c7a3433d821e049c19e82f891cb09bc18d88f71d9e001414483091bd62394069c6030c0a3a2c74c8ea30ebe0bdc17c83ff0802034c7b38e9a91cb09bc47b831b1d9e001414483091bd63a7c17b88e505f13a7e30087590ebe1d8c19e853308fa3dc2472c005022a3ae420088e49bd702ac18d828f053a0a8c15088e51bd63a2c761803f0ebe191c35c82ff03c6043c45e888523da1baa6f5c6010c0a042485d81211d210c26144831b1d9e09bc300860506120a3c14e82a3054223946f58109021e048c19e82fe9bd700d40f088bd110a1804761875f0c8e1ae417f86eb1d92043c282849f0a5e14c422487831bd63b02472c6030c0a0ffc4728eaf28d23aea472d0bb0aab101c78245058c021814087811d02123afa184c28906363b3c13786010c0a0c2419e82f705f2043c088811d1d7e3d1c0848401056a3d8219ec7650ebe3daa184c31b04de00d40f088bb112202ac1448ecf06121124282833d021e048c17c807b0ebe0154761433d8c020cf42984505806a09bc3008605017e046417c807b0ebe014c02a81051d850c261378601061202fc299833d8eb2046417c43098c0214bc74f852c800b0c6c47b8ecf288609bc1468ea7000a22cc45d91d1234a242c44883090aaa193401e850511ca3cf422a833d097a3c9219ec6010c0a3ca435f91f30552097c75f8f61013a0024a2e833d1e153cf675386010c0a106c24f8f251e7a043c088811d1d7e029c082805300d251747854f3d85f201ec3b280091e523cde35f825e9e4b18042968f371d3f1d6408782f891cb01cc30085830aea11242418487097a1dfc298810f02460bd403d8055080e3ae2282c26f0aaa00f43268ecf0a0a11246f588e48a0b3a9c137850508363cf43b28f25097a02fc74f4f3d84de1414753860105f2043c79b8e9f09f6143c73287071ca53cde30084bd0a5d3a7e30086051d3d141675386010c0a127c79282f9021e14bc2828e9f9e523a7c35f91f304be3afc04e944c8a0b180428484f50a0a392a792cea70c0218143ac87650a5a3ca474f86bf23e6097c75f809d1db30484a2648e58aaa112420d849f1d4e2394746c6bf04b9239674a8f2d08fa3ca43b282f90a120954a2445558aaa1afc7924309800a0c6c02584c10cb210c422488e51bd60c22002c31b03c200140f143099d4e196402584c108620c2435f88b3234a097c04e80c5021e0bd417c87651d1a101c7a54e8da80611c474f48e59d4e0c6c2248deb06121afc01a88e523660782184cf2d1d1a0c226f5c6410ec619946f581e291cb1124753831b006a078445d88bd1122250c47286411dab1d8c75ec6650d2d3a9e3008605051e0a5c14e82a31dfe3acc03480a7021923964728f2d1d1b11c47948765023a0be2472c4490096097c04e800900f6183608780c48aab18043028f25052e47cc12f82a91d7a02740048f5f28ba3c2419ec06905760432184ce9508ee3cb2002c64b0c821934306860b0c720c6c0188003000a00d401c8555052e097c46688e51d1a3b547b4833d06123cf2746c4c108623a3443a8f7928063a9a746ce8d08ee3b62767c1cb04de236c46b9199234a07940f081e3000600d401c86390c16190432586471dba0a242aa829704bd15567928ecf1e6e13042aa93969dbb3b747b8546986c60ff2a33c059055a51727c1c6030c0a34341fe4f6786f60ff276ecea31dba3e0c7b385552829519602c820ea8c746640f154618ce6180430186c30ee21d32a2ec66d041d50f6050942ca86b38fc0d48cc6a4a31afca154b0b8d7e0a5c050942a91ef510c47b895f1dd62c2a77bc75928393bae1bf943c8df71bec31b4b0ba8863bcc3018efb10de1c14438495f8dae0a3247bd44304de0c6c1448ee71de62c2c1329251080e0a247798eef0c761da41478ee704de180417b88db11b21ee48ec894711ee50d477a87870d7219943758697093e112429780bb024e3a3c22c8eeb0862257c32e881f1ded50d614782b905663ab476f80590cd6083a47bcef31dce3bec3b482f711b223dca1d5251851e075c18d94351dbe0acc15782b10cf23bd47748ead0d721d7c20082f71df6235c46c894111ee494439684cd1dda1e0ca1dc3b70c06205c436525185ee23644a386030c12508c8f5849f102e207c77b865110da1e0c77684a11dd61044025925123e950d63008603286a3ab4a1d8ef50ce61d343bb8efaa8771d7c336943aa86b0a3c05586010c0a0ad415c8ee91dea10043af866d05ee236c8ec820f00a6015c08281211d1d2c2e1448ef3015609bc30086051616516477a875f286a3b7c14e866d28763ab4084810d021e014c8dd543b8c020164a12810f0222045c7478eed08fa14cc3c18efaa86b516477a860521763ab4151824b28692c2e1448ef304de180c777876928ba42ec756945b1dea0a8ca1d8b0b021e0be446c894712be205c77d837f10dd2c2e7778ef50cca0a8c77986b90c761da4300946305f22c2c46d88d928c21e1aa31c11104923a3aa30c7b9128e1a5c3758449093e14baa1dcef5054650eaa2dc6010c06516aa2ec2891de63bbc3b4826f0c021814a2e8ead02120484a2fc2572879517676f8eef022a509aa2dc6cf0cfe1d5aa2cc6010c061b3c3398756a89318046c084f51af9356e3008afd15fe512427e8707160134362e485c706160e82069c6010c0a34340698d5aa8af))) (q (ReplayFast.packedGroup 6 0xd8c4378eaf1d3608bc756420d9d7610047648d1705320834a2d8eae9a2f180c3028dc51d8a345a764c5c90b8e0e7a6dcc6b90dd5345e6dc8d190786345a6dcc3c7079a36e2751cea30b92171c764839e9dbb13348a84ec99d46033c764820d28b60a6c14f8f069d933b2440b86031dba0de44374edd9d46001411685c90b8e0e7419a8ed91dd208f4117823b1d663c1a76cc605278d3b3e59b81af185d3b2675180051d363a9c762c5c90b8e3e72761cd191b7e06bc5cf4ea3902e001430186051d460ff47c1836310de3a6c78c822f1df53afe773822f1e093a8e2048ea29d6b018c1134ea39d4600141bc8ea69d670894111867900c63a82753c22d1df608bc11d8f191d523a9603182229d4717242e394391d370a1c74d4e9f8cf2089a74dcf5d06823e1274cce99051a5164a2d8e949d331804301946123023a5674a8edf047a3c3274ac237045e3bba6f5cedf053a3bd26c0c4490a59356e8ca94668f2318143c8420d9ab60a841064d5b9d8a0a7c7b148f791ee23ec65f81af167923ee0d481a317bd23de3028c35117334bc0dd8b5a8f2306c43c8881b838206f45794791836218142aacc3f03922b320d8c1b1034e06d457145058352343a19ec2b121750c2602b945c841b0a3c151829d1d7642ec78341d18cfe089a084c8b501a3236417c400b837e34ba002d44311ee0014005831b04de00d40f088b323a2469445a88d901a21804301860505120744147820d021e044428281091d8a1d4c3bd8ec8841b09bc002800b063623dc01a81e11166474445a88d928864694068828903a20a3c039820d28b65164a2f420d84de0014005831b11ee00d40f088b511b222e447d8f53080e0bfc3ac8f871ea60c6ca1d41df8c0621c20e8c60302320bd417c83ff0eb20cf44388f8681a301cc0e5826f051a03440e881df041a518412b87910612044476089491d5d0c2636194610c02180c17a82f90eb21d343318309129215523c8d46100e609bc30085830aea206c17a82f90eb21e4405f812309123514722941f1b0135162038f468f23356c3c8481b8c021814087811d02120b043c887590eea0bdc7b084011e8d1e463028601014e041402986c30c061d34331820f1e160ed625e93e8841b3c4c02b820f0c1e09720efc6010c0a077c0538069020a043408782bf05760bd47a984011ec5077e0ef91531d89077e30086030d8619fc3a687590eea0be4088811d1d7d074630086031e3a3ccca308f2d12923bfc8c082bd057e3c84759840102220bd2068c0730c02181414781d1014e043403481df0522034479941df9e260346a30945e8017001447b944306361804302800b051a034414781d1014e034c0868e9500d20a4474841d1851e180430181d12302077c75982911d5d077e14a829b1dfd074679982951d89034613780d11e663d4c75280d31d8a02840e8810f080e0bd4a1588db0c16518a0e8c26f01a63b148f78f13007e07447ba864103c6077c45941d180c6093404a847d1eda045c6ad40d38c0218140e840d18c021814a3080d31e5a3a8406881d11d810346a3091ef1e1a034446b81dfa34a454a069c64103c622cc45a91a511b2034c74a8e9903be454c74541df8c02180c10687590eda1d4c0ef84bd02464fa2106c6010c0a0bdc17c8401021e3a6c160810881a719040f188b511b2180430280d1041a034c0e8c0a71db1034e32081e3116a23640e880d305ed083630084bd0eea049c29841d18c82078c45a88d91d4e0be4069c76d1e523afc8f78f0a81a31b0c300860323020afc33f874d0eb21dd417b8ea705f1002e144800511ee09bc18d86010156083445988b9117a22d48e8861511f622144a188d901a60a3c6f5800b1d4a3dfc4728ec505360a7c7898f6301a24dc43ac87690ed63dd47b6847d024e14ca068c6030c0a0ffca34400b851e02ac30086030c0a1d4ca2d875900163a4414d8e8b0212043c20382fe80170a3c36786010c061d5c33187530eb2516ca2c831b11ca002c7578f111e1a0a7c32386970d2a3c1c2d0838d1e0203440e883071d96184c3c886eb1e2e127c43a8f191e121dec2508f0a81a30a7c14786010c0618141a487df07fa0ffc17f83b5076e034406a81170bda206c6a1893f1a89002e147831b05360a647618ebb1d82191c1c686971d6a112474f821100160c1274fc6030c0a0d241fe83ff06fe0bfc087809891cb180430288e49bd70a3c30086051ea63a64a2d8f0505363ae4472c05f021908360f18edd0c8e3d3a069c26f01a6043c17a82f9080e0832069c26f0636180406982f70eb2083476e88b323a20cf47528f7f0ed21dac7ba8f6d08fa14ca19ec7590c02180c367875322f61d3415c86630ce60c243b48ec328ca3c42184cf0d28ca3b02106c7590c02180c7a78f530ed21b3c3a686731e95034e137831b0c02180c30283ff080a034c2038f4f1ea63d0432386cf28b61d5c1fe81e31e0a198c1a488b323a20832069c405080e3d4c15b8f40800b23dc137831b0c0218147678005051202ac1848deb067a239417b80d30212041415a805f1d36100474c40d3800a098c06948e58ebe3a7c751433d821e0cf417c875f1d45034e13788f706363b3c0028289061237ac069833d1d3e239417b84071e493b760e581e503c2078c36c80390c82191c76e4f259e9e3ae43239467232a078a753c4071d72) (q (ReplayFast.packedGroup 6 0x3dfe3cd862b0c4a1d443ce88629ef317f48f24f75868a4e6a7b6c80b24413dae1888fda9bb713a427384451bb53da63f387e323263e3c42f497b8a7625ea7b3c4f708721342270c5d7016302c42704f638fb6493c43c491b891a246a7b0c1850c0a202c2f985d6951f13ac2964a6fa18e09cc87b4a69951e29a43d58a6e951f1ec43d68a8e91eb1ecc47a854a9ebf26d448a88209eab1b7c8974f4ba23e1d7c8904aa78e9e13aa530c5d5107d29765308aa70e522972530c7270e4629827a3c5dd276d25567ca8955207e08ec7d54eeb9dd606bc0d489d487230e442eb4f2586a6102a541c80b107d056628d815894ff2a0c278850114fd2a0e54184f714f90566208841502b1247e48f89509e3b148c20a8413267d3c664f881bb14493bae4ff81a314613b8e1eb840a81cf039c24d84e49d2b507438886c510b520a62c986069047208c2d788289d2302bc36794289d1716943ef816124ee2c164c988ed06ad171e2e38f1d04fa3b8a2e3c2731e490d4e05583d726dd034e0698eeb0b09034e2c280051d163a4474a8f1908120d4c2e485c71de6034ca3082cb16093c667458f189e8700740614f419a263c5e5c881a318dd3a2e745800506a718141a98f1716a63cf60dd8d129e2f06a40d18b9086a718141a94f05835e2cd2745c58506f23bcc11680051e0a3c5c747867904523a2c009801d018d3c5e116803f1dbd3c16779822d0b0a00142c185751e0a00fc09380631a2e08a430c86230cfe025c24084c10e2a1c64435878a9e0b08b47478679045201a4094877f12cd3a2e33c864f12ce130474547bb809619643dd4eff9dfe2c5c0d58bde9dff06bc0d98ab89ddb34ac69784f11a513b9e7828eec8e671ce439986369beb2ab40df8b309a8b06a40d7900a91ef18ac13645858b0a23da582c39f0f2302ac9b745bb83b2075c1d0458587fe00142e485c70c0616ec78b887110de3bfc42087030b0a012419a80cb01560e822c2c6030b0a0ffc78b887110de171c2dd8eff10821c0c37e8575000a1e443c092b1160a10bc3b9877d0eb208b418d84071a8a3d547a58ee71e863d4c31e86651be93bfe30183ff1e2e21bc002834110623bcc77f4f3380b250926fac453007a37d24a4c1cd12913b7e03180908b0b16141ff8edf1e5b0c2c1c44edf8b92171c3018605073a0e841b18ede9e0b09f47a3458587fe00142c185850c063c1400c801b007e01240238e9116de3ca4438886f1de61bc43b9877d10621bf43429349068d3ca677d827d1eb93c4e09380c29e0b3c1478b83ff0c0621c44378f291e5a3bce789828104fa3bca796c0050e06101c773827122ea3c7278cc0051e313c160028b6f07fe17242e385c50c0616ec78b887110de3ca474a877d0f06210419c87c7074202ac74894151e093ca619a833f06823ca278ccf19045e08d411b8efb1d523b647bd4f29800a171c2dd8841068e1bf40ff4f2584e23b9a790c01901953c5e2038f5c9e273d3c13f8ee69e2301249c74f0d84961e1a785c6551e1301240ff4f07899a3012782c4c501953c060dc81c116c93bfe3029145185a06d46374ef586c63bbe33c82249dd3223c4664ed98caa3b6276fc2af07f93b661298ecb808607fa68bc24d1a2d3b2603d8ec5912222ea761c6230e293b0644b80dc9d7f06b46164ea1899a2c92106c5c90b8e456a002c20d0b92171c9b680049d1f3a3c750823b1ddd3a3e11e8e8e9d6719e474d4eaf83762daa756c67f04513a9e6a68ea38346306a74dc77d12cd343623e8094800b08341318d0d000a08b41c442218c4e08840174e998cf208a2745c5830aea19e43bf84830d613a1e031805f058d37ae4598dc3a34a47ca68bc6791303018c11448e58d7a097a2fbc1a91a3108362e485c7041a0cd414283a0899f06bc5a443b783762f92106c0051d323a2c75f820d06f20edc1178deb080e181476143b7800a08341bc8e8b1d2a1a1c7488ebf1d3218042fb86030c0a3a1c7898d171d8a3e0c13388e51d5e101c6df8dc51a322e7c6de8dc30b3a1f6c0ae84cf264908360028e8b1d7e083413786030c0a26041178e9b07fa3c1c20083b69d3700147458981045e3afc106826f07fe3a6c1db4d1785460a5c7578ec91dfd0ede18d85c90b8e0e741db8339066e23e478b8ecb2332192c01c81e8930300147458e911d7e3a642e485c71bd63b7c4c08e9b1dd20e7c13388e51db23ab24c0c6030c0a0ff468b89809d3710247534e8b845a3a2c11282230cf2018c74d8eef1d1f09047474e9b845a08f411d8eb29d170d8c762433d8cfe0892106cea3000a0834745833d1d823a6c0698e909d9302bc4724ec1867a0014751820d1d163abc1178e9b1d590cf60028ea3041a3a2c2e485c7067a3abc1178ead1d730cd41ce433d841a00147518e8b0b92171c1ce839f015e239419a8e90841b08347518eb91d823bd419e4ec19d463ae4002822d06f20cf474d8ebf1d7701a4111433d800a17242e3839d073e099c19a833d11ca3a4274dc3350b92171c2048e9b07413a2e1168ebb1d163b0433c837904493a2e11682411d160de47524ebb845a01a41bc8222841b083477a8ebb1d91345e20082991a2d3aee1068817000a180c75d4ef5902e00143018f831d77099c19e88e510de3a6c748ce91045e08d47474e919d2208ec76f420d9d4608347c186050c060ff47518817000a) (ReplayFast.packedGroup 6 0x55262498abeaa8f0264359895481ff43ec40f912681f303e407f421f843e0b2aaa2c90512c925863d189608a33124c28c9318aa871804a0d92138c6e45c49095541888625e2a9fc43d2a0d54f634e8484aa771ec4a9d4139862604e2a9dd2670d3626543f8551f8a1a547aa9cc4fd1c4154de0d48a22aa6b110c2c75533a72a1ab2a3fc5dd28fd48e62ce85db0f6248e2a98c507284d54be97f8606aa5b1a1c3b752778d1e49da52ac80510ca2952a95c13f0a9554a600c802b02a1549e8a080caa5a317cc293808f1fa610843de84850d424b4435355259faa157c2d391aa9ed3105c94f485d9ed22172a91c37b04ae1fb43c355218856157a70fc50d0a0e387aa8fc4f71c5d547632c91f4aa3702fc97855199202231aa8bc7810251457e1f4915ea4f31f6c93c551584c60b0aa89c6a910e154463de9304aa1f08d4184550d8ec6213aa85c1d903ae0e62a84d3dd23e949163e39244a4c721944029262aa0f03cc39f8978a4731a3c91c87f0a83318042499419283645c42eb950598ca07d2a81c2c92a0301a411454f591f653d292ec16307924972a7ad4f5035a2cf2a7fc6590cae3f2aa7ec7ad250153ee0238152a9eb06bc0d194f4a64b16943ef9324a9f307ac81954f790860d0c7e954f5835a32fa552c51d154953ce3f483ed1f1e4c72a78c1a9196d53be3118712a9db1f7c9c048bfa4d622fc91f54eb875e1b7c88354e78c5e1c4a8ebc3af29cd23d62f288f480d701ac8eb54e9935e254c90b539b80be00ba984c5a126114e4625c842e8f931f24214c4290abd25f64be939b27222c02390c5970e41539e36f8822820701a4081530d89de4c32a72cfbb07ed48fe2f2923ea9c715f42eb54e18842169c6d88085090506b60d681b5034e2d1aa6fc1f50bad1b5631b86f3092a09ac36a54dd83961caca6dc901117953662ef93818b3a4e028fdc55923f63f52a6bc52b0f19535636e8cf8a99f098c81a5183a306175a9cfd4cf273e3802953c7eb254d534e1429474a9a31fa41f6931ca99f0c6c9cf87b11ce153363e287bf0c6d532e1098256a9931cfc27354c7851a1b5c25354c58d1e1fc28c1c81123060e7c73bc6d30939381e346887e9bf339dc6fc8e06a98707ac1c454c1820a0b0a6d8c4131b6112a641085b509514b9e48e891525cd0fde3f483f710c523d60a188f4a97f09c483154bd8c9e1aaa342cd5d059e2dba223c4470d0952ee23486b0a97314848ac409b89e6035c0c8809b27514a862d392a0a96f1fc44c2876ea647186499154b58c3e18c43e64e779bf21ec473b54b38c2208a2a46c61f0c4e1ab2553c6192919103e31384130c5a1054553405b80b6103aa58c6210c521ab2925c597249552b605394ac9c37386c1e48dd4a95f48b494054ad80be040a980c051260152ae1038e8aa9530cfc0268200a94f11f435954a5809a51e2a51c0a7020552863f587e5228d527e111822500da1842a4ed10704fa41eaa4dc80b07420e741a98409107d5266436840aa92f11044bd53a78c3a4e9aa4ac27d20f946162389184a92704cc1ce523f8b2e48faa48c6590d8e1c42a47c03d0c9a107448588bb03960ebc0f3548d8c461c42a45c81f2261522630d862b0f995206a40914ca343017c0484e378fb61ff471b4f5f8ffa3d7a1f0c3e12341521e1458716a90b186c31587caa8d7012c8fa4371a90251aa1b7c37106de163a7afcf5f24d515d62ba85d6a907195c32c855ea90318743158710a8ff12342788729280a213aa3ec441091151ee2789366a8f3196c101534190d24d02a3bc0ed025138de71b87f2a8eb02ac063547384ce0e7aa38c6e5075e208aa37c1ab161151b632f8200a70b1f6c9c2546b8cae1f2a826d0b904fa4132a34c73f01e6139aa32c601087a25eaa31c8690815517e13182c481ff03fc017545b8ba61392a2cc91d094951261ed9156a44f480c9135343882e15149a154438e3a40a294cc7a1253150ee43483d28deb1bd431b5431a1f6432413d9126a8570f6c45754298dca129aa13c4f11c5d50963fe893ea83f19649cb53ff887a039a9f6c65f0f994f6e1cc835d0589460e301881123060e7a6fcc7ab0f5a37e29ebd3210f9a0c541ce4f918c363e4258fc501163d4f1e3d8854a884b21042d38424a7531c9c9f1539b92fa0b9c5b7539185de0ba45b753178b5e4c5a9c7c7ad0dba208a91dc5a50fed38de91d88209bc338dc3d687ab1bc138de6f387b11c6d3df67b787631ef94dfe9a484f119954dc69ed869327ad4dbe05a80bb005d4d26277850119c9283e51781b5141d15560d88554a67f01c4222852ca5eb186c31186b0a573101c87652b1888201c2937c4890906194c8fa523780be00fc04a47f98b2e48da040ca21143e00ba03fc07f000202023f8c7f10ace1fe2927c7db244b1c8c8f7c84f244a4f8a8f6c3ef1255479629092b8a3671fa43f18318a30305b41fa819ea28b14ac81345b38bfa35ac49e85b3257944862e9819896eb1a3c3468b748387070c0e38ae2a23f08dca1350298fb640a2058c5bf016123ee0d388fa844307541104c759c8a31d2863c4fd283d26ce3f089b2a177059c0cc503f847650c2805c3f327d93eae228939090ff169493b440f881e21fa414c5db105126363fe898c9f3b19cc9d44f878cfe4dfa7c2c0ab27fd3e0e0b692f483cb0fac93741cb839607924abc2b312ad))))) (q (q (q (ReplayFast.packedGroup 6 0x52cab03c66b0d2e513c8c6560592821cb2a28c2390cd6116401b86452b0a2524370945091fb00ec47e421180ae19ac11c8210ac0717bc50e560180c20242a29c2330cd60164a2946958cd61a52affc045265957f6315871891ef0f640c2880b073e23dc4b955fb8e0a2a0aafcc71d109d1076326841d265f4cbc0e54a1d80a228729e9c86b27a54b960db8bba9f073e0c2ea92e4ab9f4aa42c75429887213ec26b53a3891a50a22d6d5cf1051134e2ce84f70b5a134c4918929129626e430385af257916b62ce87db0b6a16b449f5269a40649a29c1c59d259f1eac3ed93829ee71d7c3b48f729ecf17b41d993a29c2b504c394894b124635ac9678f66995f17cc3878a82979f2f3c70a8caeabef29b453255d3a43a0fcc408858d2ba6067270ac1bb1c2954ae2f3952aabeb007406255f38be2175aaf8c3c528fd1276366849ca9c302f42938843026255c405b94e1249116262c48482abdf12e499455ed89be1d4aa99c6552a65559631f9564ab5f061440883f3073d0a9e33686bf054e56ba4acd1d1234a463430789588d2b083ca278694a17b1f6c4274fb3a17a11647d9454d878a1ca43ed854cabd7193c38855e98bde108426255e7a21642e41539094abcb0fec08088630ba21754275858b0341547e3ed8f3caa1b17943d592348f3b547c89f879d0bad53be07a82b51821521603482b104453cf63d8924a96a72d4c79e8c2c9d0b35aca864e7581520312721c1d903ae0e8a4bec97d171a390c6b882eb15f1390e17182e5163138d630c94ee9bcb521495a4de19bc2390c71a87b31bc938160ea81d7058d37e66fc8e851c0a1ecc73a55e3a73a417413a9044abc306dc584548ba91644d2aefc4bd0191577668d81a3174951ce01781f528e54d6e37e935aabb717cc3879154abb3092c74c55d7853a1cb28dfc9231ad631242b58848964f17b41d991be95c30f8c2054ac195822c9c57052d98ffa4b62aeac1852ba94ace9598636abab0fbc8ae55d389c2218aae8c06f044d573eab6894aab9b02ac8cd55cb8dfe18daae4c2f711b64764a3355c787ae09b26b2cd6512b15716a41855f1faa13042d392f0ab8721641608752ab830ac433c91e6ab7f194c21953ab8942115420d50d58d66194409a83390f2e1ab49ca85a70fa1414613787148ebb1d742668512a09f15ec1b481eea02f240439650158cf207be0f7822900da163a801c3d727a13fee23b93aa9ab7356c0f34b07822e13345834effa3960ff2578c66d045e3cca40dc0a903310c9e71184fb1c5906c63d594d88017002c0d88efe80170c9c40d800b15e10c9e2aa8c348647007400a8094863f0c7c191901506560c7480b431f9ff60c7c8308327209d0c7e18f832d20a13fee7fd8ffd0642400a80ac323202a0c948114323865e0ca419190d4ab7b1d7c6dc414980760522addc75d1b7156e63c9879b068d56de1b58d16ab6b11fc04c559b806e566c03d55b3814247cc06e889b11a156c646388d32b5f083c004825eab5b17540d053ab8ca61ac2912c3e32755414e1f3889c8fbb017c3ee501983020662484c4f3244906f64848ac3037a2f7a484c1bf03822ae20a4c1491212107a802d5ad2032401418f9052a0330ca418e9018ab5b418c812832321ad56ae7e4845921e556a621f8486ab4f197497855a58ca21f3224cc49909d5568e00f8025020d56863b18769226d493e279924eab3f2a9c4b3559d8bb617742f08cd6ab373b140e555998fb63d1aacbc687199b167466655958f5a1f7ca6c54778a4251daac9d1e30402195424354b78d1e52da6cbc7ad29b11a1634282d505c2365a457c3f3030a22bc8ab858d1d220682ac8c59d0d1a485c45b87eeab1f26acac6c9450e41562e02195898caa0802ac3c0a51acd055e2a0853b02ad448e3b2876322451d9e31d866b08b61d9c34b55858c7e2524ac1c41b120a23028c1c3f3030a20443019182a67b138499e5581830a20447ec8e91073d55fe545940b02d60682abec0ef248d55b64918d6b2ad955ee36486c5073d55e61a0946caaef016414d820eaaeb018c1228096aae71ccc3c2557182620542ab7c7df24b94c2e9858384aadb135c26a856b259d55ae2c58198aad31cfcaa955678796081c84c4d1d9926378c0d48d1caacb116420d554b8da609b29a6d34d07094ea627993a8838706e40e140b18ba602c24d8c3e513614e4e2c99392a923164caa553058fca4c12258c4b1292148de0909236a177060485d52af8bfa4aba226c5a30899462e015918a90a313bc4284ddd82ce377222ec4ef08b925cea858972aa871e2c25b87848e63124c40585bb0e06146c398892d10821974aa1556387e24c723e9c65f0fa552967ba94a5108110a623c8429040554e63fe88269b4f202c6d3551f8a8214fc18c54e38e96554a9e3d3c72a3e38929e3c50d2a7126c643489b0a37f1b7c4134731902a1cc430084930a36538c8df49378b3a4f1a10fc3e9043e24daab0c27d20e1557e32d81eb0e294ffe29093feaab31a8caac555d8092534aaadc3cf24d5556634e8636a68b14f49a24e2189fe3882aabc68d0edd555638185250989554e07995518a3a553e24984e6aa9b1c3c42053c78bb64f1a484c8a31211552e2ed854685db16ec1cf931d1f764d1a173c2e705da2dba921c6012485506e2158558925b1804249851b283624b437f86f32425) (q (ReplayFast.packedGroup 6 0x22e2503c61d251d27de14b8e8c93eb0f640788ed293db0f1496c49cd90ca4d7249dc74b2bc91136402886510bd008e7758022805b14ac3584023804627fc51889f5004627fc5188a89089a28a4546813f003600b40a989f70c5a189c1ec9053153e233c53881b7139a4a745038a5a889b008c51889ff151228244fb85fb153627b4546813f0f5648f449d836d037229e42d284110826233c9068a710af6056c3ef9287089a05dc34392e3150127b60118a3113fe27b44fac1b914f127b65348a88938f1eac81444d7924e26dc93240239512008c62443459f960d142ac41b182a2157a011c3d90822233c906857b13ea0f6476981b1119e27b40148023020e006c01180930c4e187c9a6808d04521ac44e38955066a4f440ff41b1919e29a49a683d9081627b4011801b07b20dfc04b861f0c4e1ac476980cf14d2135c4678185278a08ac9078a5d10d206c405f81ff12aa284c0dd89dc836328242ce89f714fe06c454287db1296253cab689450e521fdc525869314ad2976316862710da1d4498e44d7830a4f144fb84150a7a3d8482993c12b3a21ac52e84d694d348342bd88cf07b210444fac02d145252d47ec49ed94120f644f687a1150e48342bd89f529da495a4fac3d91da648342bd952f119e061420884130c4e187c534837f0d5a14ac4fa552f8822104c2408125090d29a6318802d06324f3c53452579452169c7ec4a87a4ae2a1c0dd9257a4ae26fa4f6c9ed1452169ca978fd8ab1f06fc4df552f8b4e0f64208802d119e52d6a5a94ed882215747e58337248152d6a5a83430ab152d68d392409fb3104400d802d02a252d42ae49ed941227dc4f688cf29da176c0dd8fd91442270c3ef84ff270153b60dd8a2c9fb348342bd83d91da6233c20884130bb606ec51087df270213b44fa49ed87b2104420989d513da4834769857b037e26fc29389f58242120a4f6c9d50bc227dc4fa84f11412233ca7689ec945317c45144f198e520f144274c499e3256040e08f1889af28242ce84d714fe54ba53ecc491fb1135e4fb8a7f27c6135c21c8a7ca80b4b7c624c58d24392a264ec8a89148d159e27885dd0ace15ac30392ff189149d6039868724e946fe2ee848d280a46fc424894b0ace181aa03c5dd091a1ff4a035383837627624f2c1bb13c9282651b8a9703762822998c545203d2aa69988398952317c4208801b005a15649c18fca950f07144e14a73837e2b020d8caa914e62a7c5438a910fbe13c40d85047a15e09f4823558b84a252a2542d36710522a12ac0c1c713a94efe9af92ff26194c960b09324a7071f1c0a849a7a17209d48844825904a24544d35345857e041a92bc1bf13a942767758a46951306ec5084a29901618140c2934493ef28a454481bb13ed426e467934ca133094cac550978d9250ca530c5c314c138c640590969b8b38c43938dc4a12f490441f47018be23f2a37ac7010de9421648088d2a013093cabc4db3897203125ccd58f104122560df8ab2909713bc21c85390bc610644258894971f0d049df81fe970f3e6411a903886a30d4494e8b8693c34de413688f78c560c621a8d63316de0d2414783d9044a27849e08b8f05b20d44434961b1b510d4610382d921120a3c0c2920d1da623dc0719379060204d41a8909b2406207c4db9097260655ec6d9826d0ee6421414b9098972b1f7c5c9c68f24ad2e3e1ec8b8f079658344f0cb6f07b20d24b19828f044a081c4f0909d0796402c5cc49e187b227841e58b99171f483cac08ed293c358cc1ec89e114ca2dbc1a4828f044a081c84482d9172621a45ca838717222e64b0a9383166a2e3c0c5814f20115836b068daeac670f64a85562f83ae075407783e30585495e27e8ccc91ef58541a48909172e4a740c2962f24ae21c41ec819d06fe038c47b5257830a4a744058b6f24ae48341ec85812a1606741ce839f044a038caa5826d11ee3d8430d86230d5a0cd47268954ac5f24249e09256ac4317cc9215615972e585443593c0ac2b58545c88b8d03722422b0ad621121331dcb0a8b972c5e2e34484962d2c630f2c62fd29d18bd242694e880b119e061490683d91da6318c2c0839f019e03c407187e12a9631ac4848f6118d158beb0c8c6eac531c8c8df45ad89fa1c8c2d65615ac522e5c6378c71166a369cb0a5629ac5231caa3fc3cb28fd58a6b14962d919e318ab15c1990ba63f5ab14c7df18de31dc634929d18be0f2ca3f8c6b01e23b4c59a83d92c294b164dc89292619268e4d189a90121499621c84f90e4649949625627827a179c79e551f828a179ca8f4dad8ba613125cbcb971b595896080929aac471eb40bf5143808e450c0a94f79827e3de2428c7e1079621428cbd19708f14fae2a093eaac4307045c6561f88fa14d29abc5f326ad0f761ee8eb4ac3b05844c453a78c0a0f640c285d7073e02cc1364d69900e35a49d3556583760714568513b814e44ea782c0372ac92d4e7828b52ac3706ec638503b847a40ea19ec2bd067958660e38b34ac2f0d8c19e5615838e2e32b09d31301953c160d48f04ac23067c0ce858d0baa4eba112c2251d76088c313801312b9147e28f9318926f050c49b560f996a4ddc41d560d837631da490c5f1100a24828c6c64f0ee21c4a152c2a500b2463406c889b1189582e25c9184a36b012c8da56098ca64bc2a59c58f06d6) (ReplayFast.packedGroup 6 0x15042198efd03aa018c9b742df8db209bc01c81bd1e56190419781e905be3c8c3db8efd086706f4795866b0466057c02288bd128622cc8e8853b2aee3ac46c98433089211cc1dd876d1e4d364e31085748f6f057c02282491dbe057a1ddc641046619ac34b42df8db209bc01c81bd1e56190419781e91176242c45991d102be1edc324844905be08b41248efd0cd655dc758803f25c10b7e24f83ba837b0b7c0de8ecc87770c8c9f342df8776057c12a85cf0b02010404891a100c63bf40cc822f289506f61dd815f04aa0b7c0de8f2685bf0eec16f815f0a76505479182550db2076c2e5853f0afa13b41468d931d62139408b8ac10a8a3cd47ce87cb1e621c143b28ea09b27057c01f83bb1b1f09548d04d858a76150402081528777057c29d8541007e049c7938f1b080e0eec0a98ecc87770b7c0af853b282a3c8c326803d0db209bc29f8329031607a41dd88bb102e242c29b87cb1e6914de2a287b70c92140467742df8db2076c327828c837b11f404c415f9d2600d436c826f04761f4445988bd116a47444a188d905be3c9c08e815f1e621d9428b82f91dfa0a3c1508f1f1dea3cac320845b1da9057e74982df1e4e047401a823b0fa222d446c88bd128622ec49788910db209bc7448537037a3cac3b6845b02be19a617f83f7838e01fa0dece9305be3c9c08e803504761f4445d88910a7619cc0de933903aa006477e805700f6112422a95bf1e4506f674982df1e4e047401a823b0fa222d446c88bb12161b64137853b0a8215f42b98f2f260a1dac79182ff0ca6012c1ff843324de02fc0a981bc85bf3a4c16f844927223cac1fb87790db2076c1468f2b0ce652f2333c4df024614ca1fbce9305be4e447958449006a08ec3e888b323a23cc428b86691dfa044412586791d62199c1fb875f1e5d0b7e749823b006a1f4445d88912a223ac445991d102460b7c795950f2a960fdc423c77927d10fde79584ed1d2600d411d87d1116647442e6853b1e62145c77e8f39049619e403495d9044e1e0c6c2836307ee361c6c98d8f0bb63c7c4238cccaa971d649f48f310a2e1d7c77e8f391e5e092c759550f8db209bca8742df847600d43e888bb1122544475888bd128622cc8e886411daa3cc49a28efd00ae19ac4a4807b05be1a5aa97c11900f5543e24f84b914063c8a493c24b20d91a668368f308cd300d411d87d1116a236445991d10db209bc28b8efd049619e43338f2f0ebe0be414782a323ce3ac2333c64f0efe1aba28bc29d2a1d057e08e823b006a19043b6845b2a221a5c34c851500f601fc28b86650cd2199c2d2848d02be243c49384d88fa31b64137913d03c2192c320831b1e6a1f4479553a38ce64ce29c8c53b27213b1622c93a2837b3a4c7668175037a070c59e47d18a7e14ec76246d98db23cac11e8f1b04fa14ec5b7808d080e2e3236ccf1b04fa3ce429f853b2a5e3bf41178b6f04aa02347498b8d006a100478f954b1e620a74a8788c1116a078489e86d9063618e43e88f34aa971ddc8d4552f9e3609f42e785cd04962dbc11d8e931a2e0d8c1cf53398a7e14f43279338aa57023c06453918892116422d8f2327223c9aa88c055022201eaa76c04702ad4e6e14d8a288aeb00fc29e8541014e4e6a289c5730ae90e6e20d839b0a2552d63369467295b54643965477899a519c462889b01b923261d588c8a837186430d874e9c93143c2888e48a46716549194ec58ca21f4203ec03503c23b1403e439388924cb21c8c39307214f6e0e18bdf162e06dc65f41c3838606f45a381c915554cde2298a0294b7061499b4a199ad64b1a4f2ca5b13ca28621ddc3bb03d14d16053812309be01a49a2504f8b1a413a9d5c2ab2b652c1e1518b06a74700dcac241598be60562501c03d140527de13989f694d317a4534535d87ce58429a1c86b1dc5107601e841ca60b19149d552e5810a51da20fc64d083d3c0613a8f00a5c70af4b0b518d8d86463296cc1232bdd4a3e09094aca50f1664a9548fd84aa56d2324c64911f9499602195749deb092c77a51cf8f265692804c813239d103e20780228163172c0584f118086402273bc28b1e2102ce0598e769e3b02ccaa542db9e3a008a168c2db05a22e32702c2b123ce188ca1942ed90220bb210fce05043d1cc62cc9342884b17c4212415982b21cc292bc3e927b516ce3ed85b2885317bc214521f8b4a487a91ec5f32aa940c60479030a39f1f94a88441f807a107a1eec679049a0f7468b51cd807e4c7a88ac81326093c4e01f80ab1e25280e3268a030395427e026833f03f52c3602587bb09822c34996506d857e4452465c6bf052e232c12e503d8c8e44f2780c29501422392574cae9038a06dc67e4a7f94fe2ca460b81b719f129fe53f8ac5037e2d2253fc1c514fd2ba659681bb15d12ece52e8aae96232ecc56acb1115aa2ad25d9cbb325ca326a5d9cbb315ab07140dd8ad48847109c21185f49d1b17bca0d4b21964208bc11b906c9643427c11e903c956318142eb858103352a362558ac3182e142c5fb4a8983ae005401480af12b92a1e0db81bb16412a160df8ab09503191ca174a7f965206ec5724a6989ea4e8a525ca4b14bb473c52bc1b7038a315a525d1cd155d28a6117811505ea236c8cc91d9227a1824abb4a099a8e35343d58d4a917353d445c8c351662071c61f48b99e02))) (q (ReplayFast.packedGroup 6 0x51e423c883aacf739dc1bf87d8acf310f458656538346315a989c23703d30a6c44481e895db2c3424246f190d6594c37893132cf22bb29f9c013003a032a850c0570cd64fca576cb6f2cf608f411d822f1fba2bb4850567ba0ee090411b8fa520862bb6093806308162bb43c5531390d6594c378808d2cd20dfc052931322d64014b2d8318acf321ac3fa904cacef09c480756758ffe095a85ad0b505463fa2b33c3a10ba6599c0fa567390160e82b38c4152ccd1bc691986f0acdf597416255e391362372a5fc609273b182c39652f584e6411a903c271215d1bc63fa886b0de241368268273297d1bc6b29939d0e064bd437887711716138c4359207011a1a7cb348f210c6d138e209841509c6008a9cec7f52ca621ac8258b8b011a4d0e2f88a82a5eb1fd4b29877f24664bd48258b8b97162d4a825d5e3273a09cc140904aa5eb21ac3bf8523004614a4903808d0d3e17c441f8f2124f948ce1288f0a8feb59bc435923306fe1fd4b3887890f0a14ac97a9342ace321ac77187f5268d59be919965310d62a0c2f8934cacdb0c3c55056598e721a743c5534381564d0c13655f981565962adcd6690c6d48ce4358f248f3f202c18887bf2b721e7a425c0ab2b8d1fd64b7886b27821fd49fd964a8feb1c144358a830be209a49e0883b03ae594c919909d10960a1409387f4909759aca66934c8feb21ac38293c1150617c404692332caa42742fe82691b4e20ec3d081d72ca61664afc868702fa4d343ed87f50f7e53344ca95592cd61a6c291884aabf31e147c38954a46721ac20583bd0e0a2a0c2f885d9278220ec3d0923302f94a1e0dd81af185548ce22887db0fe64e044c984ed1ad657e43c4484b909630345fb8beb0bc648ca425d2872776593c6728cd91096333a943d2871a8f068c6a3566b8f1219cc3c656698be2201c3de883ca06f40dc1399038a10709f41389082accf104cb268022accb3cd401280150be2419c8e485a72659598e8b595c4acc33ff40ee8d88acbf022c244565d8e7e008c3994f21804e3c82b2dc025002e032ab2cc03f0195595e14d9082acab315c5be81a31a2138269378e08aca70f54b2855f38a7657cab28c86b0815593e5a28c3d035e33ba7a0cb631a8e068c6064b63837606a45b14b5396a63d029fdd3fb0352591aaeed5dd190d593629184e4ac9730746a781a319fd59260d18c1cac8f06bc5a75645836e2cbab21d3fd1a49590607a895cabbf048caef563f8b3a181a8e4c5f10abd465e8cb8fcaa3131b0c3b891c8826f005c09b9188ac7b009400b80c28cbf197c8e0430d8c320c32b1dc7df2b211f9e1ed86ad23621f9c98e56398caa1ab23a3c7470fce558ab1bcf8320da067ab1ac185073d4f261cc93c9073d55362f9954c8a231444580850715f5144628885091afd58ce18d80a50131588e188879e8a9705142a5561b98ae06d4626561790d21e243c687351ff5585636e9622a2df141c8b756118fb616749c085af8b5e40829c6c3c32719583617482e11abd57be1368f1d0312175aaf2cc19037233ea99ed14103f115fe2bf933cab8705b41fa80fa94b70fcc52d55bf8572017c26f81252b6951b619d946c9b731d6c6dc52c98eb64b22adac0af020d1a0603b8681061156ce320823f227956965a38507169156165a48b370e4e2d0aa78ccb919b2071c5a04ec38c323b0a693d4f11a4d391e72381c1199155d630186010ea555562f7924286cb0d942c7413983ea05bc09c474380461d443a1874ca6cb091c83652c184ea044414a8f0124e74d9417c4fab9c9a3f2241cc59123f616667d584510b26166460c480fa5822d8a406c80d101e3eec41c48f58b3223d2199c7ad066549be939926ea61f4c3c5b2554b8376068c6a4550f8f5a05f25c5c351171550e60dd812ca72307540eb82c49f1f20344078f8f10714ce601e9164a5bb004c96e532b83464c3e0d481a515854b060d48c0ca4e7068c0d48bbaa4df2d5c0dd8d20a4a306dc5794efd9dfa3e9a79cc6dd1c713cde0a2813d17b93cd600a92c09a6706a469941ab83562b8a798c14319793cbe0d78c449e5706a45b54f27837e2b22791c01701293bf677e908e9e3f050c5a34f1b8fda42525dcc65b17713bf611f90389dc342241178237046a415487090991f793b360aa932a9d630dec4b54e9385460be229ec1d70a7e14f47494ea1903e3dda749c6c924e53a2611b81e89bf71b0c32b88310e25364e26f877b2b8536161b182bb1d752bb633f82bd045525d61228eb48fa30a5c92847b7852e3cda36cc90b12ea25a4a1186968d33551434b46498eb2521a219c5cf08650cbe28b829d046a238a0afc5cf065e057c77084338b9a50e2197c5cf0b9a14fc2a0839f07420d6c18c41db84a256220dec5451bf5057e0de8ecd1b0a057a0dec1bd1e5619040af86d90b9e14f42a085810072076c7588199047a045401f87d1116622f48e8894303d23bf40ea824900c600bc9b7832315da11240c78ed51e3e4b8c79841e98cd655da0edc1e902be1b640ed828d097a39320f4c1e9037a057c2be8573090200fc0af812125c107a60af81e91e6a00e429d8045261e11240de8f2b0c82057c11e87d1117a10cc4a18efd1daa092434c42df808a54720f4c2df0db209bc01c81bd1e56190419781e91176242c0af87b71e46192422981271e4d1ede0af86d90a7a) (q (ReplayFast.packedGroup 6 0x3c48e596811bb90b5616a8b7ca79b14a4295852317ee2fac4288c02939b098c4e652b789de4ada9d3c399279a0e7a9cfc2b30ead268e29d89a2a29f568c8a7534f87de040451684e49fb73f6c67a52b3a2e24aca992c0470ab918ce213855c88bf105c22f40e781ce18ca983c729258a4c1a2b3c7290ace57c28e3c53b29fe471a96fc4e500454a0e07783ef2ce2067c8a7816b0aae493e0ea81d70585488e8db8712a3cf008c0725019a03218ca8c1c0eb26dd456eb2e8415269e008a8abc71d28da300a7ddc3ff1f75436e1f78e63a7a20764731509b895e032283cc1b90382305a7ddd29d03853dae94e88b881f7163c30895d0817302e406092a901f53d060c283ef22b53ae644d80d89ce70f141e18b9c9cc703bc1f791ed229e33de0b5936e8e1b1aa4a6b46fb8e1a1bea60ac7bf1ed52736a81945e889b273467b844c939b20444e6493b87f624ec0808e6290c3218460a88629ce30fcc8ab4e6f90c2217c2c695ac9cdb4b7c1f98e638b1a067a1d1c3f3030a0e8a708c581228137de0e095e4834f07040d38a449b9b12bc25d85d69b07286c1464d47a3aa0a3267bc73b0045338e3128ce299eb1d2c0118fba99e7170c0cc4cf189ee2fb2671c62b0ea1335e0789550954b03c455244e18bea1382655c49f1c9930060dc84511801321606a942898ab03a40384c15900a21ca609c3f31da5303e8e88948981b04048b04c01837638ca2fdc5fb0fbe1a3427c921b0872264c992892325052f2e22890db08a238cc0dc8c0c974702f40fa4b638d1e33325a2d22305192b06053812894e71b845cb49f98a4651a2407c5d10ba64db22bfc0132be91146228857f12de33dc5a28cef1582203a2bfc45113f217d45a28cef14e6203c2bf8cf71583233c65587e107b206144fc8bf5038a3b4c56093c501e23214a3f8ce294e7114467a8b4519de33c45398cf3195627e45fa859f18aa4d7a539c8cf101f593c228c45114e6335c60689f917ea203c4678ba31795203e4078a73837627e42288b630de221ac53983d9101606141cf839d18020324055828927aa0312600c45114e62d8c3788ac1180237341be82d71b0530064fc95d501912d8e0dd8b6296f71f84a3f4b6388a229cc4fc8bf51cda4f644b78e7307b206149e28ed3119e27d46e68e6f019e384473183cb249d29ce5b18d4688a327e45fa85f51e8241e42288c0d18262f2c5399183181d29ce53983d9030a18145fa8ed3033627d42c08c01280e305440884e114f9114622881bb1ce111465bd8f4113f217d4228857f037637dcb068e7288a32dec83c89f917ea06ec2f58df71c2239b41d886dd08a12dee83c8f4113f217d45fa8eb921362f2c5bd91838afe30545d1c7e1273e2e8ca3f8c01037e27d45604b7b97960f640c289f9273e06fc769819b158203a4078858106fe088c8c191e716f54e7e0c293c514e5426e0dd8eb88aff21a42bf4eb9a136373460690791c2205847388f4107b206144fc85f51cde06dc769819b158216041bf80f11b06398c8c18e73131223cc75c509b9e8230340c293c527b141e64678f409f1f17442e9839c993316fc2e8883c93f3127c4fc8cef181a3e3cab68da71ce2402c73987fd119e38443f08c991b9a0f2c2ff89b724065874ae54c9987b23262805c86928093e3e7c7900b2135114673784510fbe4e7c0bf500b893e27e4737849f13f23e3c906858107b206147368c0d19de114480594ab10da17cc4058f61073a125483c93a70672576aa55c8cf1c220f640c2819d181a56bc52d8a7d06020ae46e6808d1b061a3ca55500b919e38448058e73011a360c93b899311da58740db8dcd253a2b027c7c49f13f255b264ccc9927b121767c7885cac271c74963560da59639baae5c08d1b0555b66068d4719dd32662949569004658bc53280ef2d0131564a7894529fa49dc64c837f18a9550637995caa65f0b3cb0652ef8f224132890c71d28bd3ae639492c6945713f4ab649f997ea27e451581bb2241155e05b85569caf3ae412b4a2b945627e2516c58b033d28ae0d781bb038a30f45168a2b25dd27ee1ec92ec93f32d1472b8b4513f627e45b181bf25df0f6456092ed817a29928f3cba31802303c3938c150ea6559a890c1c71979436e0dd8b451caf07045ee48af915e56ba66bc96f18292fd666b8bf51cad41e694e93d88aff20440c2860507e64b7c2bf915697eb06ec5fa42bb8576479a1efc3df14c90d168d583448b634bb42d892ee863b41e4882831d21b53cde997841e9e63183c12f4a678e6e550250dc0492b11277e79b8f31167918ce07885232d0203c4b388523224218cc2c5964d0ba2174c2dd46338a4603c4b38912128da1cfc39d81990ba605447eb964d0aee06642e1819f0c665a0c09489df1dfe1bc48fd808c93bf075c0e9940904aa286c43787732732412c4ef4a1b83ae074c50d93992c25286e31981d30c4207643e68a1b063e299ab41c021012e04a2b40c03f025159feb3887ff025155ae39d946c94d7071c4e84a6794ce0704535546d81e2148c27389790ba655aa890c0f1005e37748908c649437074c8028a1aa5eb202c8fb92078b860e82823c7df19991fd629d8a6d2a4d09de82387f504ee481a3fad2f520b11bc637887f50e0a02ec435883b14c24e644058a83074217c4046946c8de321ac37880492cfa4d6c1bf81feacfb) (ReplayFast.packedGroup 6 0x49fc1e585910b421fc45d2920d1da62fac34380f5084226a47c447498a3a124ca82924284d318dcb2e939504d10f461e88c210dca2fe21e8c6df0dc22ff2198c7b326d23092106cb5711c22daa0b8c17103462e44198820d08a230745dd951f18310d7e79e8bba841b0cc40b8817b037227fc60e8bbb13fa306499581a51072306c3788c1707a20f541be8b7d0d1e0b645d2826327a2083405f8df724ae0d7c1b08bf70c321d248d8867d180625ec279852d21e90f463788c1718321f6c5e68163079a0f445d283d704c64f448558301070e0d541169203119626dc42743d1879a058c3ed89b307a226dc4dd8b7d128a22c490d819117d6033c06b90270a42300a41cd2350f5a0f341e793cd179a2e944d282631ad6584c92b43d18fc226cc479925c866353d40b8c1711a42084e467930a82e3084c41c83d1027a3764689817106623b342f88d4b0b4a0df46a58d4f07aa57ec8fb87a111d60c049e88848866305c46a78a47148a04f44358d4b1a9216943ed837d0812344434787f7132a23a4424826327a237dc92b830106ba18648d88331045e423a424cd490c2334441a5c2d91a3505c66a78a47148a04f469287e1101621247ae8ecd1eb24094b3485f125ba05c489f93d3150647dc6a590d71a92451c3d0854f0c2216a49ca90951326440c1a58e849093353c692880b148e291409e886b1a96352442484510be210240db8af3121e098c9b693a7030e187431287bd20ce169c69b86ab0d1a4074703d2dd26dd243e2d28d491a9e1f840b085fd1a360f2c4d987251e7e26dc8728945114e243c3a98e070fee4bcc21b8d370d0e01cc9504dd9919e20e41e883d9101606141ce934d0be2359a6dac80b07b206141ce8d67a41a07b42bd813520cd0f460dc83d11a5d23d647a87250e4636f247ace2f0e52370241cc83911ea348470188cf07b237640528d67030a2c449e282251b6a0f2c7705121a2e253ba733c26303da4f2247ac213107223d46d7cd4d1a9e4b2c6a548f5836e23d45cb8b2d15322a6c85448f5836e23d4597c86d278123d659787fd259623d46d58a95152e2cac22880bf1cb62144728852b0b4e0f6490688cf14ca162c966838690a34a744fa88cf1ba2399c4288e16965f36bc54e8a9f165e42a690681ed19ed23fe13195b490931f6cb1345b189f2168c3f08723087216c241cc213037238f46f184f59c7e4b2c71d40d58e5213d406a91ee8427084c5b2879d983a30643ed81b917be2eec96a856987b2202c0c2839d0be248347c681ed0af642a21e8c8cf0709084e5c8925907a230745dd8c1b042630621e8c26305520f5c1cc830107a234846a68d4f1a4a352c3f087ad24fe4f342b489a511da35ac1ab92c7040a44821e8c26307ae0e6481a820d101e06147a0879d183a306c5dd8c19102620e493f42a983722f7a109c7db0ffa0fa41318399062a0d2414781b9246a1eb41e893cd11fe26948d78d6b10921c74154945f216e084c8a68d46a4330f8c912810124314f362f68878a5ab3cf42285259a4b2233c5b25259983a2f3460d8bbb174a1f842f683cb242226d448a88790f5a306291ac7ad038148b61e581c0a2af42647e44ecd9d9a11420e0c5ed246906e60dc81c0a1b705bca3242198432095a83cc22f20c53eee0f582569e371f1c2f88f6d119221c2739d10b1e363fda6fbc3e904c64f448ae8315228e351c93d4bf58fb64d549169276945715145e548c98e0a4552440c02301e259c4207472b8d1e54ea1d5c20f2a321caa013c02725a907061ff81c1117109a629487030f0d07067dd81c084131ff459341c184d207041d54165841205921d5c2cf174909a692c81c104d10b563918a2a84d309a40d68b6484d30b5413489ff21b654d216ac3ff27b509a66fb8bf50fb60ffc0e093db117241e446789fd13fe4a740c28e73174a09a4405870505aa26dc4a28881248a16643fb86872a4207ac9cc826701764aa40cc81230242548a16ac7db217a3c648ab4269a53a2e944678bcd17ea39cc4ff89fd1bee1f6c42283ff10de306c2f683ab0ffa49ac46493cd136a1eb49ea89151776300ca9c82d50e521b5c0f5910b2cd60a341348756aaa311a43554bf597ea0ffc0e093db11724a74a9ac2dd174954861ff838882cb05941ac4c79829e17bca904bf587fe07049ed88b920f24a744fe89ff183a061446783f314ca204453e94052afe1ddc63c83888bd7179c2f58bf4aa07085cb374f3d8bce051479e54ef937a0e7a475c8eb26751fae24987eb25b546fe27891be971f2e3c0fd4db3809636ca967c66d2bad376e2718dda9b7318ec6dc41c387fe070a155c7610555413e2cb92ce941f1604827476784721d9a0d3c1a7141d24862098920874720441d154ab806a56caa34c8132c45473609091cc9bf71dcc6fd5305806e4c1265ec45119791cd6025960a81631714058472f8e6a1cbc39d80230c6d514e14d95c8a77f166c9df422583aa0892152c0a105493b7632094529ad335a441d42ab85563b72964c1d729dd36c60a18f3c8e67199496446d59b62122210ad1710e661b52072c18703ea039410a82caa853133415694b481ef108407b52c58e524b1478c5407830a574a9ecc30f0f69493e077924f2bed4ade0a78e8c990b1ca464247eb8c021faca9a515b891a4ada490c61f0c62456a406c86512411b6e40686daa7ab)))) (q (q (ReplayFast.packedGroup 6 0x114c881864f0ee245c44bc8ddb00ca596c14486f5062e599a41cd0fb22121e342508838903b333c33d8fc916d643ec40e877f220656ac492c65925e120767e48da1221233644fd867b199e3f245b590fb0a46339424691030f0a56ac22c871d25e2569c98693dd221a249467e881d28b136864fd8ccf0cf62dac87d81231fee1de488582a3190e3b8c94d88b896d7116c22a910310735824879467b93f633e45b5867b21f61dac3b687651b424424881910b011e468a33dc521024619ec41c8ff69b433f245b5844919f228bc66c8a3113f61dac3b684f30eca44248818ce52216193c339941d25ee451c1378289051659a485c9063047600d462b8da11fee03c404688b896d733e466c89fb199e140c87d81230a5a3fdc5b58839a53630fc0c790e907ae53d233dcce519f2321c41c82dd0e4e0f4c65f910b0f3a50ac85c867b22ed2dae67c8c8705ba0a541518cbf21722dac8854dd98caa1ac26e5c4cd19cd36d638a8da98d9241326d0d5111dd24dca612c29521712dae26f8ff705360a7c84a90e90cfe0f6c21a425ba3a246949b9825b04ba3fdc004860f0d7e083c885906d21292bce84a86b929692a767058dbf040e35ba338cf9f21e50176338805d041d2a667449094952f137c98a4a739c5238cc20c8e2294d30fec39e8e6e93f72b8c4fd81191f5527ee57181151fed26be8e891c4935b00fc8d04939ab56440a3f5c7eb0e461c94641490fa18e392c2818e529073243c3a9910b12721c9441c49399cd61c9c6ea490f9cca39f43a9910b0e52373a2b0c117023a1582475c237045e08d4881915720c50f961f2840a91cf30e461b8419187923866208c430d1a30da428c1cb20c51fae6828c8f0e4e33b23cec291052a0a5c7394325864a38f22d1ccc30f5632f22b0cfab1fed135e59b8725169d0aa61548e7b14e63972264ccfd29aa3362192cf391c510aa61548da90dba3682134c8e1261d05c6a7a8b5a825f2f743d58be281eb04bc07a80cd02e206e46f186f1099104be58880f584d2033407a813d204a05542f8812f008e0544ab88133293504be0b8826901ea04f48128155019a1584a9492dd1eb23d7413781b91c7e29e4473916b008e155c968967d2ae204bc0998e2320c6435c86e85a3064a153c3e18e3b070a4cec3f589451c5a135c68a8e388ac304f48128f3509eb09bc9694269819a05c40dc82691bc621ac264c4c91bf909a60b880cd09ea15840aa85f104de09a43ce882d1062598c02384c1096a55c4289870090570544ab894928f3b03340aa85f11e6a05c4137916b008e0544ab8813311d609bc779904b0f3a202caf9479d892a571c7c7426984de06e453c887104d21c0c8b5426982aa17c4a9492dd04de45ac02385290aae55c409782691f3e3b44a5242698be209bc779904b22aa14ec2a787c30f7a20acaf9849504d23c722b0c17101ea033409e8561027a06e45e5879d1062408c3d88e3b10d639e4172808d1b111e7680f890f04fe09d42f9879d1ff915862f8885104de09fc7fe8f9f0ac1243e137901f04fe3ff432f915489eb03d409e80cd02e24f6c487815508a213d480f883120461ec43aa490f81ea03349ed856911c123ae40594a490a3407c41895c489eb09bc13f82751ffa573480744c985ca561a066c4c909ea03349378851081513d626481b91bc5132627a80f5019a4f0426444f581ea06e427a8e3c91cf09bc6b781dd213e418a066c0cd24de0334109485183720f646f1479d9f0a403a154c6df0dca3962066c86f01ea0334264804703da0542066c0f5034621bc1548171027a09bc0668a99153635342048a65002a01247fe827104fe403c80f929d1b6d03360b880f510da0aa4437813d04de239c066879d25961ff472d86e510a2407c72887d927de5982066c26f1d02397c3d686e52046407ca4480cc91cf03d40d1886f0552239c3ce92cb152a2a5c4fd48e79a9e2a7454f840925d923860d1925091ab08d482148398e46372a264c4c90f3b068c0be85fda5963532264c1a31a9d0aa607a81b72c8a2ba49658b2a8507233c45c40f5977603d415482830de2305c0b88c1d09920df41728b7c8993202c1378c190ac63cf422885f109923e7ca5285618cbe4722264cbcd0ac6306479e84510ad22d941e6826f099245ac2b0840b209a0e3480245618be209bc20490651062598a264c56318323cf422885f10a761bc460b89fd13fe202c1c392d117d6486c4a284d7180602f43a44283855220e44678c1d02e209bc60c8c1b16ca48d43ce83cf134a26bc4d68ba51ad624e446a92c724ce1c74228828317ee17bc2648f9f06fa427c9bb855e85071b941be925716fa09640ee82828993307460d8c190f3a26946b592c70e3a0aa407a8839119e2d9491a83cf174a05ec3fe85ed0bfa05c4aa98c0325ae305c294837d24fe2df42b081dd0b72132482c483981ea20e460e48498c3a57f241ccc1918362f3491a83cb079a2e9494e8b648f6709bc064479d8f5a4f3207acac3034a2d943ce8b6501ea2fdc56182a9183a05c460d87fd1ece26944d78d6b11ce29a46018185119e48945e68ba506bf0f2c98140f5958606945b282a9183a30643ed80f506be114207acc1901ea306c2f98db5055103d660e8bbb055248d43d693cd135e26ac49c894524ce114407a88cf179903d61de8c110bde2eec3d689fd13fe) (q (ReplayFast.packedGroup 6 0x20e423d90fb0ac21dac56e8ad315ca13c4a648ade813b442433d8fc9108e3e1402490b9134e1af404e853121f61dac0a391030f1a18ec120845b1cde31642aac2432129051e884867b1f92211c7c290b9134e012404e853121f61dac087865513f608b411a9589212a0c6c19a94a921ae409409580330aaa3fdc7808295119a469445088d7028e071c17d4555a0da15524fdd1090cf63f244238f852172269c024809d0a6243ec3b5810f25823fdc2aa9365212a015c1488da505f2112446d88d7111e469403d800311c9155688490fb0ed619ec8858789052e336c64484f101e6339a298c10f0d7a048c7fb80551e02028414a88d1234a226c46b80d9031e06d4874943705f6090411a875f2206425488582bd1de9027633d80c5013a029c7fb811100aa3c0414a8add11a2469444d88d701ba036426384f1031a43ec29887590aaa0bea423cfc9221219ec8318035047609fc54088bb116a224446c8847021e294409189fb1fee440c02a876900ee071c17f4a51821e442487d8df70ed6112433449fb821e048c7fb805500ee071c4fd82f4908f3f24884906304fe08ec54088bd128622ec448890b006a032414680ab018a012c879930521f62944885884722061da4ad583bb2a2242549a28ff6908f1de442385351fee1124a884a519f9209fc11d8a81116a236445e894311664744323875f0a2e392c84a8ff714a2440cad58da094a3092cae046f58eda07a2360d0b9209a50f2288c6410cd60eec4b1896523a222d41078001227914263db80032279034614490b904de500c879850922161dc4068822d1f39034637a8449280643cc50185110a0e093406882912129142601f8f591eba1d9414b86c1089211b423f80d1045a08bc84a95b72c02163a068ca51140622d428480d08d8300fc20e822d045e02540319094883b294445991d1234a0a9c8f990951fee093491b40c7a0c600fc36b84ed024e3a14881823d0d8251d406390b9209a02740538e931fee442c14a877525ee14d438b93dd08921072360c1271d0a440c11e84ed0dae09bc14490b91d26442c3ba93e90a6a3fdc2248473052a028420ed0f314a2107450188b30bb620a48d2894d04be247436084a69d273a148818641047a3a4c22484731daa43cc4b288b514a13a4e14b8e8522061d8c11e852f2bfe131c879915129b62942742c77f2c3d39f626694b49ce73f2487995ab1b4537ae3ba92f69b6b0a2c9194da3806e18fc6bdd51127e23b526b9c64f21f62c7c38a92f70d8e442c98c87651b45356683186411f92015411d803521e656aca88959b1116224c82691d112863a2476a8c95a12a1e3c8854b23a0c6193c3bf87350e2a4bdc87986c92216193485c904d1bd640fa3ced0b90f3a0a4c1b190e8963f112411d80350eb21dc4354910b16de0a2485c8297285a0be40049456963722cc0048289234a1edc85c4afb8c8208ec01a88bb117a22444a195111daa3fdc58f910a95e7418c3208fc9047600d429a87752216249487995ab1daa258c4b2896923a222d444881cb2a2209bc8268ff7212e145c84a448fa0c6193c3bf848f04de36d2247c73521e619343bf8535089213b411d80350dae50bc20e8a03116622ec2ed882923a24694448894d2a2224747fb84a7163e123c88587b70a2e42e484a82b10f212a661b5858e88f708b401f8f591eba049ca6990b91532440c11b909500c611aeb00809508d611eca594a998d7a049c23e8d0d0a6a14bc91b80630eb21de42638ff7212a442c7809085259d20e6884873721f61dac01f94d32172269c35e883908922a64881878d0c7639bc288824521292a6687d91092806094c879851109421e2457d8b2309fe356439f8d7a90731cdc87d86f50f1a20e41298d730a1e2bea39bc03f2212049ca6990b9134e1cdc224847d1ce6440c7fb87690142045464a4737807e049ca6990b9221214d429784c716363fdc5798f0122061e1446687370e7e47644ba8a9895e71d641298ed91a1a1de414280632216579c5794d0d807e049c6864e498942280a37ac6f50a1239226d2d1ab16d643cc01b94212609368e6d184f11b4939ce88491030c761da402480a70246031c14290b90d7a39bc84a934522161e1476a8665052e14c44b184c72c0939be148866b0d2e250cad84d1f8246347c29a4e6b809214d43ac92c129a642e2729c5172a324b3a728c28f04d9392e0888e929bef442487d876b16d604743344da18eb63af264ad42d22162c8c17c88db11ae1ee48d2825f0c16183c34b4b23852a0a447fb9095048a41b258fc77527d1049609280949637010c02f8c9504a60252533c67304a64a224fdc28f05360a7c84a8ef521d125e61e390e88deb1bd42838b1e8e1b09bca5546f59646143458d467b93f628c466c8a2f0cf61bd4386808f010a022c0908c5703ea25e473b9063047a08bc88190950d3a1a8c3b88d17043e3ad24bcc52b21f64424a6b84a1280643ca386c67b13f61bd42958a2f14623f2438689790d52384c3c587bb0cb2012c58686c3087e110431b917103ea59a438c828926de0c5c1d0497998ae207673b823b20c51c367e4867b13f61bd429590fb19b2442438694d70f12128462b90f3047608d4025847508ca418c84a95931f0a4b8c19a83988deb19ec5178cd9146227ec667881d024e048401f90fb2692299c41c932d21e6) (ReplayFast.packedGroup 6 0x474449785170eba42547588ff683c33f2404e849f097243cc06d910b268e1e3c14790951d8a48cc88140dba1e619147e4809d093e48cc88182412b563c14aa28da08147442405190fb0ed6036c638878d246601da06dcfc9014643ec08e91090ed601dc04e80bf050a2b9485c87890f1a036c7fb80551e020a5405092c111a2469456982351136235c39e909501b20bec57582bd12f1036e03b8fc926ca425411a80da8147442403b8fc9013a127c25c90f30c8a028c91991030ed20904ad586d91e09028e04e84b921e6191403b8fc9093e0a1485c86bd0146440c3b488ab1e09028e03b809d017e3f2404f910b0caa1de405181e1045a46c20f0c07701b7094456740a382323f2204fc4b921e6191424f95bd12da25c48e891a5233e145c78290952206091c785828521720a5c48140779f92027403b9063047600d424f84bd098243ec879811d0c9a1154501841b04de413448688932a2201ec7fb8057212e425203bc09d093e4424831864704fe3f2401a823b207a22f444295bd221622d446c88bb12163d647ae807721f61dac08e93050dd60be487986bd051e12fc25990b9268e0e4405f90e915ca2b3c14c88390f1901de04e849f2212418c323827f1f9200d411d903d117a2214ade910b116a236445d890b1166225c8d291d11eae3d6c27684b921e6106c782844908ae113c88180c700ee199c7fb811100aa3c0485c878f268e425414782b72aee082c17a90e90cde0d3c1e0857101b2038449480a309a101de04e849f2212418c323827f006a08ec81e88bd110a56f488588bb121612e48798f05220619cc063841b0892107c448828d017e2a5c7fb811100aa01dc571809d093e22f444280c70a8613b47ab8f5b0bb620a4299894b098e036c051809f0b721fec35d84910dda206495f910c81b722cc44b81af01b5031e3ac87790dd61ae4885409d89d2123c06381e1013a0a2c73b952b07ed158612781fe89d30784063809d0516049c064448f818e078404e80d185163b62063c0c721f6158483181e1013a19ec726803f1fee034488186410eda08f41fb8449091e0324065808f27fe19a2247c26f051242e414a80a105f2236c46b87b9234a3cc434b43f7a1f6440c3b681e11c9a3fdc04e867b2bfe43cc2298cc919a24dfc3c5873f0f22309463f40d1813a418c06390fb03c2393433d80d107ee123c23684e9011e3e72274cff721f6442c27487651b95123e0f0808f1fee027433d8f5d0ee21a7492d910b054613346418c53168608bc0e381af212a32ec61d8a0f27690fde0f0867b013a031c87d864f1c9a3fdc01f8561091e31d426383f71e424bdcb2d8dda87ef0fdc885853184aa21f21fbc76507ed123e0f08e4d1fee00fc06390fb0ac2027433d87590ee2442c26683f71e42596c6ed937f19a90fde01f826f051242e436093ab045a014c04b40d181a20322063c1e1013a031c33d41e183c23f2404e8f85051601243ec8e7721724e844cc8ff7091e0fdc87d8531090a2c34980843f0f3a1b0c362878b2442521a3cec65b03a656e438c45319186091c88590950eca1afc2668e5287ef123c0f0809d051601244cc8ff7019602a473b822d0192196c7ac8f5d0a5637aca438715221646dc9fb83f6891f07847c290b9013a0a2c02489991fee0a5406580ad01923f2433d848f21f62dac6648c7f0a0e4dfc4fc8cd0891f46ac7fb8e77045a0a2c32d8deb22160fde7398db5220507867e4848f0a621e7487d844920c619ec0f09103090a1db402583f704de45d482643f78c82043c11d80352956459445d889107ed07863ce90fb20c608ec04e867b0c9e0784137904d1e42596c9f993a101561e44364802f0e2a012c709953f0cd331442788c5283c343ec224810f20c608ec01a8f591eba2c7c6b98289217219a48798411108e50bc0f0864b0636443443a900503b21e5c86a86a1228e5202423c10f116622ec8d288912a2201ec7fb800900ae1edc84a8927221519a6087823b0396280c45d88b50a0e224446c86688f3b112404e9063047600d40918ff72a22222c446889323a222d44a1879d22061904a558e891daa09bc64a904c8f3b418c11d8735164643cc13781ca8a6314c487d8fc920c608ec04e867b16d63324627850726fe334442382570f161cfc3c8879d18fd211e29890fb1f922dac33d8cc90a0e33449bf9063091e043c04e87712216211c82693270f21211e04e892521e608ec63381cb1636566a298c48f0a62027241cc24b212914c60878fc920c608ec492812321e63fdc02a8531220656ac6ac826f2b3514c602a892521e6418c11d877f164614b41378289098e072c85c88b301420a54760448fa0c63f2404e867b019209bc2988449091e43ec2b08add09e2141c56f8ae5087a2c7c576448fa0c6123c8818afb295514c67e4809d0cf614c487d856116d62b6a298cfc9091e2bcc88141478ef2299a04ed1090cf602747268ff7028e043c09390fb0ed614c48318f852172269c35e8f0101420a5446888d3234a226c44288d705f606d478880df221a13c432186ea8a6343ec8848531045a08f41179103212a500c0318679044e5764879957d06c61284874818f187114c688490fb0ed619ec298878d18b2336c047850119a114c6a01825521e612846284147813a39347fb803f221219ec06480c5015602b485c828d052a))) (q (ReplayFast.packedGroup 6 0x59f2376c2510dd719548fc46e7846e3e9a153d1a5054d1b6628b829d23851b0633c8a0f06d652ea35dd0b5052e0a547f9469d84fe43f234cc2af081511ae031803f024e11aa33dc67b1f32090482d467b847a08ec7e1466f822a0bea334cb87047608bc7d34667823e43da2dcc29d28b9165645a88d9022a0be22b8c6650cda423a2b0c1151601156e1578ef488631124218455588b2368a29bc45b0c8252ac64f8ed482070ac4081453188921154b0490ee88db04740888fec88c304748b243098cda52b4184441d83ae45c21fbd1ff1c950f0608882f8869b04448b2421f82324592105c6651f92127c25e84c121f643ccad587610c7e1a6478241138c9a00f4118805708aa560ca2e409580aa044c06e4077839a1d6c33286b928ba1a54460894712221e8c37340018cd61db431f84530d2e258c4b291d1120a3a2420d8ff700023a441e0405d812a017403b81e1849e39da04ec96312ca4744482820f0002106a04ac1e1012a43ec02e809d20c6082c881876d043e09bc826878f1d2213043c890951fee43cc14784531db9087e831820b220608f404a90fb00ba027424f821e8417418c02e81e10d8602747ac8f5d0c9e19cc3b8820b04de41348c68e91096a130c0eb839110161d0c41e91612295082e04e807700ba07841059095045e127c26090f314061124298420b8ee219cc32786c303aa093443e8eb520da458422741e1812a43ec02e8077013a138c0f0826f0416196c0218560841709bc885849f1eb23d74831904d098243cc01e864d0416440c11e84530836551476a420b898612d41c8879104164734165420b8c9e075c3c880631a2e024c10541e1812a43ec885876500ba01dc04e81e1069a440c1fb90b90d7e130473b90f3045a0914229863f1cde42521fbc095221607841a6878b00ba43ec3b2828718e10d3602e80d100ed078604a90fb00ba027424f906303c2440c11e821f89824cdc87941e1a0c6025487d910b0eca07847fb8117043e2bc484a421fa0c6078402e864f00ee19e468b824d1d6a01dc03181d5012a138c105c03f03ea087a0f0d10b00ba01dc04e849f03c2425411784c1041643cc85c8a0308921072105c2890415078604a84e300ba01dc04e8f591eba093468b867903aa193c01f80a7246e05bc236847f0d5a163c37987e52ab102560f0805c81270934ae0405d87ee43ec8848095220618ec3b4805d00ee027424f8093069a425411b866b08c209bc4d38e911fee3a2446389430d2e114c879824f23391186274848f1fee2a8c85c434da2120914836867f1fee3ad415990b9134e1182049c09507ee1e3487d910922061da402e807722161ae41a6826f134e024c84a8237053a39f427dd1cd1fed024e88590fb013a09147028092869b442488586b907ee02543c690fb22061da403b805d013a127c1a68db9024225b4442894111be14dc84a8237053a4b3c39984fb05f114de021824523410fde04a805d00ee02741a7d10922060d3c093863b0ed2127c0a39095046e19ac24790b9050a093c5b7434f84de3c4c4d341478086018c1228090824b017c092409580ee017476c826f04a61954884809d093e02fc14290b90d7a025406390fb0ed63c44a5488fd221a156c8128643282a1bac8798971233e14da063c47d028d025602e80771db20a1485c804304a6027405f8edf212a0a44137910922161d7c04a90fb0f120d3a04ad10b0ebe42e403b809d093e11f468684b9246e3a1c8798ff7191219148f9871b018d017683183f7220608f402e878d221243ec3b5827f00ee027424f8095212a13a47fb8121069d124685c848f8d7a0a449ac95b0869f047c5724095a0c60fdc02e878d221243ec3b58077007e09fc0318095069e19fc36782b304560f4c3a7409580ee018c881823d21f61dac13f809d093e442c1a6873302421124124809487ef442402e90fb0ed601dc04e803f20c609fc323849f07ee4254117848f221613a47fb849121721af414886eb12da25c48d2919911ca000c81e449189223a42274c76b022e0a6c79982f923d2508a248c09d017e363c03b448f845e09fc32395bb053a25b44b891d123325174000903c87ef442402e90fb0ed6418c13f864700ee027424f8679049a3ad41fb906d05663fdc85c84618d7a463c78043f780ee3ad4884805d21f61dac831827f0f120d34158834f851a31c21a6d10b21f60274049cff72a9e372a02ed10920c609fc3238077013a127c01f84b9024e43cc01e805d22061da411e903d140622cc45e844923a222146dc86eb22161af485c95bf1fee3a2484a806301250176831803d221209fc323868701464254117903d14063cdc45988bd0b2a474444295bd22160174146820b84aa2dba02ec4ed00e63d5c7ad95bf1fee0a6c02c957700ba082c3378461122624f41a7834d21d20e3486b40a380c609346864077813a3f2403b80a307ee09bc0f090fb08af04742608e7721e608b401b84552466440c3b6863f214215521fbc0a307ee01da227c2bd0e850fde7e481e121f60274260828b21e61154919848518cd0f0610782912171078625e809c81b719fc36784df0fda0f4c3ab40a3a21201dc7e480a304de269c0f090fb01b64d1c3c7828f212a48cc8818949289e1d9a06dcfc903c243ec08e809d093e442c06d919d1f3e08b491991030c76116c6d0896312d2) (q (ReplayFast.packedGroup 6 0x3f2414e945106fe19c227dc05d037207a44728111022e09bc7e48f1321f5097e884825f0eb21d7c3b5910b21f619cc54b8ff709f6094414d873521e601740dc9063007a28a227dc27f170d097e1168b6b1fee094451590628393269c85c805d037242548848001045a0724881866b0c761da457688e5091e3f246558ff683930724579828c8393269c02e81b9212a4424000822d0392440c3b48aed11ca13ec7e441c9934e42e403b9095221200040e487590ebe1dac88590fb0e6a43cc12f8ff7014e048c26f92d31be2023212fc9a7217208b449789591f9222cc129885083931af4148805d037208b417b8b6b11b6235c46c8ff7233247648d28947239a029c12f8fc900122a0410790632846012424f80ca80ef300488191090ed201740dc9095000208b403b81c90e6e1e3487d89790d2a0a1458d91cd021e07a47fb4695a2121da431d866b2172269c35e848f0a0239ba0e4c0771802440c884876900ba06e484a8001045a418c13f8b8d051a23947fb812103921e34adf878480ef300488191090ed218ec02e81b9212a00041168fc904ae015c0248aed050a2c6c7c2871b021e127c0f48ff71d221e148858a7b12f2390414e86b9075601dc946869495db44243b4805d037242e44d3829115d924be02e81b9221242e44d386bd125d3006884800118021d643af876b221643ec128873521e619cc02e81b9212a4424831827f007a2e341468a9727363fda600c251221242545b58ff700ba06e4116906304fe2e341468a2b945609547e44a2b8c8e09fc02e81b9006a28ac8b2910b023a0ae487d87790ecd2dae1168b6b170f09448314b6b853601740dc827f0c8e0bdc46d88d9233247644a3942f039655dc7e490f32846127ca014aef87b22bba591c2ad0d720eaa58fc29d1113222428b44218842042a58dc0ab050a466a57dd5c708152bce128800094a306ec55c41c9829225e40e481bf1981293e22485349343294466047678ce6137c8bb44e9a3a64f6a250cc89037237020a4cae503722c62000d09509420004881823716de052402e81b922121da46b887671342361c31d8737050a43ec85c84e90d7a11247374001a12a052425091030ece08dc02e81b922121da46b889a1008609bc4d3919d03fe43cc30d8737239a02ac7c290fb04da571c24f80010595268611b91090ed201740dc906304fe258428882f70892236c91b91d91d123fda4b0c28f05320a6c8748ff707b24a3a3b3c2370cd63f243b389a1046e2dbc02b91090ed2293c31d866b039a01241429579217220ec88682910d7a56c46c889610d292686884826f134e46748798f090156514430d8e508ecf3f24884863b0ed201740dc90630ece09fc230c03508c243ea250d09502921282274c76b1aee48dc28084e91fed24be088943689434424321805d125e2dbc7ae8f590d6611244d08fc9294e11dc23f90fb21e61dac2508e491afe418c01f80bf2c0254ca4d0c6b308924424321805d125e2dbc0dc89a105ce2bc68858a2b8ebe1b624d0c0572212418c1468035150222cc45d91d11122145c03d9511221604747fb8673152e43ea497c22f046a418c7e486551e2252a4812910d0d6611dc23f90f30aba28aa475c097092301844d041498eb20524881878d0f0a08dc24888eb0e6f0d3c39b48eb846e442402e81b920c609fc5b7828d2b7e3fdc472c29b23863a22248c149220608dc884863b0cd61e343ac8fc90ece124408794d70a5246ac87995ab15e112463ac814922061e3433582370ece3f248818237221218ec335878d0eb2124422485250d2e3e144a190b9134e0a4449744918092440c11b91090c7619ac4728ff7263e347c1378285093e1242472c2371cd60a6c24f84b9117b3b1487947679f92442431d805d0372418c13f80352956459445e811112863fdc34b92d92b550526884805d037205243218b6f0ece3f2447286730ef23fec87d90f3094213a47fb88eb017e35f40dd8b7691d74424321877921f619cc7fd90f311d623f602191a091d744248318e49089248da472d1090c861d6402e81b90f12442c23e9453246e3fda3b3c64316de1d6402b86d922161de487d811d05fe236c46b9199111e469454090630ece112403d8003050a42e414888e48c8709bc13f8f0b20c50526884805d045e08d447590631f920c6c19f833500861954788902521ae4434095864311fa59ac87d8ffb0d6243cc23f84a10a8a1574600814891fb3d747ac847d0d62049c47e960127292bc601b90a095db470c4a44add84de030a533c5c31b5919f678e8753086a3a4433e4a51837e38e24efc9df176127ee6b881b918b125e671c81b919f125c622486b292db36fc0dc8c8692cb0f4c7c349638caa47c20d9cac503662d9a33ec67d09c924f645091da925f1af4ad8492780d256d2489c91321da116c7df491388a611547e145898af21622118cefd046208cc11c8f988463416c7e18231211d1b6e15b86da921b317464682071965242e6628903838e2d3243dc12b10f5237e52e8ace9157168c66242e78caa46c2168c2e705a20b8c6ab48a18c0a573a423c285268d206695481a08f3b1e747f482911fcd1f96160840a8f3b0a54b2b47678ce63762236c46d1f82045c7c5476188b254423aec6cf0cfe4e7a3adc0431dbd1cce40b86e8875719b41d54103815e040a38dc83b0682) (ReplayFast.packedGroup 6 0x43a24b0c22d00ae01740dc82f511b646648ec820f0c1250bc5c34457800209bc74892f708ae41324abc001012a42547e487dd00ae0004444910b0a2e23144488123045a0004487c4bd11cb14d4224847121e600dca9748898d86137c33993b10e99214624f84b7117902567fb822d212a3f2402e81b900022ee4088829b10a243ec1f2910b0d861bd48818673012a46243a886ab22c225bca0e409580ba06e484a822d1fee3f24088885121f61bd4881829b07ca442c0008bb901290f963b28888812b044436183e50ce61d3435584c70892458438a826f05ea236c46b888f112e5444001809490a33fdc84a829b1f9204440008bb9045a01740dc885111ca243c8858517118a474444888d705ea09bc48994bd125f12f47614913889211c4a88803721e5243e36191890ce61aac3a891610a425074584889d03522bba321c4bd0c8523967fb8851212a0a6c7e4811100022ee4116805700ba06e447286c307ca19cc355874d08924584238871521e609bc01b945705e9239600082c706a60b2a428c0010fbb59ec12b4101820214ba3dbcd85081511ee489847a8eb70a1c84b46c18c321b023a1c2cf2b351cde1b48a988dd7071c6b646dbaa9633e2360c6230e311a660c288b884bf19fc159825e889f19fc0ea874b089d13ee32d87d909f618da1a7c34f145d19c60dc8af885831d2c16087428cdf04843ee46478e96008c0eb86da8c87557c3ec44ef98ea393c72c84ef1cc9146eaf28e3a8a1342b48078545216d13a68a6831e81b7070c06d84e889f753346b4447ba1ea3f0422c90ea88bb3914487441580860802209c641006a45921eec7030de203221a7c1b914ed0d36209841525bd096e364825a85ef0e4416542ab8e061c148ba4279815648ba12dc80b2bdd036e0e293da80f3241c6b0402d974e06ec6444001800201e41218079005a000406d828501563c2430d8afa81b7036c10fc2b3108d036e142805d03724424885875f01b635c47028b8d12fa3fdc32182cd220612841208f851f92554c1a78e2f099a43ea06dd10900ba06e43c28643050a2e3203cc02d000201e410f825b0cfe0acc06d843507b620441e9942b06fe2a2c052801f25ba46cc80240db81b6418a12dc21f00f208b48319109005a0174000910b0ebe092c881878504b609e415082a321d23fdc1c68069011a0df41bf80a5268608ac99190dc84f3199435c875f04fe191c0dc82f723d6373c46d88d711b217b48cc87b91282251c54081cb1b421cb4ade859b08b9096e116827f00ba06e414782f711b609248cc8a811f91087e03c9063005a000410f867f0566036c21a84fb1cda22e206dc2b3045a442413f864700ba06e43ac825b0f1a036c7fb834d056602ac33f8063007e049c11580c507a6146a10fc05d0372418c884827f171a01e41168647005a442c3af821f1c72098c6e082a31fee06fc8b28b19006a04847e4421fa212442c3af8079045a418c13f864700ba06e40008785049a3f2401a821e80f3418c884827f0c8e00b400082ab221601e41ee827908f60a8415190e91fee0d8ca42447b84fe191c155910b0ebe1a646af4279a212191c13f82ab22161d7c02e81b904f10d361a68fc887bb01e4831823d0ce2440a03cd0632212191c13f8079055701740dc867f20da0acc1558ff71d6a1d647e4823b069b00d41a64079a21209fc323805d0372442c3af80791ae209e63c287892b821cd40518ff721e63f24088933880f3442402e81b904fe2e3411d823d1f92440c0318d170126457c74f402da2120004016875900f21da4376910280f300b43ac90b9221200048318279051a1dac3b490fb2206092c5b7823b294e3f22016c001005a090c016822d00f2442485c805d0372000483182790c8e11841ee910a88c30a5c17b88db11ae46648d2850887bb09241168fc9125e0df43f68ff684b708b402e81b9049a1de42308fc8813f236c8cc903e805b42e402e81b9221200044d3802d20da3fdc14a8f01234a235c337402da17201e41ee89a7005a01740dc910b052e027c881847b05ee096c46b447b9eba3d6400082411f9211ac87d847b1d4a0d8c205447ba2160174000875b24ca048457094b91fee552c783409f80020f74375802d934e0f7485c805d03724424000802d20da3fdc14a8f01234a235c17b82fb022e044487d8fc90ef2027a1eec079221242e4000906304f20a345b7823b047a3f2488183dd081501e600080790486214203cd0b900ba06e4884800110a2269c03c906d1fee0a5478091a511ae0bdc17d8111022e3f2487d80c7013f0d3c23d407990a201740dc89a7171a42e4884800122160a5c0168e39013e043c05f82fb1c56236c46b888f234a1edc780800300123fdc091812121f63f240dd850100f1027e02e81b90002214439b802da216269c8848f5d1eb21e143c486790caa11ac3608fc91d32027c016857e90a3442485c805d0372418c13c828d17191d7633f82b308691cde4d08b188e370f544ab469587aa102a28dc51b0eb919c62ad840a89f70f4c3f642ab8cfe097e4b2843483934214155407780263d0a000c00100ee072402e81b9212a4424116825f22061da427d8ff70ce21a5458d828502423a445788fc88d2b440c84a822d20c6095c0908961007e144422492e08ce308b484a91030ed213ec7fb826f04fe3a448e690632216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4160933522160a84881876306e738e40dd8be08543025400082c1266a442c0168f5d1eb2193c33c83b5056247f41f282a121d20dd41b9955087cb01740dc8dbf119e17da1dac2c1048e02540009335221608b47e4805d037242e482682970fa20bd409184bd0012236c44788e4858302541168fc90002425402b82c12206095c33583b5015e50041438db7093e12dc14788bc876b01740dc90b90522083c13780a70246466a160cfc9212a015c0008bb9012a08b4016805d037207a4885866d053a083c13782c10d9212f438a42c184a241320f4c6c30ce6137c3a8874d0582048c4e44095805a3f2402e81b90002025488181e921f61db422d8e391c4a12142608b0d1c5610f4a1341e9812a440c7e48ff702220154116802d00ba06e400081e922161d8c1518e731c720bf432c84b711b6235c8cc88970e1a42e405081a901b107a60f48fc91fee0004356867f00021b0c0888055045a42e404f82950cb6190c263874d089e1d420f4c09522063f247fb811100aa08b402e81b9000242545dc829b03d21bd4335876321f6083c885826f10a24bda04acff7045a00b47e4805d03720004327809522160a8c1058247013e1b241da90fb0eca13346e08e2f04c6553c38a43b58002027c364864f097a0a2438a420b9fee442c15180010c9e3f24088805500ba06e47ae8f59212a519c1f2866d118a43ec1078891113609bc489820b0d923f3438a85f3095a0bdc12d420b800242e405084bd0769025604a8838813f418c088805d037242e48268295286e0bd4305809e812b19cc00086c30c9e3f247fb811100aa08b47ae8f5904160d3420d81d7012a18dc8c688c31ad2201c2f9914b2bde4584323874c883719cc00086c300ba06e485c841b04de41348c681d309f5106e14d820f0c1e50da105c6730002193c7e4841b0d5502561448000805b3f24000820b103a082c04a802d0f6e3fda016c20b005a1d6404a8fc900ba06e4000811108c2442c151852d05fa236c44786af220639ccaa186d9050e4672357c0550002193c3bf90fb0fba112422a90f309824bc2230c11100aa1d6402e81b900021dd43b890fb2206116c3ee889111ba0bf417f829f052a09bc874871b2171082e01687591f9201740dc8001045a082c3dc910b0d5e043c08e90fb097a4b64064877f21e609bc144828b220618fc85c846120c51abe3dc910b012a082c034822d005a1d647e4805d0372000435791030f1621f4332888d00ba06e414b86bf05fa235c05381231282041c263872c8f73082c3f28094841708b40168759012a3f2402e81b900023fdc088824b2206082c885878b1ce60a8c25b82fd11b6223c12186d9a0c600d4a8884491249082e000820b21721ab6159879084173fdc088824b220600043ba90fb08b608b43ac805d03720a5417e88db111e544401a824320c500b604a802d0f6e00b47e486ad2206090404a805d037200047fb81110db2442c3b18e7305460bf432c88db233214b4105870d8e1a0002296c0011cee14b236cc111048201740dc80010d86097c44486d91cee0002016c0950f723f243569103023200043f2910b0ec6090402e81b910fa00b414b888da1721d6e84b875b04de104c831402d805a373a43ec24100ba06e414782b105fa236c121919920c64134a5547e586fa1fb23dccfc90d5a440c120809500ba06e47fb81110fca442c33287631ce60a8c17e88db11ae1ee44a0887d21f6116c266939d1da921f6088824100ba06e4151876305fa236c8cc80010cb212dc43e870d8d92500438a870d20c521f6121852c8fcb3f247fb81110d5a440c04a80010d8619fc44487e510fa1d4487d876d08b6371cb3c8484911319fc147829f12ca1d3a43ec67f00021b0c0888055220609043f28751098e1e44321c05d0372000485c80a101ba225c46b82f50c8641323f2d103048201740dc82b304861b668269063240252aa356c0010c9e025433c86ad0d5f092c04a452d80ba06e485c904d1615025604a8759212a3f2402e81b9046a14b4885829d0a2e474446b811905f914b684a8fc9012a14b4881866b046a1d6402b805d037200043ba90fb023a07a47fb887d041e0a3c1488791217114b611a805d037200043b8877f2216258487d43b581ba131c2964095812a42547e4805d037208d435783b522160a74336851712c2231487d88911112440c3b187e50db1222611a805700ba06e400087e5041e043c48747e5800209bcaef43b5a12a02543578fc9046a015c02e81b900021f94881866b10fa0ed487d811d0eda116c17f94550fb90ed611a805700ba06e40008889041e043c1da4889851e0a644b295ec841f238c107487d84de3a443f3d67b20991f9611a805700ba06e4000864f111221f487d8449023a115c3ee889111ba0bd414787e723111f76000807b006a39dc83146af9f9208d402e81b900023fdc088829b0fca440c32787dd2216145c4b088c523a243ec44888d712260bd4357826f125d1f9614d8fc9022208d402e81b900023a248e888d705ea39dc792904c8fbb3e74000441b88920a6c088823500ba06e40008471122643cc445888d112200dc8e8890511ba55dc17a860904de106c24f88c2812b02541168fc9212a01740dc80011772255c87d896122161f943ee4961823a0a741f247e5823a00043f2918908ae258414c896587b6) (q (ReplayFast.packedGroup 6 0x542c0c289f514ca483460580151226056c4a588ed06ae0c0455745ff93c60de4500937d0ffa0de40df920d02b624d42288a9915662ecc55b83cb131223cc2ff4a99a41a15ec1ec8ed32a16061453280e3029e2a6419c8aaf81764de254cc04b0ab92a5e5ce8bc9178e1ca48df4a019102563a4f1cc270ffa0dfc4eecba9184e0de45c08bd10ac60f2c2ff89db936e480c906815b131107de0fb814f068d1f461f193b50fa24f1249dc0bb07690bce0df82f30a320f9ca858a9703762b145008a9885e706fc0dd837f0a322a5c4ed83790bc224ec1798ac7156e2abc5ca8abe85e724ec01182f293b70dfc28c8a9706f2276c5638ab3156e2abc2ce8a5b243a1f7c93b82070602056c58249db8a32278c16c89db13ba2a6605d9362952f1464507c3e7082729f420995ae93432e2c4d04519837614624fcc4f32c51106e3ac841a80f3219403c446b849211aa288c2330a210cc62a183308ecf0d346ee44ef869a37a222ec45d09dd036e08780da85730ae43b342d184de0b422aac2410aa926b61fc89f888c3114423049278562249a492c1211359161e2c38a0e9243130449246358c6a2482072d39101c904de0128136847308e48504a8b8c0a501a529d083206d10963d08424902b2054999451994a61464542d29d14fd12ae56284ab0a1e13fc5f68c0d1809294e0df83790a32294c94e8aca94a717842b1837f253a2abc563868f199a294627e850d09562afc6068aba8a3306ec28c8a7f06f22f3c4fa83d906fe0894529489589e2301228cc1bb112a14641bc8a5112ae309c2ce8bd50bc22a14303894f128a49dc1bf8b84950b141c05f8bfe94a319f40df8ac70b3a0dfc542467d91020f64a858a788a330de428c8bd512ae309c3ef85e113ea302c1bf84fd16c62e1228ccb2f06f2225452885630c0a17841ec818510160e7c78e95f30b3206fc3928ab70796365427684fd0a1a12ac33e8abf0a322aea542c1bf158e2adc5578a7b87962fd2528c8950e4a18144fa83d9030a202c769875306fe0e7c0678ebb1e3a57cc2288a510b5a559c5bc49e393c627948544a798176299244acba9112a2eb43ed85e106fe2dc43478ccd09fa27d45d04a7583763c9a529c75318462e9c5bf8c050e52559a528cbd50b5a2f224fcc16d2c6d180630095692a0e148c4fc80f30afa16fc2e896812a4d1f269af87c894871f7c3964a2f8e7e48623aac7551831190e3218c18945b28c40dc8a789457382c0dc8cac9453311c0dc8d34944f12fc8da4a198ffa06ec94e8b9f178a0f2c98189b5137624544a98f67281a2f64a0884f714322f6a097cb3d025e2f8c5cf922d178928660788aa50b16472a4efcb4f035e311a4e4c0bf17b12696ab289a1950a2cd24b2c31b0149258633f878a92af255c0dd81c515d5255e5a781bf159524bea3d80bd19c1244ea3d80bd17fd243ea7a88f59a5e06e461f48e59a4a068c5e648e3841228644d248c5919e32b2461d5e1174922f60dd8c28911b482c5af4889919e310a443c1c7169d133e44384cf1881221e0d48a528f932f643e48bd690fb06e40e38b4890a356945a0483985c2316240ec2d305ca355a3f2d53714851f760eb935313211f462e1857b249d1f260df8607157213f490a8bda8f7335143dbcdf5038a06ec56647a7835e06ec62047718ee23cac5a6477183763cba3adc1bb035e181c620850d186d122e2d3808f20621aa42458fba8e5b14343468ccc8e37036c5288ad88e2b1b942f68607129a247448a93171ecd1c363d087ab18f2114236cc1c518dd18ce0a785a70c651abe0d78cfa8d5b03c45168aa48c8f2d7ca718b608c87068c6a5460f8bde1f22305c7df1e79182636e817e8bef4e3c44393e28b5f150c0dc813f13bd14b636f86e51a7513ee031809689a316943ed8db10f6216ba191c24f064512b653a81b9144d118669681b91879115e21b84d0889f186c3d3441b91ea3712209ce911da50f969ff90da876b3044b204365a6461d42179c3fb1cc50b063ef928a854306e417782f3159d097e1b38364841f0f349c2420b879e4e120f4cbe717ca54345ee409f979632f204ac5e50f56165c7b1405d88b63b24a5540019f92046404a802d1f9201740dc809f00024254836910b03d2440c12087631ae107a604a8001041e4252000c09f012a00b47e4805d037208d46b88af90002440c3b6812321f50006016805d037202547e48235013e00040f490fb12c23e7488541e98002193c02e81b915f235bc0f4910b03520a7468780ef1aad027e04a802d1f9201740dc80011fee082c1509103048235c43b1910b04be39dc04f42a184160254107cd530001082e7e48ff700aa0254016805d0372000484a8235053635c410591031d121db43b1866b118a43ec885820f112209bc25e8e7725ee418c32c80352b5601ea105cfc9212a08d404a80011f3a082a04acfc9023202541168fc900ba06e400082a121f60ed4881876d05821d6c16082a121f60ed4881876d045a3f2402e81b90486418c8268412858300041da82a121f6440c3b6802d00ba06e47e4845b1c4a121432c8095045a425412b89612216115c5c682c1050e42e21dac24b0002193c15090fb012a08b40168fc900ba06e484a89612216115c5c682c1051242e2160c05700ba06e4000829105ea083c46d8609233240fc145906285430254016805d0372) (ReplayFast.packedGroup 6 0x4ff2216cb570c162d62213c08b1d5d109644683ea8823022c0dd8aac87d7022c0dd81a916c10f861d8938e86cb189c316874f09c50cc68d486ac85b703c4b15428387c60ed2064c5d50b864ddc65a8840811706e4045871b03760322097c3e7136221a49d7885f0e76453c8d98a5a825b15e43f191fa8193022c09680c91022414c467812f13620a0c2558bcf08222ef2141c12d0192204409789b1119e414c04581bf15922ad45638ab714a25652097c0c9011604bc0df900b158904be0df812e82ff14ecaaa412f8eb2233c0c283d9025a03244088e4320a6022c30285e115922ad44df8ac7156e0ec42ce87df0f5a182cac884511b2e05fc55d853b243a3b4c90784ed151a1b5c2d3858b2bd217bc24b8a6d127903260458957037e233c2b183d9030a04bc405839f011604b430285e1156a2b1c55b859d0c1611442f895f30da60a0c8ae82db158a369c06442db90161d64528872d2702109455d428395663c741e593d3158a1c946ca8a8d09fa5522097c08b12ae04bc0458f27011606fc1858ac6825f022c0968b108117022c467812d0709022e096812f029e06ec045414f87ce3044829881105b626c443492e907c24ebc9ae93b3070e4d343f180e32816419c8c593ed239e59d2045c8cf029e04b409783e71822414c40886050bc20cc40c28a7d243a27d494e8ed31c861c742bd85810b16008c14180cf26c613841b2841107d6109c0458f89090619cc15c875111ee0e8a208cc1f2b2a30821f5c3eb08221f7c6cb872d17e110465f793bf17f50fae6048c0717d21eb4b1d4365979e2f4c5e88bc9178e0ec42fb4331919e04b409783e71822414c30286ad030a29f490e929d0af616049a685ef22ce0d9483342f385e613f467842f3980a14345f442838506141c44a428397f213f45f9414f825a04bc408814f177a21a41f0930a829f04b409783e7177e16748298bc10bc227d494e8ed3176e2e6c06784fd0c0e252c4a68923122a4ea472a8bb50b6a2c9c05f8b88825f06ec097812d01ce053c0dc8be7025a2ec44678bc517b60a0c0dc87e10bc21ca41e58b7b1c2a213c4db894517c61674305928107d62f72141c2f3173d053e0dd929d029e04b409780e70de2220446783d9050630a45ea8a0d18162994613859d29fa22dc4894283a41a15ec0f683d9025a039c37885e10ac60cc420883cb085a1ca45bd884f136a1a6c48a8283089a282c9768bfc889b0ec443c87a10f5a419c2f78bfa885b30241858c0688232eac1858ba8866327ac5e98a650ffa02f454b430b8b3a49fa073c5230616162c0b380e6861703c40c190188507178422885990662152a0a7d29d025a279c5e189e91736233c5d783d913ea29945db8b7b017a2ed2097c1bb06160bcc0dc830b17c22f9c2f08b9f05062f144d989bb12a6053c09743eb8f425032141c2830617233c597812d06164ed42bd934d15221f42185c8cf165e04b4302818507b2202c4fa81ed279225cc1ce8a890f2e0994aed80b32be64d32132c9e1279104b60dd812c82b31044954842d0e8904b608081b90e3604040dc8be30b3a27c44f78185025a1784185880b03ca57545e287df02b20fcc52d95af089a55fc187826717c204bc4a7894524ee2dcc05f87ff17b2395c283959682b304040dc8be3061607945e2812d2baa2e7c78d8be702b20992185c101037227c44f7812d06160fcc53c430b820206e45f28be7020206e45f187db0ffa16744f889ef025a17841798283173e2f141e5893f09da4f545ed84f1139107a6a618346825f485c3e4412d8826040417981bb037204045f18be7025e06e40808b9f025a2f141858159820206e44f889ef030a1c6c0ac8bd916f62f6c29193d482b30f2c3ed859d0be61c0c0ac915517b61e8439494af109d04be0dc810117ce2e7c0968bc507962f8c5c68be5025e0ecc0e0871b0f422862096c3eb025904be0dc8b8d17ca0ecc5f38be303d217fc097430b82020bcc18543578b864822185c3570616104e1f984128617079408088711eda0c2a1abc10110e622bc08081b9171a06ec1ab45ff877a04b21abc1b917c22e7c5f18be517ce1c94471430b837609962f081b917c22e7c5e28be717ba26cc3f087250796164c13242f383724a7438d4265937636544a9850d0f91053e2ce8be2825b06147d49247061646b2080c37f05e6053c09683e30c6a0d5c2ff886b26b61c149d68a610f7e0d0c1a0833927321ed40eb826501725974ab994cd0f1219e4aac8101059517fe0dd82f3029e04b42ff8357ac5e18d41f1893a825b0bcc1ab812d20a61bc44ab412d86ae0bcc09681bb201630a21abc14f05e60d5c4358705275a0f6419c8e308bff04b4793435786ae04b453a4357908a19f40a7c2f3029e4a740968a7510d62b820a7c12d05e6053c5cb86f11349053e179814f10d606141ec880b073a0e7c19c883b151236da0a7c12d03762eac1668b82825b0dfc1ab837905e64d041ec85e1029e3d0413194cf20061fec096859d06720cdc19a828d0dae571422887ab104224540dd899526fa1fca096c1bb06ae06149e2812c829f06ec1798357268206149e2895705e60d5c0c293c507b20de4a1c859d0c6a542c0df89a1126a483451783b508a215ec55f814f1d1a2af4278871486af06ec179900b06fe278c1bc937d140217fc5ea8b8512ae2eb4103859d07b2))) (q (ReplayFast.packedGroup 6 0x25cc14c857b0b1604d4318893d0a964c9202dc09b034a035c04685f110164f4c4b7809b06fe0df49dc805b19fe32b467c8b470b4a06441eb8409190e47dc94c89b2832330fc0b183cd101617c40c8899311da35ac1aa89b306024f44aee4191968e16a490d87a1199e169c313405b811a17c440593d312de026c1bf837d2772016c62081911872141c2ee8f47199a1e8447091f70b4e1024313419192de026c02d8c47011a17c440593d318820df4619859d195e576c20487a10c6a4cec61789931ad626ca02dc08d0be2202c9e9896f013602941be81af277216745a78b491676274c4e783cd02c6351405f8b410a0e17747a3935f199a3654396893f0f5e1e944a586890e461c7c2db88ad0b66244402d819081af026c052837d01ae069407b8b31186630fc6228c470b3e53f43d685df0ffa4e148148995077a0f2c38e8915185e517c41082630486257a0d2cc430d5e2d2a07bc1790b3a06bc07b417999fe32b45a38cfd0b4a083a07bcb4f1676083c5a640d787b6518c04d80d71886035c04d8c3f013602941be808d1866310462287df0f5a177c6cb95911e8e13b427e8c37187230ec2d3843d01ed035e04d80d719f6026c50a40d787b6204404d80a506fe0df4046817904c618d481a8399274e189c3cd85a7263a1c743a580d7195a33e45a38ccf0bf633920bcc81107b6026c052837d01ae06942d2815d195a321c67e87df079253f44c988ad11da0d541ac8301073a05e414d8190834b026c5a340d7835e35145a48b3b169a1f7c3d68f47017e2d0204dc08d01ae17c440593d312de026c0df80a506fe0df42c983d707b2352c0d280f48b27164ca85808d01ae202c04d81bf06fe0df4aea915d0c6a291c0c382691c0e17fa2c9c08d01ae17c440593d312de026c0df837d0b2639e46e88e811a96306470b89b30fc20f2c0c28161136e489c1ce459381ae25bc1bf81bf01ea02342f8880b27a6026c052837d034a06142c8c39d07c30dfc6b3808c834b4dec5b28d251a36353c6a48161079626cc4db8945240621dc2d440d7813606fc05280d707b20f6c6d78b6481af542c04d81bf014a0dfc06b80cd0762353460d8a9b02f729e457440d7a8c6035a097c14f025d035e408809b037e02941bf837d011a035c13187470c6a3d0481a93a70c4e352c6a68d490c3a169c1d887ad1a6e1aac346910081af035c04d81bf014a0dfc1be808d036e05ec0be8b2b0532296a0bdc1b70b4a05ec2ec85ef2482069414c8a7f165a4f8454383b10f5a1f7c30441a59a4a1f7c0d24299902225cc4fa8f7e834b35346a48d39076258520bdc8110a7605ec134818514b625cc545817f1efd05ee29d817b2646069469295af14fa27d48bb41a58f4216949408995122a02fc5458d4d1a920f8469c417b827a2044313857b241a35341d887ad2046011c41540d79022026c0df80a506fa2d9460d8c191e82061452d957f07621eb45d2921d026a439c14c9092813706fc1be808d0b2617c44b7880b27a6035c1de83d7081247dc65787a1034605ec60c8c17179a30745fb8ba526fa4d540b181a5013626dc5618c03128a1fcc3f8921b0b221a1c5f5808f2545035e0d1950b011a164c2f8880b27a625bc0bd818d037e0dfc1be8c19182e2f344ff8c1d26fa09a406b8ba522ba18d40c3927b1c0e571206bc3cd02c626cc4db89bb128a480c458921b06aa06445f58301019e035c7c791e51805164e0df80a506fe164c1ed86468b27164ca3181bf014a0dfc323c0cd0c5b0ec47514593881621b40d1950b031a06fc052837f06fa20441348c1b02fa3bac5e683b10f5a164c0c783c9174a18d49b68ff5030e460a2c9cc1b21ce164c87180bf2901164e60b86dd017e2fda0dfc0a50116164c0df83db0c5906fe2c9808b014a0df40d48647011606fc33ed50f0ee1191ea31862c837f022c0dd81bf099e05f45ac8aad0fbe3d1c05f8b5e8c6b098c9b68399030e469a316c7710bef05f418593fa8b27022c1be808d0be225bc40593d3035217dc3d081bb037e164c05f8aac8bef06a42fb808d0be2202c9e9896f06fe0df431385a7011617840dd84cf02fa4df43968b5c8c4f420455090668bff17c4ae291548bef02342f8880b27a625bc1be840923ee32bc3d081a90b27022c2f081bb099e05f45af937d276d152e02580c489c70f5c1319003299e0ce419b83351faa157c14685a7124110b61eb880f04c6400ca678339066e0cd42af94991faa0a3402588110a26130473a4425aa1651ca1a6d28f024e0d349b74411a006533c19c8337066a157c7ea90330cb2169ca8d420d8a02333200fc01f1e4505160df84110352051209cc0bb016a04e49b74145884a11440a2842d0de250ec106442d811606ec216817c828b1144212844d011a051404581bb099e05f491c8b50889b022c937420d8b26022c0dd820d27f510962088425089a12ae4348d54889b1bc427144278f56152a212c425082306a42084425884a06a41bc845101161134267837f09561f7c9fd896f084e1eac92694d90bee3d1c27e86468bef1f7c045924d0b6b2d5416c8b50884b06a41bc84510b26022c2f0837f03762d9c5b4856316a216d4396868f16ba333427e8507084916d60458b6716d2022c0dd8b5916aa0f2c5fa896516a1152e45f818b0381138e228808b27f605f449a87708957022c9fc444d8116) (q (ReplayFast.packedGroup 6 0xde492b8c9b0e3a058a060c0af000a03040a284e3061503063b880af000a0f5c13183990602177c060837909c60cd4228828d0dae4fec3fe812f18864ee40d5c7ab173104be04d81af025d03060028263015e016c1c392570e3a03046218c47035630c2060c0c127f506ae2ce81638f5a40a2060c17d035e1674814867d1671026e0b183cd240a48c2002c0af00b6001404d83592ca9026e00280af00b606aa002c05b02b21dc41f283790136051400280af00b606a49fd81bb0ffa17845b48b590ac62d544ec80c113ae1674103893f24f22fd427681910d0e1a4c5b3878b16ba02fc205871d067a2d7c8df909507d6062c97293ff2492403204dc05b287e02bc14c809b07c91096b0e83cb11e64c0a1f2c00500b61a541c34005815e016c002965503560d66105837906b2353c6a58b651a3634946a6937b07965874479921086b359240d18c19025e2e941f28c1a84170334105842506b210b46a5442598360ec45dd420b9d060ec470141ab98ae06ac67d8379084903065ac83cb16a9001602d8159015e082c0a2840900b606a42a5800506f24fec29d817d0ee206ec2ce87fd16b22d5410383cb24f21a4c5ae85a7293e030481d454b815e082c185d3fb02fa49bc18587708417016ca1f80af0532082c04dc3790136310c6238b31185e30cc28fd61d0796138690189b724d5026eb238a15035e026c09783e5aab623ccab7429985323112105c0af10da016c0c880bf070e1024a8585df041622246238b311862284461c859d0fb61ff46d887ad1b2e4084228850109e21c7461b8c3b0a3e02ec1f283611f1d082e0be93fb035e026c2ce820b167106ae0d58cfa89570ec4066442d8bfa3482212cb47193630fc6438cfd19fe16941054299835e2d320d5cc3f190e33f40d28cff240626dcaad4107a6f6062c9254105828a190a060c33f06820cd49208fd4815f0f6c20583db102206fca85805b0532296cad78f41119e07b41c38339066e0c440828299241a160440883db14fa3b4c0c2860309c202fc14c920d02d6162c2c0857b119e016c1c38a5b066a20447a083db044a29f4769920f030a21a40df80af020e137c92180c103562554211cd890116316a020c04110551046680850719b90f8622e8b20853302bc0be42699a020b6464541bf8052007400a80250849039e6c48e7905b23742057c0af280a02bc1ed81851022039c301920d1da629f42c084e1017e06fc0578185241a160453e80e71022180c1ed8ed309c205ac2c5857b241e21a452d88cf00b60e1c19a8f412afe56bc47f924309be03040d58955270d06fe0578a7d030a48342c080e71022180c1ed8ed309c2022c05f80af030a48342c08a7d01ce204430183db1da613840b5858b0af6483c4348a5b119e016c1c383351e8255fcad788ff2486137c06081ab12aa237a0d5c58b0af658ccb00842309010306ad7826707b6542ca4680c1114102be1ed80af04c60e64180881126da061c0c487472682039c228950b00b606ac1bc8311066a273467a828d0e3a1d2c30f86d71f3a1bec0df91832a2a08144c0812909da09a4b2a867b053210440c583e0882315ac3ef8bcf1c1e3834347898a87c3179c925936b1d46282214cccad19f22d1c3478e8a84d30514a1f84510ee2133c3d594b6837f15fc75694c083572044057936d030e0f6c13183992a1646cc98e874b004606440d5835d23060b0a0d5c0e7269906966568c3f2ade321a0c8c1ab04d102be02d80e702f612ac057417bacaa0514a1f40af879202bc0bd8145069505ee0c88b30815f06940d780ae82b306fc1f040e787b6542c408805b01ce296cad78f4104ce233c1c3966d06220ce419b8105820a0f6c9068ed314fa15ec0b5855d02b256d2082c3db2a1627d4906802319ed039e1ed950b1022039c1bc943b29a205ec40782630e964db481a8399004606240c3835d062a0b0ca729183020a004c96e94831be2505c062417b80b6039ca1d829902f50f86a238c2a8357351499581ab168d0a66073943b05320f2626786db182d0a6602d81bf053206921acc62d24dd0a660d782d9013506fea2292872ca5039e25580e700b60e1c21681bf04d31edc1348c3e837f29fc02d80af1a8a51bc16c944a81cf016c1c384ab01ce06fa107d643186506fe02d83db082205ee0bd81912a9631020c8c1910c21069616c95dc83234a1c0dd82d9185d05ee2da8b66825f2f340d48b3a81cf016c1c383db082212ac05780e7035e1b6a073c3db0822016c0d181af18ae035e16c8c86815f511404d82d9099e305a04dcba503522cda02dc08d00b606141ec809b0be2202c2c8409b80b6026c0578b4b19f628dc1ec950b038a48340f68cf715cd02be02d80d707b2026c052837d015e4ee467f8cad168e33f42d281610f5a53f49c2902913260f2c38e88ed190e098c554945e815f016c1ec950b01360df40578b3b1442071490681ed19ee2b5a057c05b07b202bc131903507c20e62057c37d06fe029404d805b01ae0234597812f07b2542c0c2853b241a483c0f68ed30af6162c0b593c9015e3f6445080e726de05ec2ce9385038a0f2c56940e78b3a342ca7e899d12ae254c073892f19d904be2ce83d9030a2d3c5a693850796399c59b40d786fe035c408812e81af023452d88111e820f842f795af04ce0f64a8586050a760dfc90e920f1da6) (ReplayFast.packedGroup 6 0x277c67f405b8f5a4a32020ccff19fa32b46438425168d001602d80e7119e0564073837907aa0104002805b0102098c6a3883108150206020800512de02bc37880e7119e041c04080d704d2068c1a58d4881af1e840dd81a916d22d7c5b6959916cd02063d0808101ae33e2040c13902fa02049fd87a7035e584439293c282732d2c5a48b4f10a2135cb084107817e02ba073c0e700820014405805b070e1f1c19c900702f5039e00280af01ce4f04657805b070e010419c90030f8e1e84378896f027217ac0a28451027e041c016413f828a16642288073037e04fc0be81f72bb904e62cc813910a20ffc9dc81a50fe5039e02d838700820ce480180050f8e02bc378880b12de10241ce818501cd041e083817c8273166409c8cff19f2321c67d8a7b195904e6ace817d27724e02040c7a7035e141c61c4041800a202c020840906ae16ec8fb85f1107632641ea83d92a9a02bc378896f00b60e1c0bd8081066a0a1c97a408188a20f541eb81391d4a088c9de808082730f541ec83d702720d1c09d820b00e606fe2cc817d037e051416c41f7982e307453d8bcc837f4ee41b681bf16762cdc5a48a7b169d06fe9dd817682730f641eb830f04160d34093808518ca1acc1f04041800a02bca85804122ba098c9e8818702720d740fb4139800a01048ae927b030e4f44131880b037e542c057805b070e0c4405d813903ef0b0c0798023230504e61109388825f13942738443086902061058eef0446004ca8e80810449010602d81f7119e05640fb800500820d741f2404d8e822ce2020c1f706f20014057880b2a9a1bc402d812f0be2189c8aa85790af6169c1bb86b3062604e40a8804d0082255209cd5250822157a097c1f706f202bc46780050de225bc02d8451025e051409c81a31a9e34846a48d1b05ae352a09ccbbb18321cac60b412f901655341dc959d0b3205540df950b017604bc1b2840f0252138409c816f267d0d96405954d09a2542c067812306ca04e407684e319d234042d68d0889c7202c28c927b073e0a147ca84e30fb64fea28cc75305120a2c7ca84e30fb6323c65187b10add138e3fb8db11326327465182d5192d138605d840f027205bc95844d196722d245a58b4f16821ec4acc412f87720554492812f081e021409c43b999362d1c67f8cfb067a1342097c5992b3a04bc3ad894d129e1a6c4a2817d26e224dc3fb87db194507de057950b000a202c4b783b92cda07dc769888101d24dba0fbc00510160ee40fb85f1248a5714144842d866e0e621b6c8a506da23b44cf87f70d1e2f3c620956f19111046aff895483ef001405786f112de016c0fb43e5a4820e64144915483ef05ec073c59903ee051407382d984d2068c6a78d491a4a29ec68d4269974a0b6460b41f784d207dc9dc81a50fee1a3c3d38cf8834b264c47681a5035e4fec2678c2f14f630ca057c3e5000a202c0578339200e0642057c005015e21ac9d640af800a02bc1f2896f00b6064452e8aff0a322b3a178c33f2a4904060c28190815f02bc1ec8190815f0f9400281912baa59441788101015e230a178c2f114fd0ffe2088cfa8417082c11d88d485e30b641788ad287cb0ee446781908773016c1c34359a1aa255219ecc870e4a33e2185c597138d0b5e39284d085331f6c92642259fc63f442a28f9284173e941178fac83ef2ccc097cb4905b22cda060cb491a06322428f8bce815f0b5c16c8b28810308ec1209076800b0014467800503ee06149e28081015e2ba460d40af800a07dc0608081015e0f641318399030a4f1402d8387041604bc3aa41f7800a233c11280c101020014057805b03ee362c73f8dd31836386470e961d0796480c4db81b7165a27d495d8e6883ef001404083d90182542c0fb8a7114f237fa0fbc05b000a02041128299070e03041ec950b02c21f8418584231aba293492683cb08a249ac4db8945240616a41aa87a10602295c57f81f714c90c2e00282250182020402d829907b2542c21289e514f2230a14ccc19179a2df45d283cb13b649aa112c0c1010200140578a9f07b2542c53c820bac8a3072060c081000a0f640578cfd19fe0304131839904c62d1c02d8cfb0b4a04bc64d83870f5a510c92b412f84c6138c19a8451051a179436b81628183001404080af00b6321c5a38cff19fa315c21288c4810300140458185015e02049e280c1025e06ae5748b4c825f0f641318399030a4f14045805b0bbe026c271833508a20a3436b8163025e2d2a060c185278a255a040c005011602bc1ec805b04de0ffc060809b06f208940408a391a0e323462e890d169a28ec6598e1d0b3a0f2cb0e908911da480c1dc8993136e23e42d487f7257a18f434588031002256a097c1c515cd020602d8005011602bc060809b06f248340ad812f038a02046588c8b084a316a040c3d91da60de402d80a7241a162c2c0857b241e0f64045950b0102284c56780bb11410206906816b03da022c0d5851f15ae02ec04041aba41a05ac0f683d92a1627949b78ad2825f1ff44ee8b3316762cdc1e584e1131104163ed921e81830014057808b147e0f64a858a7912ad026e4678386800b02bc00282630182026c1eb8399025e082c271833508a20a342f386d7020a3a9c0b1c7db0ffa06aa097d6491a9d026e61f83d707320c045a38cff19fa33ec04d85a5195a)))) (q (q (ReplayFast.packedGroup 6 0x48c44db8945037e1e843d584511fa62cfc984837f166506fe1f28b3b166248c44db89450fb616743f940f7837e03dc59841bf8b3a49fc18841af92662d5a0b1c04d069a382402687710bbe03343ed8005027a06bc0dd81bf099e1b7c3968163186e53dc22841bf809a03343b881af06a206ec3ac814108a20dfca20851f1d9e55a461d839b128a16a498481be8737177c4a7941329ee30da1a8c3e5037630ca1a6c0cd000a04f4199c05b0ee105ce3fe83be819b033474188bd1a1503360b98cff000a04f41d980cd0c5a0de40528d8d183a33fc9bd924d08a2006c60e8005027a068c6a782cd0fa23752132c0471d1905ce0b9826927f505ce0d781bb188e0f6400d8a3d25d901360268e5f0bee3382026c3d10dc20f440268cd90bfa006c002813d19b218b46f98379053211443e880a5069901361e8804d035e06ec66d8c390282114400d83e5000a04f43ed87fd077e022c3e88ca71902147c0528c5082831eac29c85df0b4a001409e810f04ca0d441ab939329220ccc276814102e64abc185816309961b8c1cd43bf875e0efa1e8cbf71682022c0d48b5e809b001409e875910da1c5c0268bfd07a244241d98b40809b1b6c3ac886d0eb2001409e804d05521b7c0d7852d0116337a026c04d0dc339740dd8cde809b00143ac8717221216943ed813d0ffa0ecc1d780a519b2314402681af0bbe1a3c6538c39172649e41e5929d13ea320a36dc0050eb21c5c436813d1cc21b7c88483b319c11a465ba8bef0d222e0236ccd6b26062392357c55521dd176e6688cf91a02341467385db27723852104c5ed04111aae1a9904c8d3b1884a7340e78036039a34ac6950d3a416a34ac27d050241ca345c2731f2d1a26002884a8aaf006c2ab4647855e089a321d061050241ea31ac1a90c5918c62c5857b252518b618d85908c4f0ebc1d28cc4899334a40dc8c38864b0aa4264800503720c9230fd3c71c4638b427c8e388c23070c38d93da8a0b06e4282460bac3630aa104d4e9041118262f7914d0abd064e7698ab1032624aa2ffce230372333a296c52d1aa21b8469f45fd834634e22fbc08b035235022f3c705027916de2db85e70bca17dc2fdc08b144517de2db85e70fca17922f5c1b913a1179e2f283a3837229aa0d3c1d703b20e8c0d345e58b6e0d3a146c1852ce500a614680288b77296450b808b035229022dbd50b000a04f40eb81d3081241322dad5db027916b66fe8599993a022c69181a91939164e0e38b38838b006c0748a65005e0d6c3da40c38372378c0458d1c8053412c09e4023838a2b9200dc0c3003628c47758a11004600a200dc01b0352006c04593828037006c84e4591875a03d2061cc49145900a62c989c28037006c0148591000a030c011c9f50045164e0e289d48b2328b40459581144915a61ec96348a8f166c9a8444b851245d21f3c495236e13121dfc7ad132d0d463ed869b132a1c82199c4ed0f5614e491f854702e6112c95742658fb656344a7414f87b2099209ec5931e2e04f42c98d130b26233c6ce413d8b2636ac1df8b97029e0d442c985691b321f7c68981b9171a0f9c1d88ed314fa2e44748813d243e0e8c4ca830111d20cca2b4cb97095636621dfc59306a2053c0dc8b8d1b563664689860b0ad216421a8c3bf0b2636745c8814f03722e345a981b706a22c0a2c9c14f01162d4a213c3cd084d0d461bf8350877f053c0dc83791719053e59a814f171a3afc0a78b8d0b32164c4678c63077e317a0a7c5b5185a58b40a78c770b2616d461696310b31053e2c985b5185a16641de889d172e31bc1f28c6306a20dfc630814f18e231cc2d695948b6b06345a9459998de31cc59a859907ca318c3ef859d0b6a31c42c981af185a16b41a885b720a62e5c1bf8d9718c116de2da8c710b5a164c63b8597121116d6639859918de0f9463185930de22e5c2ce85b718ee49ac4db894529fa16d22dbc59920162d4a2dac599014a16642c98c6f07ca2e2a2ccc59918dd16b62c984fd0a0e14346358c69242a319a2ccd6191719165e2ef94248b272b4436c8b348b2316440dc8c6c8b2311445c644d189a2135a2bfc9a704e60a04867456b9c5206e466c4563837233521b0c36706c20e622a5c1d7137914661cf835b2ce508fe77d8f7b047e3aa2271d12322661db489444e19aae06e462544d79e961d943b5912c89a31d8c3b69124886b022c07a43dd800a0f721f2c37d119e00145a984d1086a1bc446783e489a301344678770886b233c3dc404d86f20132208c7fd237d0136467800516a6233c02643ff8a521e3435291c086db14ec2f780bd29bd01361ff943b06da05f49fd804d00b70ebc02d440f9bde412a1ffc8cf000a2d4c1be83e5899e0f861728158836328740d843b99f3e465a1b6c5f724dd0d967538cfc86af167ca07434d9c1a37242128d7c869703cc8f34317835e2fea188cf2b18350b66286955685af2b5c0458b1285872cec0458bcc84d330740458b4e844b176c6d8422395ce022c5954221982e022c5a441f78b4a497a0dfd2fd186d06ce2d2938481af4e2c0d981af01ad06967fe90570a8a4182043c08728f905ee8b881f5005e0e7418b9120827f48dc1654139840e26cc1e58a7b24d226da083c10707960f3468d41079c36353a073c81103ea0e7a06bc1c515e901060208c56815f167c2d28cfa8103) (q (ReplayFast.packedGroup 6 0x2256137963c826f09bc09b488d84de37ea444c26f1c092206137897c90f309bc789487784de425a42ec26f25ed212e137918c904b09bc8da481b84de3e7a40cd4c70279203e1378de4901b09bc8e04803abaa04f2342c26f0d0920061378f1c8fff09bca52442984de10a223cc26f08f11f9613792b485db09bc17647e3a06604f23eed4f902791f4613794788f9309bca3a442b885604f21f5c3eb02791ee613791908f6f09bc76c47af84de3c2a3d3c26f27e91e9613793468f3709bca19479984de3a423c7c26f26951d6e137931e8eab09bc65a474b84de3dd23a4c26f27dd1d16137916a8e8309bc4b541f984de07e2396c26f0f1d1cae137919c8da309bc36846f98df204f2145c28b0279080e1378202850b0a1409e4289851204f2143c287027907ae0f5813c83ff09bc0ff41fb84de07ea383c70702791c5e13787168e3309bc38c40cb84de032a136c26f04d91c2e385813c8e2709bc389426384c604f205ac0b5027902ee05d813c84cf099c09e470f8e1e04f22d6c16d254d02fe05f813c85530f547d440cd99f216b473d8979000a04f454983b3182e0f2453f80cd0e2e0aa439083d907a11c8601f80471f8a05d480f40cd92f216b41e48a7f182e068c0028a0f093e025406645ad982e25e467c81a31a9206142d6871fa78a29fa2d6c9791b9e16b418d8005027a02941668d868b5b25e4002813d0b5a33e41d6896f01e91c6e1e18a048e1b206c01746d982be09cc1388ee48c3b0cfc1a0855c8ad33c7c64d445f82fa1a3c1e4436d8c5a315a0fec2730502432a064c00523ba15a422f80051016032419a9241200e47dc420886b0cb650040c880bd03fd032622f836d000a07f40fd80c90c3a005c18c93ce8ad3117c002880b07320e7c19a80c888bf0014204960f171e0d0419a8015107600141eb8db725e910e6aee81451d9d109e405856886db00141b6837919690db600291dd24f63e341bc8e09000a4782153ca5d054d0d3605e83d0854f2bfc0458ace853347441534177806a05da0f3c005027a477c82580ab03da053a0e0d0f704fe41620bbcec903cd053e002929d119e06140a7417384263822082c95502b103de3678140819b3a046a58e7f253a001409e815d06f2385c60c8dd106fe10942114095809a03dc082837906da05cc04a80cd020a07045b2829908a205dca7b8d3682ef03343ed836d012a07045b28d2502e60a6422884271a2217bc0b085a5148a001409e83b30bda1ff408293090d2601d44cd899d24f2209448c88a9077a1e84386817729320d3409d8d430abe10e422f442786fe04120e0c36d02e60254066810506fe001409e83b303462f345be83cd084e1b640e0845113261e849848fd317d505ce04a80cd06da1ff40828b47187e16941bf8c5702e632b41e692c3209e49e43d084510d263f4c667417386f2041204ac105253a0de404a837f00810256002813d06da0ecc06693c108120254228950b02e50db60828005027a0d9494e837f1ba60b346c5401b80360db22a5c01b0a9505ee00d817a81f3006c07c40fd803603f2141c01b05051c5600d87dc8e0b006c3e843b580360ed203cc01b00f1107600d841c8df7006c3a446e380362282370c01b10311b6e00d92b281cb006c07246ad80364f5210ac01b042902e600d80b88d4f006c5d1463780365502318c01b2b8517f600d885c8bef006c3ff45e1803620322d5c01b29c1164600d94cc8a73006c954452d80364b2228fc01b12590bb600d82ec89a7006c90944cb803653ca215c01b29410fae00d936e82df006c0b743df80364b6a0fac01b03e90f4600d8a64879f006c4ae43bf80361a9a1cdc01b120d0d4600d927c8623006c9244265803648a2112c01b2325082600d91708367006c3cc41af803626420bcc01b22e5058e00d91488283006c31b402f803600ba082c105019a001409e8163028105ce00d83d9241a29942bd826482c70d24002813d02ba2d1c64d8179036630fc1e5929d190d0416002813d02c605745a38105193505761d980f4820b006c06681630b6e001409e862d195a041461f80bd07bd041600d87ad0b4a40a438e8005027a0ebc0828995122a208c36b91d719f214a43c388790b56264c04a845103660ef42db87db02ba0f3c643956919ca48ac6678fd329c21a8c9eb4163800a04f40a0ccfd0b22380207bc0f7009a05041ec801b000a04f4066808b07ca058c2db87db0d5a29940b98ca1169a33ac112920d253a3b4c228857b191a033c2f7842b13520f2c269863119a505ce0668005027a0f9402d930a82c71f6c65981731921050600d83e501ee022c2ce804d019a4a741ec86ad028232cc50f8c7b19522994394870d2051050600d80f7009a03341ec929d06fe022c2ce81af028249ac4db894526761c34a858a648283006c02680cd01ee022c1f2929d07b20dfc0d785df0d5a058c3ed83cb142e320c625920d14ca2e4c060857b02824adc22841bfa4d623cc16041af800a04f464682cd18b9058e94e83e50116167459d8b4d166e0d7c4db894507b2006c4e88a650e1a4a0207bc04d02c606fc06683e501ee06bc18881a9000a04f41d98145251a0f945ac89d70bc2001409e87a10e1a3f4c5ae8209099e0d341f59413129e0dfc4a2930902b10d3600d85290bde14eca0c41bf809a03340b183e501ee06bc59d8b4d1662) (ReplayFast.packedGroup 6 0x41a37ac2370de92576314895c8b3300dc2cc493d81d62c3a313c3ad0c4d20560ea893c81ef075c07b42b98ef20ae21f4c3e92a1608241ce8815062a05024bec1d90f2e05024bcc04905161304065448f84ea123a4b9c2371cdd239600288e4826f150409b47eb8fd6008a4b5d53d090a1a8c269496580d204a24b0c5c1240d257e0af827304ea3d320a9c153068d257631286192a05256e0dc83b3075a379a255c31b095501c6038802e92af19e44b0495387d23ea249fc93f1de20a04772493f84fa09fc7a6490b9e1e3c5440f8f028d9b17342e5890b1d423d2200fd159003e376a30ad4f51661184e796838a860f0c1c13f82811f310c1e7d0827d1f890c1632d86cc84c3022c626400fa34a18541828307001e184c130493d814e01a4017468380ae1a0c28b43a183ea0e8249dccc31c761c8c699493783723202499c3ed10dd242e7b88f6f0bad2136b0893fa907f02540be40f78ce603da3f4c5230d591d3e705808b1949136e58b808b15b1127626d849c8e4738ec0458cc28dc30a5493991528c3f187c3b2876b226d187e893875f2251182e843829d21a116b630285ac8b632dec65d4411998e331465c8cbf082232ea270c4e10a0a182a1ecc35d06b60b12164c3d905910dde3f483768b3719cc33c82c48b2f4a74308456384ca558a249c7590a0e13f42b1849289c334440d68d6e89a3187c0dc84f8892754c427e8e26888734bc69584fd1a610f661b182c68607001427042d58a723154017428d8d9e09b2097c1f1051a04bc28e80f109262a94632858b08864d3c3a786cb19e620a2097c1f1051a1d4c077812f011606e41ec8e2d107e38fc3fe802303a606141f780b72afa067c40a86e117be28ac2bd874d00a2010c2d886732b52388a146c3d909a207c4011812f0372022c71f828d107e442c1d980be851b1c743918cd71c5904be0f88023025e1c7466b929d0fd506861e18932825f4a740f8802307b204bc64782dd198d04be41f81f1004613441ec828d034232fc63e82d5025e1d4c65d84fd0b2e44a42cd8527196d04be65f80230a3a03c4aa78493025e3f5ca0d8cb7017e143418194308b2f177c3fe84fd0c0e4be44a542d58b1605b45528b3d194a32ec2cf83cb0fc213f42cb41a1907e1ff40f8802309a20f640c281a10b1605b455289370bbe0b7459b8c8318f6167c27e938c834324ec01181a11296071c2ef9217167e149c16d875312162d0a0d0c7fd1ad621344f683bd0342033c07882d5190524ee65f893780460b74643490b89fa44a241fc3d9051a0ffc4858cfc851b02fc268828d101624da146c83f0be61344405828c926f197c3ec9260851b20f419d828c907f4a7441f4935830a0fbc9e7483f8be613444058791107d0f660e983d906991346268893503e20324436493589a20dfc20481d307a2304400a814e9267491c51544f99266339427c8cce9267143427e8cca8e3f14e40cc44d7997a022c71944d183e221c224ac4d10ed2135a1f3c623092a0f7a0f8c0bf016e14a40e981f1009214e41f381991cee1cac5334061a17604a48e580610aad0f9e29480b707cd1b3632a878687cf42ecb3f41f187ce130c0f843e787ce03a40e985db0aad0ffe0dc808b1c790f9e05f81f10b8614a440691b90c3619541ff878683e302fc0f886cd002e1c7c0c0854101e203bc29481d30c0a1cac0ff83e70c3219543c3878d12660f4238fc65b03fe1c1a366c1d301d2155a0f8c71f03e214a4128878683e3038c07481d303e21b32443c88719fd24be0e38b3e8d9b1c7c366892f0ba602fc1ffc0f101de03a40e983ff0aae20340b38619033624ce42c8756925f14a405f887d90361312366c0e90d9a1b2c414471f8fb2038c07481d303e307c438f48298c0a4fac0e985568e3f00bc2edc33f066a1ed22ccc63f08b208e2213c4270991133e264856b084f06a40da8cb8876f0edc71e4221818208845b3425b936e480c38d402387ea03341f28bcf10fa2d240b0802308a234145198d01099e096c64483cb084e264c4a5887f10521a1c2768a7f13ea0f6490685db07a215ec2c5965e884f0f945e787e111da35ac1aa901b2579096e54284ce804721f468283f5019a00140118599018231043028d0100b6340c1ec8185101657cc1cf871f100103060c683c880470f24011887d07ea033468283e51a02061453f837f278a030462c402387ea033443e87c70be22d24302853b000a109c8aa825b253a008a43ec0cd01160f221fac84906e70dcc66043b587ea0ed2424c87d019909be13791dc882709bc209430384de0c0a34ec26f1091152e137869c827b152c09e43ff84de0ffa1dcc26f0771103e137840e82f705ec09e492d968a04f2002c005027907a60f4813c8d8309bc360491984de289a489c26f25d5180613786008917122c09e491184de38d2486c26f24d9242613795f8804f09bc013407784de01da12dc26f04b509e61378278920f09bc76548ff84de3c2247cc26f213523de1378dea91e709bc8a147f584de1fd2474cfbb02792326464813c91cb3c6c09e40b9817204f2471c26f244523867a0813c91bf09bc6db48d59b0604f2462c26f2a4d230e1378998917f09bcb3e48bd84de596a45bc26f1e4122c613793f2915f09bc91948ad84de3b0a454c26f267922961378d9a8cbf09bc32f48a184de57ba44ec26f2399))) (q (ReplayFast.packedGroup 6 0x74c0eb80288b9b12f438b45cb848a26022dec22117b613cc5ec459188ba07060e0828104fa41ba2bace87012103e607c8dda8ae70124489450f8ce22b3a274c1d704d6158a219c59128d1108e1f79034864f0c9c2878e2084c309846b743e9a1fa3b1487743e18156032a1edc04902890e1e344840a86db1b3c361802886cb2aac1b2932b15590d96561808b15550cb602f802e858b0b144e581a913810b164e289cb01162702150c63b0cd6123a068c53b01a209a698080510cc20514134415f852a3c0408880551d722342068c0d10866057a068c0d11f0906f6002861082bf53b4068857d0ae6057c00291b9101a1954243808f0f65057e024857d0ae6057c0ed848682bf093c2be85732132120409380d100921eccaae815f03a615d422485cf0a82080430c81bd13023ad4318800a837b1f648ea81bd0092080431c85cd0b7a21041b282a10eb205741b6832d1db60b14755436d9e9a0b1475b42a18a760a820dec5cd0b7a21042e7853b1e923b5c7bb8f650d9a0cb40de43659f021da41628ec6854337841508df8858b1af42e785bd1e02234c44286e912161b3411b960681a3034425e82c50a4e2c6c4af42c5800a09a2068c5cb0afa16f42b984c50906034424042698b9e17342e585810b7a184445c819901d220a2101c77106c90516002820306fe07fa082c67d02fa1eb41b2402d800a00b401f87b3121222dc082967b08120f440134105800a00b448487e6805b00140a283dd0d3a00b432b87190d92453419c8105000a05141ee869d005a195c38c86c9229a0de41a18268805b051400287b32cf600b402388c30896545c8268004820b0f6c1cc402d828a0f7416280050d821ecc3ac967b021e22dc458836d06f208a40828a5304d20f6c434944901ce17f4016884b0eea00c431c85d9279609dc22d823884d300140a283dd0d8222c416282290f6659ec45b904d1d36009c3c084db12aa4a743568423058609a45bc8b7d16ee4df4a3f8b70820b00140a283dd0d8222c4162837904521ecc34e967b116e1e44364929d0282193c082436dacf600141c3943b02ba0f94467831f06ba0f843c8839507d2193c4aa836c87c300144d3904c858b001434e967b117a0dfc052837d0e8a0c642744145acf6001438b814506fe02343a285f12906571482888311b51051600287170f660b1409181450f2225bc94d802307c200120a2c6ab000a1ecc1628123115a1c5cb3d88b10b8e1b64348882f106e22a40a24691800a59ec36c85c70d561ecc1628123115a1c5c45e88b1028a377c023833713624bd20a2c0052796136c1108691028a50244d04145870e08a43778955166605145be46ab8f720012162c005115a259c00287170f661aac3e0840b2cf620c4094932701e21e4416246abacf6001420486aa8f830014b3d87b30252230c025848508ba09dc3c882b1253a0412345c31f1c11176613e868a8b3709f477c454b868e0c7c0ae44db8a9609f426d81750d15152e2a5859b02ea59da2cdc2711f5d152e7fe81751f3106960d2827d09b605d47d185451f35136e1398ff8887309cc0af43d984e63cea154c4db0015035e3e8887c804f001401483d91062035c43482a9004e1b0424f8317907e0642154c02907b2195c41887cb0f2e26a2013c0050052035c43483d910621b642e382a90a961f040138317093e18dc04a8438862f00a400285c70db20f6441880d7055221a432b87a10dae1c648db85d9062e166cb2583651ebe05f22cdc3bd2af50c5e01483d9106200142e386d90552195c38c91b70bb21e8436b817d0b3a0c5c71b8770862f035c43493fa809b013418b4027800a1ecc3e08005004e18da2a5c657229a4c848bf869c855306442a5802907b220c406b80050cae1c64a44831b01521df406588b1007e0294154822902090c5e72d83171a79152e06b886900520f6441889a48873292451a81a91529035e01483d90cae20c400286d90b8e152c38b8911085a035c21c914b0b56203a21cc02907b220c40028717097a09dc9e5876d0791035e002802907b220c438b84bd04ee1f9436289110a121b642e388a5101e210c8a593cb0eda035a216c509236e238c828882d22fd0f660c882c5805200141ec842d0812029416285092b8a05644d093cb12ce166c21c42c590d221ac4d28005005221ac3b989a7085a0de41ec80a508121b044588229206a0b14ae28159087300141668438885b102421689a69363142438b882d1189269e1ec8e088a1320d42618716834b142413881a487b300142e3802907b222f424f89a9026e20b44d349a988120e624d3c811107d0f6618d8ddf063e0c6c6ef84090052001481a95c5011a056417282cd269a0f2421c877307b1269624f883e9343117c0ac40fd982203f41e7499f963a051456d499d90022a24368819291df23bc2af492b92562a2429c41ab95d206ac0458c1a80e316042be854100e1266e3d98add098602a48a0882d11c526664008390932f1b2432d87189323164c649498b81562432226c4bd0f6505760ae810f1621030e2c980c282bb164c0ae80c38186324a1eac4f1253d057656a86f1000a0f54434898b089a0574700498b99360f9498543d5881602941ea838692bb2034826420992ba0822059c0b31bae00a24c4c6c920a1164e0dc859319350f9e30d83e68a33202c28c41078692) (q (ReplayFast.packedGroup 6 0x1d40d5802700b602ac0c983e30b9e0a0c94e800504de17042ea880b1026066c0ce857b111229b43e5865112aa0a9a137c0810356009c8034193800a1b44803408180b606ac002830703262044405826f0f420644436817d03b20c5c0ac82030bd20202137c075035602ac00280270326202c408826f068e13d44d28047000a0f8403a426f80b6064c405881110da02540ae42238de204a20c9c15900b606ac0028307081224fc7798027248206440be822310d221ac0ec817f0406127c2f488a903261e84040c0811356251412087f08103208c41083b30ffa0202111c223000906ae0d5840900ea016c2e78f85069a2c6a0d5c07500b60bcc064c00504de032445791b91f0a06ac24f8451062e05640be820310d2117c3d58f5507910bce02d800506fe197c1794107820e4fec76787251099041e0838cac85e700141bf881b011a02943e080950be2472440587fe812b05f40c88005020a080c9ba809485db1b3c52f42e384e63eda03ac05b0052001403a82d78682197a0f3c0a70eb603a401741dd84e6404a0ecc00510d605fc372820283631dac3b490f4834b43f47f89091023e1bd2099d0fd0ec6441203ac05b000a04cc45e81a5005210241ed866103620dfc03a41b1a06a06c2099c1a500b600a402480050bde076440d8429036204cc4d441d9834a016c01481ab87b60cfc30741a5811a01d602d8029009200140fd83351351016e03a805b135104d6024865b133501d603a83532cf61b243c881d7005a127c02d8135069a064c418852d107d064e1a3868a82ff21a4360413586a659ec3c880ab005a12f426184c1000a2b7448681911da647b443b857b0b1629b4241808d054e551c3be895480eb075c1a9804712561e44055802d097a130c260805b000a13d409a882b073a0d0c1bf966d03ea0564a7d834b1fa63f2c09484fb0af251a403a8222826b127c408880b107d046e03494a280eb1df43b984470c6d016e0138335000a009c016805b0eaa1f44b01808c80b71d2c3cb833b10621f4c40d8608804f009c02d8831067245b202dc075004e102419c813500b6001449f8ef300521e5c9068397072a373448c81c102360c6489f889503ce0f249a685ef02fe210c2ac84f90af21db434a865105da18b40dd82f28237009c09a920d00b6001449f8ef306fa43544d0869480eb009c02d8005127e3bcc01488bd1212469c1ae88cf06fa0d640ac405b804e21a44358029000a04d419c815d241a080c1d78191000a02ac19c948904da1e5c3e68651107e127c45e8909234e532c33d8158809b0e5c8bf4027809a00b401385ef2b8a0cdc6f64027809a0764204808d00b6009c3c88075061e0c4c9a64075805a064405e8159097a00142ab834b0252018c16587730445016e2048c1129f60234002804d005a07641a68077252e12f426084b5098611441538075023629fc3be867b03260e5c13b81a500b6176208dc0050eb2104c4364075809a00b40ec834d000a21ac1728a7e80b7046c1b2404d83b2016c19b837f06f2102403a81ab05ae01341e8804b11dd0136002830708120de41bf8075005202ac0ac82e3019622c402586332392080c0ee86b32bb221a402686e5047608d482042e386fe00140ac817d093e17bca7b9155012a077443486b285af0dfc0148005007e21e448483d1093e17bca7b817d22aa157c04a9617029f26840a741ab8052001422882d7069a24240d542d7800a03040be81590f560b5c10140c18182527216bc00510d6088e17283c8835700a4002834d253a0f444ce804b241a3b4c4fa85f50af6162c091886b0906164203ac02901560014207890d0322292c025830711de114403a9155035604640c8836505ae088c0ba93a480eb001401480ab121a0c1c207804b03221ecc2e184bb033607042bd858b0236120c1b28075133d077618382410d29030613f864280b737b402d80c10321053e35986948183016c588800500b6103c025840911de02342288a4b000a077432182e30f62088a02dc409005202ac0f3833322aa053c00287c10182080c9fd805b02f90cce00281e708121ee43e080c127f60f949a6817d0be20cca060c0050f821024832862d19fe30fc1e680c119591f06002886710d2080c08294eb07910306002837d02b2077432182e5020a21ac06047b9805202ac0a7cc11029d079e05281e71c111dc602483d10eb5132e88a84ca8d9b1b343b4875f22211b36366910e8d7b1af44b945b185861d3c63e85b1198d0b0e0e38887166e2d0c5bd82c288af1c7422b4745893600ba10cc5f70431098613082c28e0b022c65e46f18f321e1a374c05708b200dc2cc807b05a6303c44546cd8ec6444a360c6f101291ab659e808b17bd09860e38a2a840f098454e808b040d182e3058297052242921bbc3f906ed1aae7ed84e88d3b23d428384c88d2314ccb1085348d13304445c41ed800a16dc0f6920d12561c146ef857b1d1a1eca1bbc16d06ed19f66528cc3148632da282c02b189a09842824207994a081c63e4671838e0332313c95b0c4e2642325c1b905d220e2318c2b70f49055e0aa80ab03f217bc023957102ae20442eb882b07e22002108c3490421088611080cd0182071c698452d8cae0a24446856282a714b485d402b9ade06e462b401983b2006401581528bfb192c326911685d70bac17482a88b9f) (ReplayFast.packedGroup 6 0x43c03d88931286025c87e8599077608e4877905d0c7a478c1a09106812f043c88487770d064412044c1a521fa0bfc044812905960a4435486a525e243bc87b8fc508aa00a482e822d021e0d340dc84050496438c84882b500ae1d0c63f4089834a43f435480890106025a0d2c29105961d640878687034a3fc4111837d223e0926124909086fb242401442238d0e06947f88291005202ac1658fc504ae088c39691050aaa43bc1a9c04b0195088e34381a51fe20154148905d006a08b43ac810f1b3e017445a90f711b2392c884877b2209069614880290242048c12b878704461fb40d283630627101487142ff8f064422148c759021e0bfc14290b3049e3f141168251048643f4848866b00ae0a448dd42ff85fe093c7e242ff85fe09443ac810f06a643f4989831286a70d4c7f84359852a0d6217fc25105961d6408782cf0626084687e822d0cd616644a490ef118e46ac40d894308920d0434b863d220d06961a682510eb2043c11682ff11b647641a681eb008e43f40d282111f8906960938121048a06921a6c5cf045a1d64087905d005202ac1be90fd0c820e748b280351f8a17dc090834c873b0df487e802901560b2c48480cb06a63f1412b804b1fe21cb487783978aaa44121bec02920ba08b41658759021e1a9435492f121de193401e916512123f141a98ff122121ddc3c1910521ee0a8c22a835985fa5154a884353845a0b2c3ac810f06a60bfc46d919906b241740e58e4d21de3f14a5590fd0d5258221acc3530eb2043c11682ff11b647641ac82cb1f090d6602382cb005239340f58fc504a243f4108c243070a0844848435385960d4c014804911850d4e11682cb0eb2043c3cc910506a6424458f89091f890d4e3a088cf01350b2e04d804705960d4c8848f4d06b10de601a90f70eb243f43c3845b0c8208e4396909086b302fc2948029025203bc4008f61082621ba1a9c0bf0a52026c44e85cf00c10d3685d809a859707c404d429fa122053614e89af0a2d026e45c8047804e442200dc74b0cae011c04d801b105e20dc14f88ad20a2053436485c711890aae05580a90b8e1b648bf429f803620bc418874b053e15040988f2922fd0a7e6ef922129f5006e04d874b003641340bec02710e5026e0be874b013641320bec0470556006a0a6c53f0db2075c3648140813720c43a5801b0b8e1b640be809b029905f641886570c561b1437988a90aa61f2a0a6c5b71062195c38c84c3096a1d2c00d86d90b8e011c0a087952282175c098802f06864b7204dc3432645006e32b81d70d92026c05587910e3212f425a84c3003614b427a849f10de1b04941817c8037075c05580470e9613d40a68215083a1f543c9853f0e96153c79480ab09ea075c00d80eb053d05360eb86250e72255c3e593230a76034c0a6839106960b2a19bc5f12be6144c2c283b90b8d0cce38185e70092032c05483dd0fb216143d98e7703a61bf406886a91c26023c29593f7161a209421f8350865b1e043ba877f024e43cc7fb9103221615547e4431da65e20746e082cd1ae10c5e3cc81288627090c84841a5834a43da04ec66b013a1a5a179c651083a25f41ce42a787660ffa14fc491025105e60bc8399030a0ff2141d1411219057e050815e84df4bfc2a3426b8a72472a10bce6d0fda39c2101c03f014e0cb20eccc1128990726aee8ecf037606a45aa41ab839247ca0c9c24f082905fe066808b1981056ead091330ebe44c20acc29f031e101468c41579ed61eca0a7c4af0939025e12a8096825b165c45c410582b61c6a02ec03500b9037e310862f0e22173a064c5792635029625c804b0f91026e32b809a804b009440086d1030e175a04dc6c90e25025665f867d19810206432883a80eb44743b4911880b7063c6984027800a01d4040898b0812020401f809500ea016c2e783d1004d002606f800901c1009e06480051212127c0be802702fe053a013c005004e3e3c484849f02b2049c0be817f08be1a5423b924109890256040805b000a093c12a8695012a026c093876d0381026e040805b049e00fc2078004812b020402d824f007e0014207808100b600fc20480750b9e00141e88909079205f424f817e811b3dcc7be408181360204002805b03560234052809501820414083c5f122a9025600280750356009c2048f8f012a020412580a5011a1a1c08381930136016c77985cf0ca204b4435880b0f7a03dc165812301e603ac0e0826b00360efc22e412d8f4200140be82030fe2265448a91d728e205fc1e44095820e064c04d808100ea016c0d580ab000a0c1c01386952996029412b8409011a0dfc3c782170e8204a40be812d10d221ac8a2852903b2080c04a95a7063a0ebc3578ff0825b00140138ef30b9e09ac920812d03da4552096c86d02ae04b498e41ed8f7a1f0c0a041078326026c040807500b606ac05580270b9e0014368826d0c4607b434a80a504ae1024046837f06fa1d04832839d045604a40be92dd116213b418f85290b561e84a4483c910ce041c316863503761ad20f6c00500ea016c0d580ab04da1b440408ef3004e1024920839d06fe023405281871bbe0c7ca44886b089e169c42187f48327064404dc08100ea06ac055802703260f8c046837f03d9020603a805b035602ac01385cf0102064c141804704de0d1c04d426f8102))))) (q (q (q (ReplayFast.packedGroup 6 0x364116805d1fe2016c8828109212219b4087808901c242ca084c0d90486042c0848fc501b208b404d805d1fe2016c88282a30022417401480350156051487e85550c8243bc6bd844908b643dc25c92f10c3609b400284a0828b042c08380d88217036402d824b0265042606c805b049a091409980dc81b3026c02e8ff100b64414151801101b243f40998d5f047a08dc120905d21223f144ba80430c32051206cc09b00ba3fc402d910505460044084909102163f140ac822f20ba195402180d9028b0514250415982163f1404d805d1fe2016c88282a30022357c01dc7650075042e02e8ff10136016c88282a3002208d48848027063a0c0a084c09b00ba3fc402d91050546004433c822723f23ad4376801d0c363f1482e802904da08ec1814107a0ba03747e28035045a016c8828011021e092c8488b1f0ce2019a06ec0290156173c02e80110bee442485d8027044103663b294a721ed022602d80890266094404bc7af0509022602e8ff100b64414a33866d021e3ccc04491d111ae093c4578fc500ba3fc402d91050546043c06c8128811301747f8805b220a519c8e888d7021e0a8c17e866d1e660044325405b8022022484880970dda43f404b8089212219fc02e8ff10022037409385cb12ea43dc884957d057a1db401390e3080a016a06ec09701124244024805d1fe2173c7e2824101ba0af487183cf080a063c88480270486343a06ec09700220224848821f21663f1402e812901ba01242e78ff10ea64424013885921c60f3c0ac40dd848201747f8805501420a5408784c70a42147406e91ab113243bc44780370ec1025e044909100521cb400280ab056602ec008875d0b9e01747f8826b02b2025c871408980ba3fc404481070212417401480bf02164e6c01a803d1f8a500c877410b880a442487182b705d90426083808900ba3fc400881091f8a04a411a8735050a43bc859803712b2222ca88844904a2258a084c0890022094c1734107811222bc01487a501374a7404d408980ba3fc487e810f011242cc11b866b01c30a940c6809a81b343f411b82f90b3243bc25c82110e55022602e8ff121fa004408780891f8a049c87b86f50eda212204bc8592211022603986cf00ba3fc474488c1116a04a40558089080a438c15b826d108e52ac82e4089815601747f88e8923a2235c11b829b021e0bd437490ef09720d4a02ec12300b9019e11a8057053a1a0202ec0892212009c87b801107ea1d943b6910521fa19cc085808921ee0044884802707ea1db487e86530eca441433985cf1e9a3d3c23a805d096621c4439885507be019c353405d811243dc0089109004e0fd43b2910510e2214c4398011004e0fd43b690fd0ca6012c9fb884102423f14013801110ea407c0ba805d0135022687b80890eda43f43b291050ce6442401385cf00223d3443888732352214c871840529ea025c07883d1262a02ec3b88028812f110c34e8a672c410226884801100ff009c1fa405d81e221440dc85bc8023025c7e2805d21de01fc87b8455021200dc0088089021e05ec7f880d901c2442206ccfc500aa43bc87b8455006e1d6487e84850f0e09040e89511051e0af4159873d1116438c8598d79112e02841ac83c701b1038602a87590eee3a7c882828f099a041ca88888b1126224444b893111ba038428a81b505f905ee03f810900220754044906d0f0e19e4ae082bb014e00a432a87af009205ea03fc05d21de025c7e28089021e14ac17f910921fa1dec22c863f220a09046ba8ed512d2224401386eb00fd042602e90ef012e3f1400880691fe2042417f910921fa1dec1cb40c9848208ec87e87af20b901760d2801101120174064878703a23ab497182b306ba0e62064c05d012e3f140d290fd0482012c00881d501120b2c2958123221246ac97880270052186427086470b0e06ba02ec0971f8a069487e824100220b2c3ac810f00a601a4037806d1fe20174295910923561dec82e9105006a22c41fb8d9e80bb3f1487e82411e9e43dc064905d00520de402e40c9a3564c04064897a834b00440448f4d1e9e08e423a8465034a1cdc74c41a585fe042604b89650021041e11d905d115e0a149d590b2812f049c00880630112025c3c38e9f051e345c33c90f7220a0b2c3ac810f02423fc426681070592191c8718405031e0becaf18008820f1edc1be40978022018c0ea8089059641b40e88ead1fe20af4159873f21c600a40248127076a43dc04b895303f5025e0c78405000a3bb2008c08905961d640879091012e3f1400890ef280643f4093878702423fc488f93130e561014014863121c50046848801121fa025c7e2810702423fc2083c2370c7e19ac04b8fc50eb23a2446389430d2e114c01dc12721ed004684880971f8a0b2c3ac810f00224174014822f02423fc4484829b0212072a008d091012e3f140e68759021e1edc84c8121050a3fc43ce90b30142016418d840d066a0cfc08390d3203e04ac01d88830022237445182fb0372052a083cf11067e4cc48834097846a02241658759021e069404b8449044643bc8d5905d047243f422d864121ee44243bd842f220a569c0918b1f004e3fc42028d5b21c6041c18d8933070508e6165960884471d64087859908aa43f417f90f6834b00dc01a803321de417480f86612951025e02b80890eb2) (q (ReplayFast.packedGroup 6 0x2f40054059a09a02ac0948adc80ab0014016904d0de60e1a029c15d0eaa006e86e801b2009011e01d8043807a11541398fb8807b09cc861403b84e6432201ac351044a21ba019c539243900c601882410dcd00c60188235212a1ddc84740319f921ddc7e1401f846e08bc82d401180b22c8a001d109004e0044001801f03722b8c00f80110006071c1b2401f8006004415440038062000c882866722121dec00884df27d214cc24f8449006641740149345057256fc3cc84b90462007a019c003220a2a8c333801100064414884877b27d212e49a29091014e364c87190b30526137c24f85cf00660fa47e281d9040500ce3338003220a031c08c8fc4806304547f8401f940643ba001c043003e000c01e8033006a1c743c382470f5d007e01990f70eca000c00f80350022090c5804003800600f401a801100921d6a001c0311f8a4244021803321ee1d9401e801f1fe250a401d86bf0006028c8594031a12200c41278034808700cc3334031853a00cc87b8765007a007c01a80110e5643bc0188117023a3fc47e288ff0ae648dc3d78639093e112404e90fc806300d401e872b21de00cc87b8765003e1c740088b010f0e0c143db81ff1f8a00c422a8682807b00cc87b801f006a0a148598765007a3fc408b943c807b00d401990f70eca007c38e80431f8a00f43c3824f000a27ea01ec03504a600f2021c035050a42cc14b86bf006643dc3b2801f023a0be446b91a504b900ce02380331f8a007c00881190a1e007c0198fc5023200d438e801104a2090c099909103862c7a019c047006a093c02a909100a6017c01990b3052e1afc01a8043003e1c7400881251a1a112423990fd026643bc31f809d12e6127c2b940559e9a3d3c235405380663d347a7805d1fe242cc14b86bf003e00d438e8011040a19b41638d65049e014a019c035050a00d4127803280a70b4457b40338066045444e8ff08067007c008850e803f014c7f8822d006a004400f8fc500aa044412080c9058a43f414288d50caa562c8598335203e073c05091f321a600cc033401f806a01240298ff1045a074c38e8011028e0264848823721fa025c23e857521ee007c5834053806a014c02d8fc480cf21ec466405b8092029c11680111e9a3d3c120823521fa424432a8a1b00d23a6440a86792b160dac1b481690d6211a48bc8a670189014e116803d806a004447e4035a0ba014c01a803d04763f1402f822d1e9a3d3c68690fd0466017201ec0290b9e00d402980111e9a3d3c03b803d2122016c10188151f8a1c8408c836480b7249c26e811b18220e341c887b5097644ea01ec03d00b6019c7e2405b806a417428b919500b5019e01e807700a6173c03390e3014e00a401a80111e9a3d3c33784dd072212ec9f34067877a10140338fc5040630449474077807a1f8a033c119065d00f60298029002200f415882b52122438c202889d1f8a046458f9109004e0baa01ed05d0022014c01a808921de00f405380291e9a3d3c3688077294606144678dcd0e82244c13c90910e423f1408c8066811312e40258912806b1c7402980351f8a022487b80290eca024c3c3809b0492014c87b80351f8a02243b280290126417487e803f00220a749708449081e144204dc011023e2c02049d0f7002209540499091053a047c8848af7004e0ad41898af881134174014823d045e43f40499090806b02240298029002200d48488103119e1d0201ac08900a6417411d90f7023a00d4008868308aa43bc025875a811300a482e823b21ee1d9408e809b21fa0a7c00290f7023a022204dc23b0a6d022600880890551014e82e8ff100520a8c0298fc5006a08ec04d90f7099a1d940518e4b11b6235c8cc8941297e50ba051d0f70eca3fc408880ab0e3a3d347a780a321221a0ca14845b08aa1adc87e90ef04da14c425f84b305ed028e87b87651fe21334088871d0022028caa787b281472c947868afc81373fc40298fc50222417411d803500aa00a4055801106ca026c05290ef0c9a155487e80a3212216e43418d5b1182112448284f521de004480f8143083e127c88487830a69028e7f880531f8a004401480a521de155487e811120ba08ec12580a305fe2c02051c0110eb2011c440409b822208ec02a82a30e3a016c45988b523a223642dc8e4b05ea42440998089880a156c871405ba956072c87e873521dd014e82e808900c6424411780530b72230445a805b007e00a405580110145022602d80890eb200fc01480ab1fe20a8c2e7905d002200bc04d90fd047a36cc877889501c1026e12a8d0c80b700a47f8871d002243dc08b84cd0136553c023805a813702ac00893e6811300a40558ff10e3a004404490f7022e13343b28b252a9e4f9a044c03f0e3a022406c824d0266026c00280dc81c316540e540dd9fe2004408a814881b30224116803f005202ac7f8905d0022424402c80d8811300fc01480ab1fe2417400880892122016411780d98b72230445a80a38136072c6d990ee8137004420740899fe2417438e8011014643f4099823d0ac10176235909080b72c540dc8ade807701641569476802301747f88011021e016c882809b01b208b4084909128ce230445a808920ba00a401d8fc504ae00d43418449020e02ac3b290f70e6a43bc227826d039500ee04480d900b6441401d80dc8113) (ReplayFast.packedGroup 6 0x1466241cf800a0e2a0e6c00510e1072e0028dba837b001463e41b5800a30d20b4c00516b5005e00294a9002e0804abc833502d207a20d7c95504ae00aa07fc0ff225500d601a8165830a009a0a2c035009605140f88026828f0014437414581522b7208bc0ef004d044e1d9817e806b045c01a872b022500d608b80350cc2044a01ac0050982045c25c81450b9e1a7c20e80050d3e00d42bf41458f1a1e1c429880b10dd045e2608117127e049629d8268822f001426084b3097e175c2c2881b1de5025600280d9028e0222040c0050d5a0d24308808b034a253c4a285a90f42020409f80951016031c92a80d90fd216c2040c0050d5a1f7c2ce894f128a1fdc2d4863d129635ac4768161089202040c380c7024a0f2cb0e89b302ca16cc42787290875020600286ad0fbe16744a789450fee1a1c2d487a1114e253448e81610c22022c0d781172ad614ac0a2808124c601dc65e86d701b21cc41ea41af800a1ab43ef859d129e25143fb86870b52253430881f70056023c0d7807705b615ec95141af800a184440287a1123a167404584fd035e32f40da8545037a53c420980be837b13f48b141b58056023c34d8549082e3e2490e41af8be2169c7e988410e02036436b8f68834b00142fd834e831b0014a1a4187800a331c0458e3e8303001471480d9084d05fe00283b682d70ea4001410b821604c6242808881430284098816a82f700141c2416b800a146a0b1d319011105661d2859282af24e43c0847a82a30014130874e82930954881414794e6106438241458b6e178203bc00500ee32ea0a1c0050d5904fe07083f32a16104c05d83d0826f196c3884131838e06e45a54089826e001409880891a4d04de09881b9125d04ce4c6816104b504c600285fe8057001409881b90056071c5994131800a1412096c77d0efe0412092c0051b7e022c63e411b800a21cc0004089800a022208bc00502fd045600f823d2071044e0028811101621bc04e410b84ee4f2c22d85d908f50426002812c81b7001406d410785024002082d0f31f92115487d410387de098c10488e081c3001430840dd800a0e0206cc0051972022c2b540d393fa141c4f940cd800a189a064c0051c3e141c2868e46812f001404b40c7800a165a062c005121e0106062929d008103160028cbf019a031416e896c81874604057c0050711010600280af0fb632fc0648ce512da3c644db89450fe61e8490188cf14560f140618687018e034c2c9804119de413c67e85b5168e3364160961d258a081462b8ccf011e23a2020c00512da211465f88e5008202fc2458cd9258a333a069c7db0fe61e849c287f919fa33bc2f888c88193031c00280f1069e472c85d816b07d5031e0028cbf035a0b3c47a8597190d03160028cbf019a0d3c07783ef033e30440b582e907d5030e00287db197e1fdc4c988ed1ad6031451583c3260642f467e80c3018e0cf2061c005197e1f6c3fb89931ad6031451583c3217a1c7494e946d018625b2057c0af168d031e077893507de0c04082819e818b001465f957d248e25b407880c38a9a3392052c00529e9002e00281d303ae002a050c0051275016e0028372804f22e4002c00507ae0282002c0a5000a009c055805b04d9009e01380050afe59ec052c0050142009c1eb80a3a5de026a050c0270815027600d809b813a026c831409d8502525204dc27f0005017e02f800304ea403a038c28105c5017e14081dc80bb1b7c001405b8c360f6a02cc3d91eb9014e2f9835100a61efc41e405386a2058c478401980b6002e014870900ba002c029861100b220c44168071097a130405e80b700be026c7e98485010a0064017409b80a6017401480590c22026c45c405f81a6150402f842c813712f413b80970662335a04cc541030210b204bc4d107e9024e391868d0113388c0458cb680ef06e40458e2c80e300a402c882d1062184402e800b01a6014c36c82ab017a45fc2db805f0aae01c435994bd0bee087433b82d5117101c641885b7105a017c37b8fd329f60d1c4388613182a0efa02fc0d3026204dc1a3400b80b200a4381800a80bb1c0c014400b80b6002c438405b804e0162005c00b10ce016682680528017201452a85b700a617cc01486d90dee1c2413280590016413441880c3017a180c8bf85b700b6155c0a886fb063e0e3c18c838310c624f4671405b826e04c418f400bab5e002a02cd5af001616dc0298029100a0aac05e86d90c0645fc1f694d10732039c0c3831502c619cc10c838a80ab02fc0de40538e1e00a2016d56121f5006e977801b005a055a00dc707209a3ca4033804d00a6006c0ae40538e0e4bbc82684b51e52130c029837f0dfe1bcc0eb84bd250a017a029c0550e0e41347948067009a016402940558e0e130c25e84b525de1bfc3798055209a075c7948067072202ac02d805d00bf1a64269405d8e7259644ab813e809b0e54026405ba50a134c0c385f71219016638384b50986015425e84c125de1bfc379805b00ba034c82681d70156017c0c3805906962b7202fc28f209a075c055849f0eb2147c269896b0e72255c02f807121f6418c7e490f32216044c84a407184fa3e94834907f20e2410c2008327163d019e2cd8f5880bf075c1c882b500e1017605e861080b71c1c8268055097a4bbc105887712ae161c157819f00b2))) (q (ReplayFast.packedGroup 6 0x28406288af1f310316001827f01120534044822d021e43ac87890570d72091c8458057053a2c7c18483ab037213dc06240318112000c018878304fe09d415b811d02a305344579056829b115445781c0823b09fc7c28f9880630224001827f023a00c2099c64f0efe149c82841178be64552088c1c31f92027408885731fed021e3ac80870ef6045c08781230a5214ac004808904ae46ac17182e70ae204cc0a68f331f1504ce29585290012095c8d580890f0204767c2800304ea05447d74117840e070c08e811702322c6c7d7411d810e070c3c080030ef61d64aae811d089204640994151a16211648564117810e12e4292808905c61dec173829d0ae2127c3c080030eb2096413a848f045e045c32290ec82673e9c7e18faf0c7609d435e411d811246ac29782e305ce131c35c85711ca63ebc14e92cf120209d4ad841178d7218ec02b89490756230442289470e66051a043c11d05b6021c058c035017d021e004825705b6021c5608978810f04a43c3871d0012095c16d91ab2602169c2448583010e3a74955812514c6012c05380b10daa032c0f58117021a0f440ca88590eae10d436591672be6154414981c50f6a0c040a88887046e0b0c67e8133168d047616d81c308da081c99482db08da029c4bc80030eb2127c01a8285045e047484690f5054242ba117cfa71f860a847d7420784ae00220e5c34105e1063e2039062822b1df4327898880c71dac03140d380ca140412e4065926e072a031c75f21f100c6183869508b2415a00fc01d014e0b2a004c0e1001200ac2e7811501a602d400f80310246009c09f95790a72018c0cc40318012173c015811500ca063c01383d10f0e216406980b50a72007c0a38031124a0664abc927a806300c41b180ae831f007c015811501a600242e78a1b031e04a401380e90bb60faa0c7c02b022a034c05a80090b9e063c29c8026831f007c0048027124a286c0cc813f0682018e93d8146803f019400f8783031d007e015811501a602d400485cf0cf6007c013892500c607c629c82ca831f00ac00485cf022a034c014818f124a02d40f7c26b004d06ae1658026831f19a4ae08128822b0194004803f009219ec33480290f065704b4040d38012034c08a88b10b9e00ac03280cb118602ac01491b912be1ebc0ff82330c32009c165857b0b1616340b681ef031e049c295877b01120b1c17182e1040d063e560848111d50456395804b01f70f8401440d380ca002407080bf016e02f42948027006a299c0f8802b0b9e00a429c8199113a2224334406581c200ac004800300b6019405080a50d1e034c7e1867b0362048c1728fef050a057c85840d3824e06c2032c02729621acc032803f0242021406982ca80cb52c403280490f5e286cb1c86ed016a19dc2ed82d480cb00ac00480650af6073408d86690cf226b44bb950124f60662032c06501a705b405740658056034c5038009005219a4ae08065033e0dd442b85f881a73b9411d8e9680cb181480a816d2afa03ea004c18f01c2002403280bf00560b9402d409782ca10b200fc01f022a423a032ce77001200fc11e805b0056049c0d582ef004e019485d81a520b20fac11780632119019602d802700ca17940d281c701a5019685d80b5024e00fc1f58539010a01940cc945b012d08f622580cb0a121c5c2e386d9105a4502108c13f039906ae0048e77005606ac44e8e4d0e1e05f20d5c1ab0cf5047e08f81191f81063e73b818f005606ae7598668831f39dc33d802a801300240154157a536009a004c7810efa1dcc73b867b001208f487a811f02ae070a004c77d1cee19ec00f87810ee6416482f905b2072047c0e181211fca0a8c00482e1051206ac82240098ee639dc82f878120b23f9426681c30efa416c0049045031e0a22004cfe50eb245444bf889b014a00220c7ce771fca1e44157929d20aa063c300821082af39dc015801f0eb20484093810f047a43fc87a8fef211e1334031815705d64f2c3c8929d004d0bae15182fb0512235c6e190b082af0a8c170840505124384858836323e61afc11488d30cc6405a096c12d02ad0b9e7e390f108b243fa171cfa72116116484742db890a11ec04442d18a5602220a0c69f02810b2e85d870c8593087c27e81f6858b02bc0f5817a857b10f4044429ba0f242520f4c1e903d604ec94a81ae8387070c14d416b8dbe05aa15dc4ed0a06058a15cc08b004d0ade85690af08aa114c7d790b10f6e1df401442b3814a06d2158c13f004d016e424805a854f1a4c0fe4005800a0a9a0bcc00502f1024e0028092855b001419b42ab800a1a22154c0052a25081e0028206854b00142d8429f800a133a14dc00505510a5e002874e852b00144c84293800a1042148c0050c2909e600284d684ef0014264426d800a23d20d0c005034109a600288aa84cb00142494261800a15aa0f4c00503d10976002896c84b700145154253800a28a2126c0050b5d05c600281708493001420d4245800a12b2120c0050b4508e60028860846f0014a7841df800a077a11ac0051dfd08ce00285848463001447d4227800a45a2112c0051445088e0028a76844300144f7421f800a32ea10ec0051b7908660028bda842300146954209800a38b2101c0051c6508060028bde83f700145f341f7800a32fa0eec005194907660028b3c83a3) (q (ReplayFast.packedGroup 6 0x1a348244015802a02dc01e821d016e00f456080a9014e02b400d8e770fb2196c119955f11ee079c8db403d9582029c05b8015003a00ec49080890062006c37e878100b22574826803d014a025404b846108320a7a04bc01b030616044059140812b0d142bd81aa807700ec26087bb0096196445b80cb089602b40548ac10a56045201dc03b0c9e02540eb80ab0d92237c4058133025216243cd879901d613a404b80c10056082c3be81cc81831b240eb864f1c261a8415490510a7a3ca4353917e812f39dc3ec86a108660efa04ac03b115e193c2e386d9209a1df404b403b803612147c48123097a14ac45888ad012a202c01d81af0456028e0e48026812b121409181568077034401d407f897247d202fd13100873f7c22c911c807701243ec8233118900b619d8478803f455400dc03b0be600b400d85f12602017c03f803f0086074c27680cb012a0224047811d003e009a04ac5f30076047c00d8f85005a17c4980805f00fe0284127802b054e002203fc4ed006212140448f85029e07f202fc0430be6006c01687b709da0532021c5f30f6500ee00d865b106a17c42f99301005a16fc0248f851cee230c01d83330112093c0218030807713b402d885d09ce081a00dc02d09da17cc2df801b0136173c03080290f6622f44588909015600bc0188129060e012c0b2803b08aa01fc0448e13039d006e01684ed0be620d400d80a3209a1ecc484805b264e081a020c0890192140c130403b840e1e6407882bb053d00b62f98041004e017c0628041004e017c2f9883521f600b401d405f8be61ecc2f885c3024e048c0cc88f30286017c41a809525361e4204ac7bb006200f48268095115e3e2202fc0310be6047c41980c11f0a01c40ba805e818300c418380c100c205d4109832b020d047e2bf8f85013500b67c2802c818b03140e08f85050229ba020c5f30f660104174805a808317cc08f809d00823e1441b857e823f06e42f98835023e24247c2803100c20e9414a411f823e29bc14080c4823f049c03cc4070061010603c81b90be217cc04e883b260201247c28e770fb20ccc46181d1007a00ec2918775014a239c1bd824300820b1c08f41d1865a43ea03cc7a70be6219404e80491f0a22fc2bf935b106e01e41cd94690e5d01060508041027e33fa0bfc1d1037205fa0e8ccfd120607420c6c18d04a508be20390fa843b08f482642119fba08ec83b420980c606e459841f9a176009a039c061017e393401480ab0176173c0f7406180e60c1c01480ab121a227443c89090b9e0184013407380e6079604d81138562051a07dc1b9022503de0a380a280e701cc018893f005208cc405924503ca084404480fb02ca116422a8695038207e43e287bf229603dc33a820883f300a4055880b127e49ec929869103f2048c11740fb81f64c449294211805202ac49f82110096032c2598f61004d08460f28029015601cc49f8233042207e43cf821d090a091c3e280f70b1208261048d6109d208e44198998848f079441d81cd0826009a10ec029015607e43d98123043a08be1a3838d1da6009a10ec09b127e20cc0e68a8b004d0846405893f0466494c3e287bf042212bc29382159ec20642108c029101623c42f9893f0b9e299c262848507ce1b6c40086730ac607320f2c029101601cc01885cf03ca00d468a925502ca1f143df8211011248f4292953d042a2002108c45908aa1a543c181c083cb00a4055807300621ecc065804b02ca08440398031005202ac065804b02ca1ecc0e084550112384c01381e5015d0846295808908b21a543c1809a8413073404d4165850205920f3c57d01a22a3a0b2c27d20d5054622c8273050243020a7c45b08a63f3c13d8fb0823f0a9411b411d8b1615ec39587b70901044664181b9043901363f581b9049100c6018804d0096130432c87bb0f6622dc065844b015202b408a81111581045638b88ad06a20ab2088c031009a2484260852b022103962438088809b00c408e811f000201340e980490cb61f6411980270133142404c81e7025212f42e688b1019620b470882ca809b00c408f80010a1204740a8882d009a0b6c0d78123097a22c4456823d002a039436c85c7022a053c0b285d6822b1aec08a41c986c6067a08ac1090456491c0e440e5806204243c8404d823e00040188151106220b4284811d0012016c10481d7022a12f4072804d28c23b9c3b28f5281cb3d149d187651ea1013625a80bd0d921e440eb864f009a45fc1c886fb0d5649c407242098062047c0008151105a142402d86d90b8e006445484db014a0ba4031420784ca098427981c5841206e46724151823e046a0a6c0491582032a08fc11d006204b4044852b2a7a054470982db1d36027208ec1c3023e113401841118f020442018c03101c1035e2e2823301ad018e0a181688063000c0a6803100b606c403183170239031600181c104ea3e148574031829a00c401a80c5020a02740a88088818b0534018803505b6002470980c48063053401881c50f121e1c3548008838b0714014814d062d0716018814d02a21d24395415185b6384c3d7414d829a14a4295803181f600c404e8f850afd03ee02591ab01f505360008211004d04764578028818b00c400180c51f821dac02d40c58006022413f815080631d640048003006214a416d877704fe) (ReplayFast.packedGroup 6 0x3be07781c28107020c0e140f58242070a074c0e9038503b607681c281e303c40e140e381c6070a05ac0b5038502ee05d81c2816f02dc0e140eb8bd24b9a073c1d704d503860dc888681b309342b440d78bba0f5206ad50b01cd01fe025807e81a3265c14340cd87a6085a065c6410bf9032600580cc818b002c40140c180161c5a058c00b122102262448088815b120404440a98906022204dc471011102662398088812b149c04440938a420222047c4630111022e3548088810b023c04440778d460222039c47f011101c6237808880cf021404440598b4e0222029c4410111013610c81b9168501260fd81b9169d01162f58220808309c4370402d834207da011c3a90061001600282b9014a233c1364021830e0632002c005005a06e409f8186800b00b40dc8041034a01dc02281c3000a05fc01088450046002c29180f1051e02ec023c4ef0ece08d2002c02d037201140e18021108a008c14b83cb0fc2050c0b0808b102e12ac3fe9303084a05744da89b7005624544a288a72406001405081bf0b4a16a443f8355040a1e84343830103d100162f68817037200147b3882701b21b5c0978060808b06e401681b70285010601681b9028600b4045825b0e5200844228023005a06e43f083cb109e26dc4dc8945240624a4b0e802b008205fc00580a1036e21fc16081c30d0e081405f80d9261a0224709808f002a06ba020c02d108a205c1e587290fc2213c4dc8929051e06e40208089261a321406c81c3025e03dc05f4041805a008442280230082205c04584ab02ba1ff41e587290fc2213c4db92032c3a00ac4da8915051e06e402280d901aa3d9c24581c2808b4bec07040418e5202841858bca805b00b40dc826d037605a2016c1a300b10086013813f004202843ef802701161d640dc8187039a26cc39289b7137225144c3802d008a022402080930b42555c3f786d7064a1e8441d40458372009c0108187136626dc9018945014204e401583cb0eb2073405087df011606e41008161058216a443f8355040a1a1c0228213064203d2022c75901c2023c00088e900160012016c021004e06e40c389b3136e2514050808b005a08042d487a11fa609e47bc817f007b038400580be805b008401381b9030e26cc4db894501421f7c90d8088804b0ecc01840218372096c14b81a9041d005602893010cc24fdc0e581db23c646ac2d3812503a6005400582c5201200841b085190b9206240fa816f292d00860e9800b050e04f41338263150610fc74e821b02de1decaba92a6803706c40014019809a008a00ac0150036073a00ac019002a0114005892d0b6e002c04183eb024207e200dc019002a011400580731259006600a9403008a002c38582df2bfe4fdc23984670032038400d808f015d006e37785a7046614ec00585e706f61cdc015801b010a016c0108311007a2c82010c37b0056016c1228b210a0e179200dc00b13460244010842a803357fc233804505be006400586f90b6e07b42d3853b039e05ec04785ad032100662db85a70a76002c0bd842b2cca1b8c0134015808a19849fb93010396064a005c0190156002c00a890c8033002c00c803f002a00a400d87b315ba051424b923d0645006e00c895f004a002c00a801b03be00b44028282805b0734012c01900362a0a00fc77d0139006600580151316002c04a80988017007c00a800b0136019c3d984b50429002e00f8025002a006c0168831008e1ecc00580190e1212d43c881cd0c061d1c355839509a5011e00a86f70f6500b6405801f002a006c49f80291de600b436981010bad00b600f80291de624fc00d91551016009400a88a1005a00a40c881af030a0fbc3cd819c805b3bcc49f8029114207343a383f102020bca00fc02d004a00c400a80ad003e08cc02384390269011e056803100e2005408c81c2803f1f6432f801e805b005458d857f1cee012445f81d3002a07cc2bf87b3097a130437b8053008e1894044802d0909009600a80b10f662c6c05880a90062006c038802505ae2102058c0a9006201840ae83a5075a24fc00a81c30f6606440fb803526ae3d8403b88f909fe0702012c5cf100e202401281fd0ba2051491e8151011102b600a8b1a81531c0c04cc0150f65011e0238030812f3ecc229845b1f6100ee86290bf08aa3ed2016c655077e07fa012c65502821eba00ac015004a00ec0148049116200a42e7801b1016455401683a0807b01049ff82068077006c00a80251f0a3bcc49f8027021226644ce4025802a00940308341022d009605e80b7002a173c012889d03dd009600a80bd0076045c23c8ef3127e173c01285570036202c01e8129102a03ac0d78801114213143118f910162108201ec03102b202f400a80b70b9e048c1358e09075a0aca01dc015003600a432f9154804b02f400d8541002a045c23c8ef3004a054c01340158076005401f889d007a02dc0f7409583c2006201ec015007e032c22581e10036171c36c9141105a413200ac03b002a02ac08488de8077002c45b40158076248400a803d0e06032c024809d0efa1e04085403d807624840448031007a12f4023803b0112016c01e801901421a3405e801b097a035c3ec870901320cfc0528031115e0ba413981b50316404202cc291037205c201ec05b002a00ec01880cb115a012404480a1297a)))) (q (q (ReplayFast.packedGroup 6 0x12942538417103e04c405c80ec82434a6c0a2411d84de456a08dc01d07250456467801e8123041c048410b803a042a024c1590ace0122087d0f1053a422a085c18109e20572029c05301c903f63ac818481f71d6408740f98eb2360202dc0f900b503b6094805a80331d6400c40df8eb24f7a06ec75912e1035e093805a810f021c02d40d1825a016a064c7590235030e3ac813681831d6406f40bf8eb2030205ec7590eb902de3ac816881631d64af540ab8eb2567a051c759154d02763ac84b081371d64a4040998eb20dc204bc759252102563ac8e94811f1e0c02d408d8ef2016a045c77700b501fe39d805a80ef1d643a8406d8eb21d3202ac3a70fba05ca028d48b220500ee3d680a0803b036c00e403584c6030c1f88b0e806324e442c818321c1007600e80be800b00c4002401d803a042c02d810900a900c616e825c80470d6c06e401f814a047200ec03b003a008c05f808b00ee23fc00f8050804702fc036807e803b00ec05f806d003a01fc01187b7003e0702011c00b02fe00c4011813d028a50444a58d6b014a04744678413052e0d7c010401d807602dc05f80bd011a00d400e81170f6e007c2e78a670e3e009a00ec0bf001605fc44e8023003a03c4013408d80b602fc005817f0dbe00ec036808d0752000c32780b127bd023602d850d000900ee03680bf007601fe02d805585d20b4c0a2403b816e02fc0368035011a00ec44e80bf006a01b405b808d0076002c0bf80bd00aa01fc0418027217600bc0ea879d0b7500ee0188273007502363c8828d0f0d0156005817f0056015401182cd02890156005817f00aa002403fc3a902ca07ba038c067035501b6013806b81de4a6a02ac78d029a0272028c00b00c2032402e805b00120272027c44501da1392025c6590ca604d201ec1450e4e0572009c0db0026005404c809b000206ba009c015002614ec025802b0136023c04c807100023a3c04b401380aa012c00a8115012a026c04c8013007a507c090403d80aa012c00a80950026013c9cb941f2a12186493d858703aa012c0158015022a016c049809b011e026403880011d1e19ec01492d9016a45ec38f808d0b1e089c03586cc802701540258015012a000496c807f0146186411481d5002601b4a8e803d00a1015600a80950cba0154a3540a386d2028a02ac015009600ac08a809b011e026403880010a7601540be823f012f1cdc057404b8096005404c809b14c64b6405a81ee807b00a41c68188802b12e40258097007a005400084310cba152c0eb92d9071a0f3c0134097807a075c05080150002016c346804b0972360421891850cba03ec0b98347071a03f4013406b814a025a02ac7c7039d00f6000804b007a00a2028c34701b90056028804f016a00f400a405189724b6402784310c4207ba00ac0010972005201ec6590285005e0a2872500410056014804b015500060008017002a478c330803d237a051c121817b06ee009a01ec17d028e074c265817a803b054c27b815c8003036c05f801723c6036c00a817f02e608b40288661082e10c4042803d0002022c00e400182fe016c00083a702a60604952850701a2507486488cb225100f627681150126016c00083a7029e054c0c0815d0b3e503c36e891f01ad0076145878c802b00f400a401781b607ac02a93010cc201442188059046604940e580af0b86005c0e9802702da066c00e819906ce01ac017412180b605f40c3811a803b00740904189804e0aac1e780e90e29061e015817f01421a3ca45403b807604c204bc403023900ee04b803a830b016c0be84e283073ef422c90de804b0094164402d804a00b20b8c02504d105be012824082d30094ac24167804a08da0b2c0250449052e012814a82c3009463d415d804a087a0adc02519dd05660128b3682af00945a34153804a07da0a8c02503b9053e01281d88293009467f4145804a06f208ec025036901760bf80c900b9040e38e94d081f73ffc880902b065241d206ac4f3091a128c48d891d086e260ca96808881870fc406a40b9810a0022031c0c502fd009601281b90462018a020c0a504d900960dd81b9044600140d1826d0c0a05140bf80a10186009407d83b104c647b4467818507de084c211857b02ce0a5c3ee80b926c2080ca7f8103238d009606180a1028a06dc08e802500b6046c042868d0291009606181b9000a06dc08e81a304da05140bf80ef14d210d43ac8ff7045a0094831809d0082098c85c402583d6093c012411d837200140d1826d028a0472061c1b7034609b40dc800501de030a08ec17d028e1cf408e414d8cb6241a0a2c1b9034609b4062800481f7002c07d4143896e10c20a0c15b0f0a016a07cc73f01f1032e06581e2815b15ec2c580ac800b097400281f6827b0ecc1d481f6827302ec218409181e2045a039c06700e618a49ca8091015d02ae055860c812300fc0b780910169041e083805a826b12543c3805a82670af404980a8825f42f405041298f16115c056411d81de04741fd92ac824f04540984123822a016a090c0e3059504761fd80ef033d046615e84e4821f043c5274091821e024208bc1290385025604a81c28127024c0e1411585a2070a042c0850385019e03381c2817f02fc0e140bd817a070a085c5290385041e29181c28203048c0e140f7824e070a079c0f30385) (q (ReplayFast.packedGroup 6 0x6e004800f04aa1e8434380a10fe2265400d817302fe03241d3803302a601b402680ea80370024007825104960954116831b0686044c02f907d205e428c7ef805702ea01f2007c0090ca202ac06e8097008200ac06d853b264619e4119834100c201cc089820a8013036c007817f0142002404d87cf02e6017405d801b01ee040400980350052044c0a0403582fe024c08980368053026c02e94892646012401a8046803704d400d871d074e00cc03685e9011a02140988059082e022406a82bd02b9002605080db001e0d041bd80090052195c04c80a300d6023c07e810901ee040400981af045601bc24c80f500b2014a014c0db01420d04007837b001202ec05a80290072040407380268073003c06d80a106820dec0048029018202ec05a8339068604d408980270f6a00bc04181af019a02f2004c7a1001200cc0a887df0122054a007c02b039e02bc18d834306820ce41a480a1010e044c816907721b200e4095805f226202fc32b809900d6150c364814b219a003c44f405f82fe01b406840379272017c1d3806d0065005601b80630029002e32c809d011e058a004c00b005a05fa002c005001103f607e8008807b00f40044017802e0022082c61f001103ee0c3800881ab0354004401d803a10c207cc01d01f6002207ac009003a03e202ec05d0011006600c80088037006c00440df81be002206ec0dd001103be15d800880cb007403240ed803a0a7a074c009003a081a071c01d023d032606480088187002400e80c280eb01d400440c1801200740604025804a002205fc01d017e0022070c2d9001103664fc8008817b02f400440d79366002205bc0b70011034e8b7800881a300740b340b1803a02c400440c7a2460022055c009003a02aa05cd5570011028e004801d014502cea628008813b0274004409b8012007404d4099803a026400440a9801200743244097812e002204ac009003a0252053c01d1c9902467a38008811f002400e8ef6811b461c004408b8ec60022043c68f001101fe177800880f30b9400440778ed20022036c6dd001101ae00e8d63001101a6279800880c7140c004404f8eda0022026c5070011012e2858008809301dc004404780da0022022c76f001101064c78008807f1a3400440378a1a0022019c01d030100c616e8008805b007400480bf02d5005600e826080231ff4031400981b6009c004802d01ea304a004c02d008e069c02380790012048c05d8117014e00b4019802680130074008804700f200540248031008a437c87980d1011e022c08b803f001209441258029021e0ad40694031803a194c09c4015808e101c0238079006224e48818fc9002a116c1174031808e10140088079005a028401b86930056021c0208fbf05b60344018800304860b9c82b8a81020222d47f588d91c95010600a8041022e0afc3f6807f014e01a4467810c806f4ae4870801510b20102008c04700f200b44228417008a004402482db006224e406882e700061ae4050864500963f0c01b810100123fbc11682a30782021c46d8243233244f482d404b882e0b6c49c866508b21a4c00480870202090c7c58f9905465372024c407008d00460238407003a012420b8045005a211408280d121d23f240468003221604040528ff702be42e47c2855b0536004484a4049805a022c0508687003a0294a688a7d041e09dc13687df0bba0832022c405008d010600e804b027100b6022802d008100fe20390ea805b01142f2802d008e038c07780e904ba0b3c05d802f1822007401680e901c601142f2802f008e0524077825d078a03c40e28729025e26dc4dc80cf04c224a48ad848d09b215b42b28e4d086e480c4da869b007e01249ec831102b6178c2a484170142035c343854c809300740238045005a03bc0a4825d078a03c40e28729025e26dc90180cf04c226e4494915b091a136421b856d032e03a407185e5005e150426a84ed11860654726804902aa007430280590dc602a404486750ca600042a880b304be06ca024c7b506021c6c1ad825a807f1504302814902764f643da80d90602056c38d805906de096a016c04502920114035929b003a011c2f2803f038a00b4130825d017205fc3fe9307009a1a14063403f820e024401f8767009206642e9804e8173007402385e504c2002c05087db018e4b1405c81c4818f048c08b803f016a019c0f840b9812200fc05a826a80d70104022c01d008a059a026c123010a045a024c76705950116013806b008e012408380f1012242ec01f804d0a8e252c0e38d6b01c201140ac8ddb078a1c74097404d81e2041c02381190ba6126c1d1871e8093012402381c70099012602381c7004e031c024405b8c0e16740504047804e054c08a8151008e041c080815d00b6304c010405b803a06045bd8120808f00740a9814f0b3e05940c08115017203b40ae80f1012204fc85d803f00b6011a076c547129e245c4a6891d1296248c28085dd091a047498684a7019e1c7436b811724ea04d205cc01d02a6053c2cf81810bba04540a880ed02ba51ec4a789450142020405c85a900b205c205cc01d02a603b40c0814f0b3e0574a3d85dd022a054405c808102fd03b60b280f10122046485d803f00ce1d1205cc01d022a05443ef818102a617740ae810b091a51ec6669381129625343438923123a) (ReplayFast.packedGroup 5 0x1b1c05f80010cb6001c00e817f0012005c19f800c802f023c2ae85770af201640508113012a03e407a803f2266005c07984ea802b002c32d808f000e03f2005c0190016001c00a40198032001c00d81132205006e003817f003a006401280a10f5a002411680bf0036032c45991a50016044c4fb82892199009606d80190016001c0158113042203dc063401b8032001c08990768033022c00540158e3a02fc00980fc801b00ec0b9400b817e0a240038019002a002c006801b014200fc20390f48037036c00380f70226101c49c400d801602fc00c80db01760304003801d02fe009407b8101001a15ec02c80a10f5606b48e58460801b030407280530b1606aa005c0bf0032036c05a80bb01821b5c0bf8417002619643dd811b001601ac02c86c5021200c400d800c802b02fc06d80bb0182001c27680150236002c074401589da0054012c0bf01b602ec09880ad014e01c200cc01d017e1b5c0bf80330032023c32c80db004a01340a94025806617a4050816f006e25344a8891d130e206402280b9091a021c02c815d00560214099401981b600cc36b817f0032018c0a7815306ae25444c380e1014100660bf80330bd2001c05f801902ba00942468819123a253401b4019812603f2003c01d01461b5c0bf86870162193c36186c70212036c05080ab01be1eb4014817306f6001c012803d02a2053c022898510fd001e05886c3015202fc08480db02fe028c32786c90d8a1b1c06f801d01421eb43d480ab045a09541258029003205cc1bd87a30d6e1a1c0898006801b019408885e901a9001e8be885b10be1f5c1de802f016e48ec4c988ed031e078c00382c100620582003c66d116622ec14c861711223ee4003800d00f500660a38019005f41fc7f090a700ae05da014c09302c5008e0508113010e44d200ec01d132a00a4017817f01a217a400e894d132a00d42768063009603a4042800b004604c201ac17f006a05cc1d3803780b6054a01ac37b014258fc0ab85a904b500be0048113221900a601580b30141008e00e89950d0e1fc4050401d818202a405f8289122a247436b817f0012036c05d80b501a217a40758069003a20842768063082e1fec00d813101620db408486c701de04443058ef50add006e0428067005e07d41d0839f061e008a007c03100c900263d080090d0e19440bf80a10fe2265448e89150182003c06d801b0dae02fc04d809901460a241a1833906f6037c084817900b22584ad78559082e03b400ec5e90951006e004800f04a2079411687a10d0e05fc05087f1132a194405d801b01be007418686730a86044c02f810520fa447427680eb1e6d))) (q (ReplayFast.packedGroup 4 0x1342ee80812c7d002606d80f0800f03440a9804d0bba248c4a5805a8007053c01380d102a601342cf9367129635ac00181450022589406c815c8007035c467829680030004343817f0142000c01981530bd20134b1f9047199a25440a887db130e008408180d28007028400180010d0e001c0bf807f006200ac12a80c9074e01540b9800500ca0dec2ef804d208e0582001c001000e017400180790055000e12880608003000c003817f0012044c028800102fe0794027801301fd000607180008007001c0bf8009001a00cc036800b000600ac127800f013e028408980512272010c3d680590c3a05ca001c007001a0024116817f006601b400a80028017002c004800f045a001c00b400f800e05fc006803300da00242a1816f003900360038009001a006400d817f005a08b405087ab0046009403b802d220201540074025a23641ec897803f1405008e0bf80a10f5601b400ec1132271006e00c800902fe00ac05087ab0045006600680070012002c116801782fe02840898051007e01dc03a8003291e41f2005c009000e002a00ac11301f500360bf802d000e0024050800b03d605cc1d387ad000601dc880400b814205fc015808702260142003c007001602fc00e817f01421eb40b981eb00fe00aa003c01d02fe05bc00a800b0186) (q (ReplayFast.packedGroup 1 0xc0628158800700c40014007838e000e00f80d102a6002c001802107f23e0c0b6819f000e1c7406793e500120572005c00101a205440a9801f0142) (ReplayFast.packedGroup 0 0x30002001c01380c50009000e00080a50412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40633 : (runProg 6 (evenMask 217) (s40633,get4 s40633 0) p40633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [18] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h16 h24 h64 h70 h76 h78 h88 h92 h93 h94 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3117 45),Z7198,(R u1 Z3 1)⟩,⟨Z933,(R Z4108 u76 76),Z933,Z933⟩,⟨(R u24 Z1627 24),(R Z5036 u76 76),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5645 u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z167,Z3324,(R Z7488 u64 64),Z167⟩,⟨(R u24 Z1110 24),(R Z4604 u112 112),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1884,(R Z5107 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R (R Z5867 u112 112) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z346,Z3613,(R Z7789 u94 94),Z346⟩,⟨Z1254,Z4795,Z1254,Z1254⟩,⟨Z2060,(R (R Z5187 u78 78) u124 124),Z2060,Z2060⟩,⟨Z2773,Z6360,Z2773,Z2773⟩⟩,⟨⟨(R u109 Z657 109),Z3825,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R Z4949 u76 76) u124 124),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u107 Z2234 107),(R Z5398 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2880,Z6694,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3179 u64 64),(R Z7262 u94 94),(R u65 Z26 65)⟩,⟨Z981,(R Z4144 u78 78),Z981,Z981⟩,⟨Z1768,(R Z5052 u76 76),Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z5754,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3415,(R Z7560 u64 64),(R u1 Z206 1)⟩,⟨(R u24 Z1157 24),Z4713,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1955,(R Z5125 u78 78),Z1955,Z1955⟩,⟨Z2664,Z6012,Z2664,Z2664⟩⟩,⟨⟨(R u70 Z380 70),Z3677,Z7834,(R u70 Z380 70)⟩,⟨Z1314,(R Z4878 u112 112),Z1314,Z1314⟩,⟨Z2082,(R Z5242 u112 112),Z2082,Z2082⟩,⟨Z2792,Z6420,Z2792,Z2792⟩⟩,⟨⟨Z776,Z3866,Z776,Z776⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z4972 u76 76),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u43 Z2250 43),(R Z5483 u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2946,Z6789,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3209 u94 94),Z7407,(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z4198,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u107 Z1819 107),(R Z5069 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),Z5784,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 Z292 70),Z3500,Z7614,(R u70 Z292 70)⟩,⟨Z1194,(R Z4745 u76 76),Z1194,Z1194⟩,⟨(R u70 Z1988 70),(R Z5153 u78 78),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u49 Z2700 49),Z6152,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z474,Z3719,Z474,Z474⟩,⟨(R u92 Z1348 92),(R (R Z4913 u76 76) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5291,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,(R Z6572 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z793 16),(R Z3979 u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1578,(R Z4989 u76 76),Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z5547,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2982,(R Z6850 u94 94),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3262,(R Z7459 u94 94),(R u65 Z116 65)⟩,⟨(R Z1067 u29 29),Z4420,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1862,(R Z5089 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z5837,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z325,Z3553,(R Z7771 u94 94),Z325⟩,⟨(R u24 Z1212 24),(R Z4762 u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2038,(R Z5171 u78 78),Z2038,Z2038⟩,⟨Z2750,Z6298,Z2750,Z2750⟩⟩,⟨⟨(R u43 Z522 43),Z3774,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1390 92),(R Z4930 u76 76),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2210 43),Z5338,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2846,Z6608,Z2846,Z2846⟩⟩,⟨⟨Z904,(R Z4064 u76 76),Z904,Z904⟩,⟨Z1605,(R Z5017 u76 76),Z1605,Z1605⟩,⟨(R u45 Z2333 45),Z5611,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u43 Z3018 43),(R Z6882 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3139 109),Z7207,(R u1 Z8 1)⟩,⟨Z953,(R (R Z4112 u76 76) u124 124),Z953,Z953⟩,⟨(R u92 Z1658 92),(R Z5040 u76 76),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2490 49),(R Z5650 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3339,(R Z7531 u94 94),Z179⟩,⟨(R u70 Z1131 70),(R Z4656 u112 112),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1888,(R Z5111 u78 78),Z1888,Z1888⟩,⟨Z2633,Z5903,Z2633,Z2633⟩⟩,⟨⟨Z350,Z3637,(R (R Z7793 u64 64) u94 94),Z350⟩,⟨(R Z1279 u29 29),(R Z4821 u112 112),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2064,(R (R Z5191 u78 78) u124 124),Z2064,Z2064⟩,⟨Z2777,Z6376,Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3830,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R Z4953 u76 76),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u107 Z2238 107),(R (R Z5409 u112 112) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2890 u88 88),(R Z6712 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3184 u64 64),Z7270,(R u65 Z30 65)⟩,⟨Z986,(R Z4164 u78 78),Z986,Z986⟩,⟨Z1774,(R Z5056 u76 76),Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R Z5763 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3437,(R Z7566 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1163,Z4732,Z1163,Z1163⟩,⟨(R Z1968 u6 6),(R Z5131 u78 78),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2673,(R Z6028 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3684,(R Z7841 u64 64),(R (R Z404 u80 80) u88 88)⟩,⟨Z1324,(R Z4894 u112 112),Z1324,Z1324⟩,⟨Z2091,Z5269,Z2091,Z2091⟩,⟨Z2807,Z6428,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z781 16),Z3875,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1534,(R (R Z4976 u76 76) u124 124),Z1534,Z1534⟩,⟨(R u45 Z2297 45),(R Z5499 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2957,Z6800,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3232 u64 64),Z7418,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u92 Z1023 92),(R Z4242 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1837,(R Z5073 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z5792,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3517,(R Z7622 u64 64),(R (R u70 Z297 70) u78 78)⟩,⟨(R Z1198 u88 88),(R Z4749 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1999,(R Z5157 u78 78),Z1999,Z1999⟩,⟨(R u113 Z2714 113),(R Z6168 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,Z3756,Z483,Z483⟩,⟨Z1360,(R (R Z4917 u76 76) u78 78),Z1360,Z1360⟩,⟨Z2177,(R Z5303 u112 112),Z2177,Z2177⟩,⟨Z2832,(R Z6582 u94 94),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z797 16),Z4010,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1589,(R Z4995 u76 76),Z1589,Z1589⟩,⟨(R u109 Z2321 109),(R Z5561 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2992,(R (R Z6855 u64 64) u94 94),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3299,(R Z7467 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z4448,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1869,(R Z5094 u78 78),Z1869,Z1869⟩,⟨(R u49 Z2578 49),(R Z5845 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z3564,(R (R Z7775 u64 64) u94 94),Z331⟩,⟨(R u24 Z1216 24),(R Z4766 u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2047,(R (R Z5175 u78 78) u124 124),Z2047,Z2047⟩,⟨Z2756,Z6320,Z2756,Z2756⟩⟩,⟨⟨(R u107 Z554 107),Z3799,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1394 92),(R (R Z4934 u76 76) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2214 43),Z5348,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u24 Z2853 24),Z6648,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z908,(R Z4072 u76 76),Z908,Z908⟩,⟨(R u93 Z1609 93),(R Z5022 u76 76),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 Z2337 45),Z5617,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3044 107),(R Z7098 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),Z7222,(R u1 Z18 1)⟩,⟨Z960,(R Z4124 u78 78),Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5044 u76 76) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R Z5693 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3357,(R Z7535 u94 94),(R Z188 u76 76)⟩,⟨(R u24 Z1149 24),Z4692,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z1905 45),(R Z5115 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2647,Z5976,Z2647,Z2647⟩⟩,⟨⟨(R u24 Z359 24),Z3649,Z7809,(R u24 Z359 24)⟩,⟨(R u93 Z1287 93),(R Z4833 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,(R Z5203 u112 112),Z2069,Z2069⟩,⟨Z2781,Z6388,Z2781,Z2781⟩⟩,⟨⟨Z750,Z3854,Z750,Z750⟩,⟨(R u93 Z1506 93),(R (R Z4961 u76 76) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2242,Z5413,Z2242,Z2242⟩,⟨(R u49 Z2902 49),Z6762,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z35,Z3195,Z7290,Z35⟩,⟨Z992,(R (R Z4172 u78 78) u112 112),Z992,Z992⟩,⟨Z1780,(R Z5060 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z5773,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R Z7600 u94 94),(R u65 Z233 65)⟩,⟨Z1186,(R Z4736 u76 76),Z1186,Z1186⟩,⟨Z1975,(R (R Z5135 u78 78) u124 124),Z1975,Z1975⟩,⟨(R Z2678 u124 124),Z6118,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3696,(R Z7845 u64 64),(R u65 Z437 65)⟩,⟨(R Z1328 u28 28),(R (R Z4904 u76 76) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2099 u112 112),Z5273,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2816,Z6438,Z2816,Z2816⟩⟩,⟨⟨(R u16 Z785 16),Z3880,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1538,(R Z4981 u76 76),Z1538,Z1538⟩,⟨(R u45 Z2306 45),Z5504,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2962,Z6811,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3237,Z7442,(R u65 Z71 65)⟩,⟨(R u92 Z1030 92),Z4307,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1847,(R Z5080 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R (R Z5808 u112 112) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3524,Z7630,Z308⟩,⟨(R u24 Z1204 24),(R Z4753 u78 78),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2017,(R Z5161 u78 78),Z2017,Z2017⟩,⟨(R u113 Z2725 113),Z6202,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3761,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1381 u28 28),(R Z4921 u76 76),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2199,Z5308,Z2199,Z2199⟩,⟨Z2836,(R Z6590 u94 94),Z2836,Z2836⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4050 u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1593 u29 29),(R (R Z4999 u76 76) u124 124),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 Z2325 109),(R (R Z5578 u112 112) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2996 u124 124),(R Z6868 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3315 u112 112) u124 124),(R Z7478 u64 64),Z139⟩,⟨(R u24 Z1096 24),(R Z4496 u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1875,(R Z5098 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2591 49),(R Z5855 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z335,Z3578,(R Z7779 u94 94),Z335⟩,⟨(R u24 Z1220 24),Z4774,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2051,(R Z5179 u78 78),Z2051,Z2051⟩,⟨Z2762,Z6334,Z2762,Z2762⟩⟩,⟨⟨(R Z559 u76 76),Z3813,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1399,(R Z4938 u76 76),Z1399,Z1399⟩,⟨(R u43 Z2225 43),Z5378,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2867,Z6676,Z2867,Z2867⟩⟩,⟨⟨Z923,(R Z4084 u76 76),Z923,Z923⟩,⟨(R u93 Z1613 93),(R Z5027 u76 76),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u109 Z2361 109),Z5625,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7141 u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3163,(R Z7247 u64 64),(R u65 Z22 65)⟩,⟨Z970,(R Z4136 u78 78),Z970,Z970⟩,⟨Z1742,(R (R (R Z5048 u76 76) u112 112) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z5700 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3385,Z7543,(R Z192 u76 76)⟩,⟨(R u24 Z1153 24),(R Z4702 u112 112),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z1930 109),(R Z5121 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2653,(R Z5996 u94 94),Z2653,Z2653⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3656,(R Z7826 u64 64),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1304,Z4864,Z1304,Z1304⟩,⟨Z2076,Z5225,Z2076,Z2076⟩,⟨Z2785,(R Z6400 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z772 u80 80),Z3861,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z4965 u76 76),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u43 Z2246 43),(R Z5438 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2930 113),(R Z6784 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3205,(R Z7402 u94 94),(R u1 Z43 1)⟩,⟨Z999,(R Z4181 u78 78),Z999,Z999⟩,⟨(R u43 Z1789 43),(R Z5065 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z5779 u112 112),Z2522,Z2522⟩⟩,⟨⟨(R u70 Z283 70),Z3493,(R (R Z7604 u64 64) u94 94),(R u70 Z283 70)⟩,⟨Z1190,(R Z4741 u76 76),Z1190,Z1190⟩,⟨(R u70 Z1982 70),(R Z5149 u78 78),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u49 Z2682 49),(R Z6136 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3713,(R Z7851 u64 64),Z455⟩,⟨(R u92 Z1337 92),(R (R Z4908 u76 76) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5287 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2820,(R Z6446 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z789 16),Z3884,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1543 u29 29),(R Z4985 u76 76),(R Z1543 u29 29),(R Z1543 u29 29)⟩,⟨(R u45 Z2312 45),Z5522,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2971,(R Z6817 u64 64),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3246,(R Z7455 u94 94),(R u1 Z100 1)⟩,⟨Z1042,(R Z4402 u112 112),Z1042,Z1042⟩,⟨Z1853,(R Z5084 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R Z5828 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z321,Z3546,(R Z7726 u64 64),Z321⟩,⟨(R u24 Z1208 24),(R Z4758 u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2022,(R (R Z5167 u78 78) u112 112),Z2022,Z2022⟩,⟨Z2736,Z6216,Z2736,Z2736⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3767,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1385 u28 28),(R Z4925 u76 76),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2203,Z5332,Z2203,Z2203⟩,⟨Z2840,(R (R Z6598 u64 64) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4056 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1601 93),(R Z5013 u76 76),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2329,(R Z5593 u112 112),Z2329,Z2329⟩,⟨(R u43 Z3002 43),Z6872,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z163,Z3320,Z7483,Z163⟩,⟨Z1102,(R Z4572 u112 112),Z1102,Z1102⟩,⟨Z1880,(R Z5102 u78 78),Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R (R Z5863 u112 112) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z342,Z3601,(R Z7784 u94 94),Z342⟩,⟨(R u24 Z1224 24),Z4789,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2055,(R (R Z5183 u78 78) u112 112),Z2055,Z2055⟩,⟨Z2769,(R Z6346 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z618,Z3818,Z618,Z618⟩,⟨(R u92 Z1440 92),(R Z4945 u76 76),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2229 107),Z5389,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2872,Z6684,Z2872,Z2872⟩⟩,⟨⟨Z927,(R Z4098 u76 76),Z927,Z927⟩,⟨Z1617,(R Z5032 u76 76),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5639,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7189,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3119 45),Z7200,(R u1 Z4 1)⟩,⟨Z934,(R (R Z4109 u76 76) u124 124),Z934,Z934⟩,⟨(R u16 Z1628 16),(R (R Z5037 u76 76) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5646 u112 112),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z173,Z3325,(R Z7492 u94 94),Z173⟩,⟨(R Z1120 u6 6),Z4624,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1885,(R Z5108 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R Z5868 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z3620,(R (R Z7790 u64 64) u94 94),Z347⟩,⟨Z1258,(R Z4808 u112 112),Z1258,Z1258⟩,⟨Z2061,(R Z5188 u78 78),Z2061,Z2061⟩,⟨Z2774,(R Z6366 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u109 Z659 109),Z3827,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z4950 u76 76),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u107 Z2235 107),(R Z5403 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2883,Z6696,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3180 u64 64),(R Z7263 u94 94),(R u65 Z27 65)⟩,⟨Z983,(R Z4150 u78 78),Z983,Z983⟩,⟨Z1770,(R Z5053 u76 76),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z5756 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3417,(R Z7563 u64 64),(R u1 Z207 1)⟩,⟨(R u24 Z1158 24),Z4715,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1964,(R Z5126 u78 78),Z1964,Z1964⟩,⟨Z2666,Z6016,Z2666,Z2666⟩⟩,⟨⟨(R u70 Z383 70),Z3680,(R Z7836 u64 64),(R u70 Z383 70)⟩,⟨Z1315,Z4879,Z1315,Z1315⟩,⟨Z2085,Z5243,Z2085,Z2085⟩,⟨Z2795,Z6422,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z778 16),Z3868,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1518 93),(R Z4973 u76 76),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u43 Z2251 43),Z5484,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2947,Z6791,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3210 u94 94),(R Z7410 u64 64),(R u65 Z64 65)⟩,⟨(R u92 Z1017 92),Z4214,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u107 Z1827 107),(R (R Z5070 u78 78) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z5786 u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3501,(R Z7617 u64 64),(R (R u70 Z294 70) u78 78)⟩,⟨(R Z1195 u88 88),(R (R Z4746 u76 76) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u70 Z1989 70),(R (R Z5154 u78 78) u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2708 113),Z6156,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,Z3721,Z475,Z475⟩,⟨(R u92 Z1349 92),(R (R Z4914 u76 76) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2155,(R Z5293 u112 112),Z2155,Z2155⟩,⟨Z2828,(R Z6576 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z794 16),(R Z3980 u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1579,(R Z4990 u76 76),Z1579,Z1579⟩,⟨(R u109 Z2317 109),(R Z5548 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R Z6851 u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3263,(R (R Z7460 u64 64) u94 94),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z4421,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,(R Z5090 u78 78),Z1864,Z1864⟩,⟨Z2575,(R Z5838 u112 112),Z2575,Z2575⟩⟩,⟨⟨Z328,Z3555,(R Z7772 u94 94),Z328⟩,⟨(R u24 Z1213 24),(R (R Z4763 u78 78) u112 112),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2043,(R Z5172 u78 78),Z2043,Z2043⟩,⟨Z2752,Z6300,Z2752,Z2752⟩⟩,⟨⟨(R u43 Z531 43),Z3793,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1391 92),(R Z4931 u76 76),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2211 43),Z5342,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u24 Z2847 24),Z6620,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z905,(R Z4066 u76 76),Z905,Z905⟩,⟨Z1606,(R (R Z5018 u76 76) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2334 45),(R Z5612 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3037 107),(R Z6883 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3141 93) 109),Z7213,(R u1 Z9 1)⟩,⟨Z957,(R Z4114 u76 76),Z957,Z957⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R Z5041 u76 76),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2491 49),(R Z5667 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z180,Z3351,(R Z7532 u94 94),Z180⟩,⟨(R u70 Z1140 70),(R Z4674 u112 112),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1889,(R (R Z5112 u78 78) u124 124),Z1889,Z1889⟩,⟨Z2637,Z5960,Z2637,Z2637⟩⟩,⟨⟨Z351,Z3639,(R (R Z7795 u64 64) u94 94),Z351⟩,⟨(R u93 Z1281 93),Z4822,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2065,(R Z5192 u78 78),Z2065,Z2065⟩,⟨Z2778,Z6380,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z683 16),Z3831,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R Z4954 u76 76),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u107 Z2239 107),(R Z5410 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2891 u88 88),(R Z6739 u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3185,Z7285,(R u65 Z31 65)⟩,⟨Z988,(R Z4166 u78 78),Z988,Z988⟩,⟨Z1775,(R Z5057 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z5764,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3439,(R Z7597 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1164,(R (R Z4733 u76 76) u78 78),Z1164,Z1164⟩,⟨(R Z1969 u6 6),(R Z5132 u78 78),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2675 u124 124),Z6102,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3686,(R Z7842 u64 64),(R u1 Z414 1)⟩,⟨Z1325,(R (R Z4895 u112 112) u124 124),Z1325,Z1325⟩,⟨Z2094,Z5270,Z2094,Z2094⟩,⟨Z2809,Z6430,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z782 16),Z3876,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1535,(R Z4977 u76 76),Z1535,Z1535⟩,⟨(R u45 Z2298 45),(R (R Z5500 u112 112) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2958,Z6801,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3234 u64 64),Z7419,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u92 Z1024 92),Z4260,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1838,(R Z5074 u78 78),Z1838,Z1838⟩,⟨(R u49 Z2531 49),(R Z5797 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3519,Z7623,(R (R u70 Z298 70) u78 78)⟩,⟨(R Z1199 u88 88),(R Z4750 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2002,(R Z5158 u78 78),Z2002,Z2002⟩,⟨(R u113 Z2718 113),Z6180,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z484,Z3758,Z484,Z484⟩,⟨Z1371,(R (R (R Z4918 u76 76) u78 78) u124 124),Z1371,Z1371⟩,⟨Z2178,(R (R Z5304 u112 112) u124 124),Z2178,Z2178⟩,⟨Z2833,(R Z6584 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4031 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1590,(R Z4996 u76 76),Z1590,Z1590⟩,⟨(R u109 Z2322 109),(R Z5567 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2993 u124 124),Z6857,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3305,Z7470,(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R Z4450 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1870,(R Z5095 u78 78),Z1870,Z1870⟩,⟨(R u49 Z2579 49),(R Z5846 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z332,Z3570,(R Z7776 u94 94),Z332⟩,⟨(R u24 Z1217 24),(R Z4767 u78 78),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2048,(R Z5176 u78 78),Z2048,Z2048⟩,⟨Z2757,Z6324,Z2757,Z2757⟩⟩,⟨⟨(R u107 Z556 107),Z3800,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1395 92),(R Z4935 u76 76),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2222 43),Z5350,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u24 Z2856 24),Z6660,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z920,(R Z4074 u76 76),Z920,Z920⟩,⟨(R u93 Z1610 93),(R (R Z5024 u76 76) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2338 45),(R Z5620 u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u107 Z3045 107),(R Z7138 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),Z7223,(R u65 Z19 65)⟩,⟨Z967,(R Z4128 u78 78),Z967,Z967⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5045 u76 76),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z5697,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3359,(R Z7537 u94 94),(R Z189 u76 76)⟩,⟨(R u24 Z1150 24),(R Z4694 u112 112),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u109 Z1918 109),(R Z5117 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,Z5978,Z2648,Z2648⟩⟩,⟨⟨Z360,Z3652,Z7812,Z360⟩,⟨(R u93 Z1292 93),(R Z4844 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2072,(R Z5217 u112 112),Z2072,Z2072⟩,⟨Z2782,Z6392,Z2782,Z2782⟩⟩,⟨⟨Z761,Z3858,Z761,Z761⟩,⟨(R u93 Z1507 93),(R Z4962 u76 76),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2243 43),Z5414,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2921 113),(R Z6763 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3196,(R Z7291 u64 64),(R u1 Z37 1)⟩,⟨Z993,(R Z4174 u78 78),Z993,Z993⟩,⟨Z1781,(R Z5061 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z5774 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3488,(R Z7601 u94 94),(R u65 Z239 65)⟩,⟨Z1187,(R Z4737 u76 76),Z1187,Z1187⟩,⟨(R u70 Z1976 70),(R Z5136 u78 78),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2679 u124 124),Z6120,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3707,(R Z7847 u64 64),(R u65 Z440 65)⟩,⟨(R Z1330 u28 28),(R (R Z4905 u76 76) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2100 u112 112),(R Z5274 u124 124),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2817,Z6440,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z786 16),Z3881,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1539,(R Z4982 u76 76),Z1539,Z1539⟩,⟨(R u45 Z2307 45),Z5505,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z88,Z3239,(R Z7443 u64 64),Z88⟩,⟨Z1031,(R Z4350 u112 112),Z1031,Z1031⟩,⟨Z1849,(R Z5081 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z5818 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z3525,(R Z7701 u94 94),Z309⟩,⟨(R u24 Z1205 24),(R Z4754 u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2018,(R Z5163 u78 78),Z2018,Z2018⟩,⟨(R u113 Z2726 113),Z6204,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3762,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1382 u28 28),(R Z4922 u76 76),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2200,Z5321,Z2200,Z2200⟩,⟨Z2837,(R Z6592 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4051 u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1594 u29 29),(R Z5000 u76 76),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u109 Z2326 109),(R Z5579 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,Z6869,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3316 u112 112) u124 124),Z7479,Z141⟩,⟨(R u24 Z1097 24),Z4512,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1876,(R (R Z5099 u78 78) u124 124),Z1876,Z1876⟩,⟨(R u113 Z2602 113),(R Z5856 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z336,Z3579,(R (R Z7781 u64 64) u94 94),Z336⟩,⟨(R u24 Z1221 24),(R Z4779 u112 112),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2052,(R (R Z5180 u78 78) u124 124),Z2052,Z2052⟩,⟨Z2763,Z6336,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z566 16),Z3814,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1403,(R Z4942 u76 76),Z1403,Z1403⟩,⟨(R u107 Z2226 107),Z5382,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2868,Z6678,Z2868,Z2868⟩⟩,⟨⟨Z924,(R Z4090 u76 76),Z924,Z924⟩,⟨(R u93 Z1614 93),(R Z5029 u76 76),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2363 109),(R Z5627 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7142 u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3167,(R Z7257 u94 94),(R u65 Z23 65)⟩,⟨Z971,(R Z4138 u78 78),Z971,Z971⟩,⟨Z1754,(R (R Z5049 u76 76) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z5701 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3388,Z7544,(R Z193 u76 76)⟩,⟨(R u24 Z1154 24),(R Z4704 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1931 109),(R (R Z5122 u78 78) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2654,Z6000,Z2654,Z2654⟩⟩,⟨⟨(R u16 Z371 16),Z3671,Z7828,(R u16 Z371 16)⟩,⟨Z1307,Z4868,Z1307,Z1307⟩,⟨Z2078,(R Z5230 u112 112),Z2078,Z2078⟩,⟨Z2786,(R Z6414 u94 94),Z2786,Z2786⟩⟩,⟨⟨(R Z773 u80 80),Z3862,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z4966 u76 76),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u43 Z2247 43),Z5439,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),Z6786,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3206 u94 94),Z7403,(R u1 Z44 1)⟩,⟨(R u24 Z1001 24),(R Z4183 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1807,(R Z5066 u78 78),Z1807,Z1807⟩,⟨(R u49 Z2523 49),(R (R Z5780 u112 112) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3495,Z7610,(R u70 Z285 70)⟩,⟨Z1191,(R Z4742 u76 76),Z1191,Z1191⟩,⟨(R u70 Z1984 70),(R Z5150 u78 78),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u49 Z2686 49),Z6140,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z459,Z3715,Z459,Z459⟩,⟨Z1342,(R (R Z4909 u76 76) u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5288,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2821,(R Z6448 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z790 16),Z3885,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1545,(R (R Z4986 u76 76) u112 112),Z1545,Z1545⟩,⟨(R u109 Z2313 109),Z5543,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2972,Z6833,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3258,(R Z7456 u94 94),(R u1 Z101 1)⟩,⟨(R Z1063 u29 29),(R Z4404 u112 112),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1856,(R (R Z5085 u78 78) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R (R Z5829 u112 112) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z322,Z3547,Z7727,Z322⟩,⟨(R u24 Z1209 24),(R Z4759 u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2025,(R Z5168 u78 78),Z2025,Z2025⟩,⟨Z2742,Z6218,Z2742,Z2742⟩⟩,⟨⟨Z512,Z3769,Z512,Z512⟩,⟨(R u92 Z1387 92),(R Z4927 u76 76),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2204,Z5333,Z2204,Z2204⟩,⟨Z2841,(R (R Z6599 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨Z883,(R Z4058 u76 76),Z883,Z883⟩,⟨(R u93 Z1602 93),(R Z5014 u76 76),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2330 45),Z5594,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3005 43),(R Z6873 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z164,Z3321,Z7484,Z164⟩,⟨Z1104,Z4575,Z1104,Z1104⟩,⟨Z1881,(R Z5103 u78 78),Z1881,Z1881⟩,⟨(R u113 Z2612 113),(R Z5864 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z3602,(R (R Z7786 u64 64) u94 94),Z343⟩,⟨(R u24 Z1225 24),Z4791,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2056,(R (R (R Z5184 u78 78) u112 112) u124 124),Z2056,Z2056⟩,⟨Z2770,(R Z6348 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u45 Z622 45),Z3820,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1441 92),(R Z4946 u76 76),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2230 107),Z5390,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2874,(R Z6688 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z930,(R Z4100 u76 76),Z930,Z930⟩,⟨Z1618,(R (R Z5033 u76 76) u124 124),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5641,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,Z7191,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3134 109),(R Z7201 u64 64),(R u1 Z5 1)⟩,⟨Z936,(R (R Z4110 u76 76) u124 124),Z936,Z936⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5038 u76 76),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5647 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z174,Z3328,Z7493,Z174⟩,⟨(R u70 Z1127 70),Z4628,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1886,(R Z5109 u78 78),Z1886,Z1886⟩,⟨Z2626,(R Z5869 u124 124),Z2626,Z2626⟩⟩,⟨⟨Z348,Z3633,(R Z7791 u94 94),Z348⟩,⟨(R Z1275 u29 29),Z4809,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2062,(R Z5189 u78 78),Z2062,Z2062⟩,⟨Z2775,(R Z6368 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3828,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R Z4951 u76 76),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u107 Z2236 107),Z5404,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2888 u88 88),(R Z6700 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3181 u64 64),(R (R Z7264 u64 64) u94 94),(R u65 Z28 65)⟩,⟨Z984,(R Z4152 u78 78),Z984,Z984⟩,⟨Z1771,(R (R Z5054 u76 76) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z5757,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z218 u6 6),Z3432,Z7564,(R Z218 u6 6)⟩,⟨Z1160,Z4716,Z1160,Z1160⟩,⟨(R Z1965 u6 6),(R Z5128 u78 78),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2667,Z6020,Z2667,Z2667⟩⟩,⟨⟨Z386,Z3682,Z7837,Z386⟩,⟨Z1316,Z4885,Z1316,Z1316⟩,⟨Z2087,(R Z5253 u112 112),Z2087,Z2087⟩,⟨Z2796,Z6424,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z779 16),Z3873,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1530,(R (R Z4974 u76 76) u112 112),Z1530,Z1530⟩,⟨(R u43 Z2252 43),Z5490,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2950,(R Z6792 u64 64),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R Z7414 u94 94),(R u65 Z65 65)⟩,⟨Z1018,(R Z4234 u112 112),Z1018,Z1018⟩,⟨(R u107 Z1828 107),(R Z5071 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z5789,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3505,Z7618,(R (R u70 Z295 70) u78 78)⟩,⟨(R Z1196 u88 88),(R Z4747 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1990,(R Z5155 u78 78),Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z6160,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z478,Z3722,Z478,Z478⟩,⟨Z1353,(R (R Z4915 u76 76) u78 78),Z1353,Z1353⟩,⟨Z2175,Z5297,Z2175,Z2175⟩,⟨Z2830,(R Z6578 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z795 16),Z3983,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1581,(R Z4992 u76 76),Z1581,Z1581⟩,⟨(R u109 Z2319 109),Z5550,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,(R Z6852 u94 94),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3292,Z7464,(R u65 Z118 65)⟩,⟨Z1072,Z4423,Z1072,Z1072⟩,⟨Z1866,(R Z5092 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z5843 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z3557,(R Z7773 u94 94),Z329⟩,⟨(R u24 Z1214 24),(R Z4764 u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2044,(R (R Z5173 u78 78) u112 112),Z2044,Z2044⟩,⟨Z2754,(R Z6314 u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u43 Z532 43),Z3794,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1392 92),(R (R Z4932 u76 76) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2212 43),Z5346,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u24 Z2850 24),Z6634,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z906,(R Z4068 u76 76),Z906,Z906⟩,⟨Z1607,(R Z5019 u76 76),Z1607,Z1607⟩,⟨(R u45 Z2335 45),(R Z5614 u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3041 107),(R Z7073 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3143 109),(R Z7214 u64 64),(R u1 Z11 1)⟩,⟨Z958,(R Z4118 u76 76),Z958,Z958⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5042 u76 76) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),(R Z5682 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z183,Z3352,(R Z7533 u94 94),Z183⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4676 u112 112),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 Z1892 45),(R Z5113 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,Z5964,Z2645,Z2645⟩⟩,⟨⟨Z352,Z3641,(R (R Z7796 u64 64) u94 94),Z352⟩,⟨Z1283,Z4826,Z1283,Z1283⟩,⟨Z2066,Z5194,Z2066,Z2066⟩,⟨Z2779,Z6384,Z2779,Z2779⟩⟩,⟨⟨Z724,Z3842,Z724,Z724⟩,⟨(R u93 Z1503 93),(R Z4956 u76 76),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2240 107),(R Z5411 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2892 u88 88),Z6742,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3186,(R Z7286 u64 64),(R u65 Z32 65)⟩,⟨Z989,(R Z4168 u78 78),Z989,Z989⟩,⟨Z1777,(R Z5058 u78 78),Z1777,Z1777⟩,⟨(R u113 Z2516 113),(R Z5769 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3460,(R Z7598 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1167,(R Z4734 u76 76),Z1167,Z1167⟩,⟨Z1972,(R (R Z5133 u78 78) u112 112),Z1972,Z1972⟩,⟨(R Z2676 u124 124),Z6112,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z429,Z3690,Z7843,Z429⟩,⟨Z1326,(R Z4896 u112 112),Z1326,Z1326⟩,⟨(R Z2096 u112 112),Z5271,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2810,Z6432,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z783 16),Z3877,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1536,(R Z4978 u76 76),Z1536,Z1536⟩,⟨(R u45 Z2299 45),(R Z5501 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2959,(R Z6805 u64 64),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3235 u64 64),(R Z7422 u64 64),(R u65 Z69 65)⟩,⟨Z1025,(R Z4296 u112 112),Z1025,Z1025⟩,⟨Z1840,(R Z5078 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2532 49),Z5798,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3521,(R Z7626 u64 64),(R (R u70 Z299 70) u78 78)⟩,⟨(R u24 Z1202 24),(R Z4751 u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2006,(R Z5159 u78 78),Z2006,Z2006⟩,⟨(R u113 Z2719 113),Z6182,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,Z3759,Z495,Z495⟩,⟨Z1374,(R (R Z4919 u76 76) u78 78),Z1374,Z1374⟩,⟨Z2179,(R Z5305 u112 112),Z2179,Z2179⟩,⟨Z2834,(R Z6586 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4032 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,(R (R Z4997 u76 76) u112 112),Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z5572 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2994 u124 124),Z6863,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3311 u112 112) u124 124),Z7474,(R u65 Z128 65)⟩,⟨Z1091,(R Z4452 u112 112),Z1091,Z1091⟩,⟨Z1873,(R Z5096 u78 78),Z1873,Z1873⟩,⟨(R u49 Z2588 49),(R Z5853 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z333,Z3572,(R Z7777 u94 94),Z333⟩,⟨(R u24 Z1218 24),Z4768,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2049,(R Z5177 u78 78),Z2049,Z2049⟩,⟨Z2759,Z6328,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z557 107),Z3810,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1397,(R Z4936 u76 76),Z1397,Z1397⟩,⟨(R u43 Z2223 43),Z5373,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u24 Z2859 24),Z6664,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z921,(R Z4076 u76 76),Z921,Z921⟩,⟨(R u93 Z1611 93),(R Z5025 u76 76),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2339 45),Z5621,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3047 u124 124),(R Z7139 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),(R Z7239 u94 94),(R u65 Z20 65)⟩,⟨Z968,(R Z4130 u78 78),Z968,Z968⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5046 u76 76),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2502 49),(R Z5698 u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z190,Z3361,(R (R Z7538 u64 64) u94 94),Z190⟩,⟨(R u24 Z1151 24),(R (R Z4698 u112 112) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1924 109),(R Z5118 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2650,Z5980,Z2650,Z2650⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3653,Z7815,(R u24 (R u16 Z361 16) 24)⟩,⟨(R u93 Z1293 93),Z4861,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2074,Z5222,Z2074,Z2074⟩,⟨Z2783,Z6394,Z2783,Z2783⟩⟩,⟨⟨Z764,Z3859,Z764,Z764⟩,⟨(R u93 Z1509 93),(R (R Z4963 u76 76) u124 124),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2244 43),Z5418,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2924 113),Z6779,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3198,(R Z7292 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z995 24),(R (R Z4178 u78 78) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1782,(R Z5063 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R Z5776 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3489,(R Z7602 u94 94),(R u70 Z276 70)⟩,⟨Z1188,(R Z4738 u76 76),Z1188,Z1188⟩,⟨(R u70 Z1979 70),(R Z5137 u78 78),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2680 u124 124),Z6128,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3708,(R Z7848 u64 64),(R u65 Z446 65)⟩,⟨(R u92 Z1335 92),(R (R Z4906 u76 76) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2101 u112 112),Z5276,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2818,Z6442,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z787 16),Z3882,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1540 u29 29),(R Z4983 u76 76),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u45 Z2309 45),(R Z5516 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2966,Z6813,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3242,(R Z7453 u94 94),(R u1 Z89 1)⟩,⟨(R u92 Z1035 92),Z4372,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1850,(R Z5082 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z5819,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z310,Z3531,(R Z7703 u94 94),Z310⟩,⟨(R u24 Z1206 24),(R Z4755 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2020,(R Z5165 u78 78),Z2020,Z2020⟩,⟨Z2731,Z6208,Z2731,Z2731⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3763,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1383 u28 28),(R Z4923 u76 76),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2201,(R Z5322 u112 112),Z2201,Z2201⟩,⟨Z2838,(R Z6596 u94 94),Z2838,Z2838⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4052 u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1599 93),(R Z5001 u76 76),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2327 109),(R Z5580 u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z2998 u124 124),Z6870,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3318,Z7481,Z161⟩,⟨(R u24 Z1099 24),Z4558,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1877,(R Z5100 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2603 113),(R Z5857 u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z3598,(R Z7782 u94 94),Z340⟩,⟨(R u24 Z1222 24),Z4780,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2053,(R Z5181 u78 78),Z2053,Z2053⟩,⟨Z2764,Z6340,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z576 16),Z3816,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1404,(R Z4943 u76 76),Z1404,Z1404⟩,⟨(R u107 Z2227 107),(R Z5385 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2869,Z6680,Z2869,Z2869⟩⟩,⟨⟨Z925,(R Z4092 u76 76),Z925,Z925⟩,⟨Z1615,(R Z5030 u76 76),Z1615,Z1615⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5633 u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3076 u28 28),(R Z7143 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3175,(R Z7260 u94 94),(R u65 Z24 65)⟩,⟨Z972,(R Z4140 u78 78),Z972,Z972⟩,⟨Z1755,(R (R Z5050 u76 76) u112 112),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z5707,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3401,(R Z7545 u64 64),Z194⟩,⟨(R u24 Z1155 24),(R Z4706 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1939,(R Z5123 u78 78),Z1939,Z1939⟩,⟨Z2660,Z6006,Z2660,Z2660⟩⟩,⟨⟨(R u24 Z372 24),Z3672,(R Z7829 u64 64),(R u24 Z372 24)⟩,⟨Z1312,(R Z4871 u112 112),Z1312,Z1312⟩,⟨Z2079,Z5237,Z2079,Z2079⟩,⟨Z2787,(R Z6416 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z774 u80 80),Z3863,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z4967 u76 76),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u43 Z2248 43),(R Z5449 u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2937 113),Z6787,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3207 u94 94),Z7405,(R u1 Z45 1)⟩,⟨(R u24 Z1002 24),(R Z4186 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u107 Z1815 107),(R Z5067 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z5781 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 Z286 70),Z3496,Z7612,(R u70 Z286 70)⟩,⟨Z1192,(R Z4743 u76 76),Z1192,Z1192⟩,⟨(R u70 Z1985 70),(R Z5151 u78 78),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u49 Z2688 49),Z6144,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z471,Z3716,Z471,Z471⟩,⟨Z1343,(R (R Z4911 u76 76) u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5289 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2822,Z6508,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z791 16),Z3886,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1572,(R Z4987 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z5544,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2978,(R Z6848 u94 94),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3260,(R Z7457 u94 94),(R u1 Z104 1)⟩,⟨(R Z1064 u29 29),Z4408,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1859,(R Z5086 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z5830 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z323,Z3550,(R Z7732 u64 64),Z323⟩,⟨(R u24 Z1210 24),(R Z4760 u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2026,(R (R Z5169 u78 78) u124 124),Z2026,Z2026⟩,⟨Z2748,Z6220,Z2748,Z2748⟩⟩,⟨⟨(R u43 Z519 43),Z3771,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1388 92),(R Z4928 u76 76),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2205,(R Z5335 u112 112),Z2205,Z2205⟩,⟨Z2843,(R (R Z6600 u64 64) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z894,(R Z4060 u76 76),Z894,Z894⟩,⟨Z1603,(R Z5015 u76 76),Z1603,Z1603⟩,⟨(R u45 Z2331 45),Z5597,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3007 43),(R Z6877 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z165,Z3322,(R Z7485 u64 64),Z165⟩,⟨(R u24 Z1106 24),Z4592,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1882,(R Z5105 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R Z5865 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,Z3606,(R Z7787 u94 94),Z344⟩,⟨(R u24 Z1226 24),Z4792,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2057,(R (R Z5185 u78 78) u112 112),Z2057,Z2057⟩,⟨Z2771,Z6350,Z2771,Z2771⟩⟩,⟨⟨(R u45 Z625 45),Z3823,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1444 92),(R (R Z4947 u76 76) u112 112),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2232 107),(R Z5392 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2877,Z6690,Z2877,Z2877⟩⟩,⟨⟨Z931,(R (R Z4102 u76 76) u112 112),Z931,Z931⟩,⟨Z1623,(R Z5034 u76 76),Z1623,Z1623⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5643 u112 112),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7193 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3137 109),(R Z7206 u94 94),(R u1 Z7 1)⟩,⟨Z941,(R (R Z4111 u76 76) u124 124),Z941,Z941⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R Z5039 u76 76) u124 124),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R Z2456 u64 64),Z5648,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z177,Z3337,Z7499,Z177⟩,⟨Z1128,Z4648,Z1128,Z1128⟩,⟨Z1887,(R (R Z5110 u78 78) u112 112),Z1887,Z1887⟩,⟨Z2628,Z5898,Z2628,Z2628⟩⟩,⟨⟨Z349,Z3635,(R Z7792 u94 94),Z349⟩,⟨(R Z1276 u29 29),Z4819,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2063,(R (R Z5190 u78 78) u124 124),Z2063,Z2063⟩,⟨Z2776,Z6372,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3829,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R Z4952 u76 76),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u107 Z2237 107),(R Z5408 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2889 u88 88),(R Z6708 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3182 u64 64),Z7269,(R u65 Z29 65)⟩,⟨Z985,(R Z4158 u78 78),Z985,Z985⟩,⟨Z1772,(R (R Z5055 u76 76) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z5761,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3434,(R Z7565 u64 64),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1161,Z4720,Z1161,Z1161⟩,⟨(R Z1967 u6 6),(R Z5130 u78 78),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2670,Z6024,Z2670,Z2670⟩⟩,⟨⟨(R u70 Z392 70),Z3683,(R Z7839 u64 64),(R u70 Z392 70)⟩,⟨Z1317,(R Z4889 u112 112),Z1317,Z1317⟩,⟨Z2088,Z5268,Z2088,Z2088⟩,⟨Z2797,Z6426,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z780 16),Z3874,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1532,(R Z4975 u76 76),Z1532,Z1532⟩,⟨(R u107 Z2270 107),(R Z5494 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2956,(R Z6797 u94 94),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3229,Z7417,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,(R Z4236 u112 112),Z1019,Z1019⟩,⟨(R u107 Z1830 107),(R Z5072 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R Z5791 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3506,Z7619,(R u70 Z296 70)⟩,⟨(R Z1197 u88 88),(R (R Z4748 u76 76) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1996,(R Z5156 u78 78),Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z6162,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z480,Z3733,Z480,Z480⟩,⟨(R Z1358 u94 94),(R (R (R Z4916 u76 76) u78 78) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2176,(R Z5298 u112 112),Z2176,Z2176⟩,⟨Z2831,(R Z6580 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z796 16),Z3988,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1582,(R Z4994 u76 76),Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z5555,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,(R Z6853 u94 94),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3294,Z7465,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4430,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,(R Z5093 u78 78),Z1867,Z1867⟩,⟨(R u49 Z2577 49),(R (R Z5844 u112 112) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z330,Z3559,(R Z7774 u94 94),Z330⟩,⟨(R u24 Z1215 24),(R (R Z4765 u78 78) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2046,(R Z5174 u78 78),Z2046,Z2046⟩,⟨Z2755,(R Z6316 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u107 Z551 107),Z3795,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1393 92),(R Z4933 u76 76),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2213 43),(R Z5347 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2852,Z6640,Z2852,Z2852⟩⟩,⟨⟨Z907,(R Z4070 u76 76),Z907,Z907⟩,⟨Z1608,(R Z5020 u76 76),Z1608,Z1608⟩,⟨(R u45 Z2336 45),Z5615,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3042 107),(R Z7086 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3145 109),(R Z7218 u94 94),(R u1 Z12 1)⟩,⟨Z959,(R Z4122 u78 78),Z959,Z959⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5043 u76 76),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),(R Z5688 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3353,(R Z7534 u94 94),Z186⟩,⟨Z1148,Z4688,Z1148,Z1148⟩,⟨(R u45 Z1899 45),(R Z5114 u78 78),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2646,Z5972,Z2646,Z2646⟩⟩,⟨⟨Z353,Z3644,Z7808,Z353⟩,⟨(R u93 Z1286 93),Z4830,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z5198,Z2067,Z2067⟩,⟨Z2780,Z6386,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z732 16),Z3845,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1504 93),(R Z4960 u76 76),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2241 107),(R Z5412 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2893,Z6758,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3189,(R Z7289 u64 64),(R u65 Z34 65)⟩,⟨(R u24 Z990 24),(R (R Z4170 u78 78) u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1779,(R Z5059 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2517 113),Z5770,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3464,(R Z7599 u94 94),(R u65 Z232 65)⟩,⟨Z1185,(R Z4735 u76 76),Z1185,Z1185⟩,⟨(R u70 Z1973 70),(R Z5134 u78 78),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2677,Z6116,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z3694,Z7844,(R u65 Z434 65)⟩,⟨Z1327,(R Z4897 u112 112),Z1327,Z1327⟩,⟨(R Z2097 u112 112),(R Z5272 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2815,Z6434,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z784 16),Z3878,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1537,(R Z4979 u76 76),Z1537,Z1537⟩,⟨(R u45 Z2300 45),(R Z5502 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2961,(R Z6809 u94 94),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3236 u64 64),(R Z7435 u94 94),(R u65 Z70 65)⟩,⟨(R u92 Z1029 92),Z4299,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1841,(R Z5079 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R Z5807 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3522,(R Z7629 u64 64),Z300⟩,⟨(R u24 Z1203 24),(R Z4752 u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2015,(R (R Z5160 u78 78) u112 112),Z2015,Z2015⟩,⟨(R u113 Z2720 113),Z6184,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z3760,Z505,Z505⟩,⟨Z1377,(R (R Z4920 u76 76) u78 78),Z1377,Z1377⟩,⟨Z2197,(R Z5306 u112 112),Z2197,Z2197⟩,⟨Z2835,(R Z6588 u94 94),Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4049 u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1592,(R Z4998 u76 76),Z1592,Z1592⟩,⟨(R u109 Z2324 109),(R Z5577 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z2995 u124 124),Z6865,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3313 u112 112) u124 124),Z7475,(R u65 Z130 65)⟩,⟨Z1095,Z4464,Z1095,Z1095⟩,⟨Z1874,(R (R Z5097 u78 78) u112 112),Z1874,Z1874⟩,⟨(R u49 Z2590 49),(R (R Z5854 u112 112) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z334,Z3575,(R Z7778 u94 94),Z334⟩,⟨(R u24 Z1219 24),Z4770,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2050,(R (R Z5178 u78 78) u112 112),Z2050,Z2050⟩,⟨Z2760,Z6332,Z2760,Z2760⟩⟩,⟨⟨(R u107 Z558 107),Z3811,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1398,(R Z4937 u76 76),Z1398,Z1398⟩,⟨(R u43 Z2224 43),(R Z5377 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2861 u64 64),Z6674,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z922,(R Z4082 u76 76),Z922,Z922⟩,⟨(R u93 Z1612 93),(R (R Z5026 u76 76) u124 124),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 Z2360 109),Z5623,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3073 u64 64),(R Z7140 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z7246,(R u65 Z21 65)⟩,⟨Z969,(R Z4134 u78 78),Z969,Z969⟩,⟨Z1731,(R (R Z5047 u76 76) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R (R Z5699 u112 112) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3382,Z7542,(R Z191 u76 76)⟩,⟨(R u24 Z1152 24),(R (R Z4700 u112 112) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z1925 109),(R Z5120 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,(R Z5994 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u24 Z363 24),Z3654,Z7825,(R u24 Z363 24)⟩,⟨(R u93 Z1299 93),(R Z4863 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2075,Z5223,Z2075,Z2075⟩,⟨Z2784,Z6396,Z2784,Z2784⟩⟩,⟨⟨Z767,Z3860,Z767,Z767⟩,⟨(R u93 Z1510 93),(R Z4964 u76 76),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2245 43),(R Z5426 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2928 113),Z6780,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3201,Z7398,(R u1 Z39 1)⟩,⟨(R u24 Z996 24),(R (R Z4180 u78 78) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1784,(R Z5064 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z5777,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3491,(R Z7603 u94 94),(R u70 Z277 70)⟩,⟨Z1189,(R Z4739 u76 76),Z1189,Z1189⟩,⟨Z1981,(R Z5148 u78 78),Z1981,Z1981⟩,⟨Z2681,(R Z6134 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z449 65),Z3710,(R Z7850 u64 64),(R u65 Z449 65)⟩,⟨(R u92 Z1336 92),(R (R Z4907 u76 76) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2102,(R Z5280 u112 112),Z2102,Z2102⟩,⟨Z2819,Z6444,Z2819,Z2819⟩⟩,⟨⟨(R u16 Z788 16),Z3883,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1541 u29 29),(R Z4984 u76 76),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u45 Z2311 45),Z5517,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2968,Z6814,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3244,(R Z7454 u94 94),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z4388,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1852,(R (R Z5083 u78 78) u112 112),Z1852,Z1852⟩,⟨(R u113 Z2553 113),(R Z5823 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,Z3545,(R (R Z7704 u64 64) u94 94),Z320⟩,⟨(R u24 Z1207 24),(R Z4756 u78 78),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2021,(R Z5166 u78 78),Z2021,Z2021⟩,⟨Z2734,Z6214,Z2734,Z2734⟩⟩,⟨⟨(R Z510 u78 78),Z3765,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1384 u28 28),(R Z4924 u76 76),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2202,Z5330,Z2202,Z2202⟩,⟨Z2839,(R (R Z6597 u64 64) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4054 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1600 93),(R Z5012 u76 76),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2328 109),Z5590,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2999,Z6871,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z162,Z3319,(R Z7482 u64 64),Z162⟩,⟨Z1100,(R Z4570 u112 112),Z1100,Z1100⟩,⟨Z1879,(R Z5101 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z5858,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z3599,(R Z7783 u94 94),Z341⟩,⟨(R u24 Z1223 24),Z4785,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2054,(R Z5182 u78 78),Z2054,Z2054⟩,⟨Z2768,Z6344,Z2768,Z2768⟩⟩,⟨⟨(R Z589 u28 28),Z3817,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1412,(R Z4944 u76 76),Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z5386,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2871,Z6682,Z2871,Z2871⟩⟩,⟨⟨Z926,(R Z4096 u76 76),Z926,Z926⟩,⟨Z1616,(R (R Z5031 u76 76) u112 112),Z1616,Z1616⟩,⟨Z2382,(R Z5638 u112 112),Z2382,Z2382⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7144 u64 64) u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3176,(R Z7261 u94 94),(R u65 Z25 65)⟩,⟨Z980,(R Z4142 u78 78),Z980,Z980⟩,⟨Z1756,(R (R Z5051 u76 76) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z5753,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3412,Z7552,(R u1 Z205 1)⟩,⟨(R u24 Z1156 24),(R Z4708 u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1943,(R (R Z5124 u78 78) u124 124),Z1943,Z1943⟩,⟨Z2661,Z6008,Z2661,Z2661⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3675,Z7833,(R u24 (R u16 Z373 16) 24)⟩,⟨Z1313,Z4872,Z1313,Z1313⟩,⟨Z2081,Z5239,Z2081,Z2081⟩,⟨Z2789,Z6418,Z2789,Z2789⟩⟩,⟨⟨(R Z775 u80 80),Z3864,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z4969 u76 76),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u43 Z2249 43),(R Z5468 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2942,Z6788,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3208 u94 94),Z7406,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1005,(R Z4188 u78 78),Z1005,Z1005⟩,⟨(R u107 Z1818 107),(R (R Z5068 u78 78) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z5782 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3498,Z7613,(R u70 Z289 70)⟩,⟨Z1193,(R Z4744 u76 76),Z1193,Z1193⟩,⟨(R u70 Z1987 70),(R (R Z5152 u78 78) u112 112),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u49 Z2694 49),Z6148,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z472,Z3718,Z472,Z472⟩,⟨(R u92 Z1347 92),(R (R Z4912 u76 76) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5290,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2823,(R Z6569 u94 94),Z2823,Z2823⟩⟩,⟨⟨(R u16 Z792 16),(R Z3976 u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1577,(R (R Z4988 u76 76) u124 124),Z1577,Z1577⟩,⟨(R u109 Z2315 109),(R Z5546 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2979,(R Z6849 u94 94),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3261,(R Z7458 u94 94),(R u65 Z115 65)⟩,⟨Z1065,Z4415,Z1065,Z1065⟩,⟨Z1861,(R Z5088 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2557 113),(R Z5831 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z324,Z3551,(R Z7769 u94 94),Z324⟩,⟨(R u24 Z1211 24),(R Z4761 u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2032,(R Z5170 u78 78),Z2032,Z2032⟩,⟨Z2749,Z6296,Z2749,Z2749⟩⟩,⟨⟨(R u43 Z521 43),Z3773,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1389 92),(R Z4929 u76 76),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2206,Z5336,Z2206,Z2206⟩,⟨(R u24 Z2844 24),Z6604,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z898,(R Z4062 u76 76),Z898,Z898⟩,⟨Z1604,(R (R Z5016 u76 76) u112 112),Z1604,Z1604⟩,⟨(R u45 Z2332 45),Z5608,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3009 43),(R Z6880 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z166,Z3323,(R Z7487 u64 64),Z166⟩,⟨(R u24 Z1108 24),Z4596,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1883,(R Z5106 u78 78),Z1883,Z1883⟩,⟨(R u113 Z2614 113),(R (R Z5866 u112 112) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z345,Z3608,(R Z7788 u94 94),Z345⟩,⟨(R u24 Z1227 24),(R Z4794 u112 112),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2058,(R (R Z5186 u78 78) u112 112),Z2058,Z2058⟩,⟨Z2772,Z6352,Z2772,Z2772⟩⟩,⟨⟨(R u45 Z627 45),Z3824,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1450 92),(R Z4948 u76 76),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u107 Z2233 107),Z5393,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,Z6692,Z2878,Z2878⟩⟩,⟨⟨Z932,(R (R Z4104 u76 76) u112 112),Z932,Z932⟩,⟨Z1625,(R Z5035 u76 76),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5644 u112 112) u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3113 45),Z7197,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40633 ok40633)
