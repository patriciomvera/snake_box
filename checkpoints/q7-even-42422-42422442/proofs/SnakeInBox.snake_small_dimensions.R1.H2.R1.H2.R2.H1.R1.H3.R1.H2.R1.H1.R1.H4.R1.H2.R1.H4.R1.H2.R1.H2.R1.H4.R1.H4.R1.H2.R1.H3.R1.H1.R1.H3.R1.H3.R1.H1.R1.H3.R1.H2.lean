import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s25826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 57349) (lf 57349)) (node (lf 10846928731713944436742) (lf 8855392002071987912728) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575585) (lf 8265069192104676802624) (lf 12953575585) (lf 12953575585)) (node (lf 2089183) (lf 765702099425329164) (lf 2089183) (lf 2089183))) (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819194023) (lf 954875276826345500) (lf 12819194023) (lf 12819194023)) (node (lf 99740291179273090748661770) (lf 139654889193596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 1071944682177413140) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 7852171301) (lf 1144013269854748712) (lf 7852171301) (lf 7852171301)) (node (lf 114912858317001) (lf 950356289404665892) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 1062953976402378814) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969714099905612644488) (lf 8265006115321614434320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855786745484361882) (lf 9371954894725486215220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 7674485120582419595272) (lf 1826967) (lf 1826967)) (node (lf 9372081034555501134010) (lf 7010591507102250238000) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 105557411561500) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 801734195516096524) (lf 1990885) (lf 1990885))) (node (node (lf 43432789794827) (lf 3416479) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477609) (lf 17046683676) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114897932) (lf 122606955347980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 8707664924895688933396) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 810727101253779472) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 1080969471201902632) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085524113) (lf 950363986388828202) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 6789167521225479897124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1946378253) (lf 9298077826646756917264) (lf 1946378253) (lf 1946378253)) (node (lf 1024065) (lf 9298059833138968330294) (lf 1024065) (lf 1024065)) (node (lf 15101272217) (lf 8707601867903835865096) (lf 15101272217) (lf 15101272217)) (node (lf 115457101795695841518534718) (lf 8707691962986127622194) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 882795696851320965) (lf 3375437) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 15772115115) (lf 837769590141796380) (lf 15772115115) (lf 15772115115)) (node (lf 15503794375) (lf 8855365009061525962828) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1098975073886666764) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 13087473688) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 9371765731446508404766) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465414) (lf 1004396184921784334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416012) (lf 1098968479770247204) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 3691241495) (lf 864770297587630096) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 1135023662652096552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1044957720908464176) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 9002812838871671652388) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88521357598865) (lf 900803493189877784) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216705567) (lf 8265006138411358617658) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 7674701293364533772296) (lf 1827019) (lf 1827019)) (lf 139654890127552))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 13745036271621) (lf 13745036271621)) (node (lf 892977) (lf 1135009369000722460) (lf 892977) (lf 892977)) (node (lf 128106595147913) (lf 139651802185806) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 936836692953399310) (lf 16577798375) (lf 16577798375))) (node (node (lf 97317584773263) (lf 837768497676632116) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061900174174208146) (lf 8855446048566051340318) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843434569) (lf 122606687879206) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 855780696961564720) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560988168) (lf 9371756716550672252944) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719513) (lf 7822284277342989189172) (lf 106115288719513) (lf 106115288719513)) (node (lf 679959) (lf 1071979320820219984) (lf 679959) (lf 679959)) (node (lf 16577880247) (lf 8707908129171172032550) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 98966247473176) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 131953878499386) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 936830091722391564) (lf 6241820701) (lf 6241820701)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 131951596797976) (lf 12282290311) (lf 12282290311)) (node (lf 12953460897) (lf 116561118134336) (lf 12953460897) (lf 12953460897)) (node (lf 12986944728738600517712) (lf 882795691481792524) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 16040583339) (lf 1135019264605519900) (lf 16040583339) (lf 16040583339)) (node (lf 15772278987) (lf 122606285029384) (lf 15772278987) (lf 15772278987)) (node (lf 131957033566408) (lf 6789140490831622602772) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 29139004497941) (lf 13826023502) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025331) (lf 1008906378532012072) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085573321) (lf 1044957720103157796) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194349) (lf 1044949473497514064) (lf 16175194349) (lf 16175194349))) (node (node (lf 7969822190145161560200) (lf 9371810759746200797200) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126002723126591642) (lf 9372080995515052818484) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 792721504474628104) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020088513050675347548) (lf 7674701315354766327856) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 131948911853596) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713432342661) (lf 8855365006862502707272) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 936842186350477324) (lf 1990887) (lf 1990887))) (node (node (lf 9731956875) (lf 3441023) (lf 9731956875) (lf 9731956875)) (node (lf 7583834161) (lf 864777994169024542) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 116010422517772) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 9003074038853966594068) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 918813493921284112) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 954873077803057192) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855378520966094717072) (lf 1004417077522071594) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577896691) (lf 8707628904894762926116) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960965571011592206) (lf 116557896908816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389042205) (lf 9298086854736732602422) (lf 8389042205) (lf 8389042205)) (node (lf 761883) (lf 8560036922513145774088) (lf 761883) (lf 761883)) (node (lf 9408965512754617893054) (lf 8707746009480191049784) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 3288686605) (lf 954863182198259740) (lf 3288686605) (lf 3288686605)) (node (lf 8486430125394151096454) (lf 123158993305676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1044936275599491084) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 286748) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319405306755432466) (lf 8855301933377975222302) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644899552838074382) (lf 1004407180038225934) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574827) (lf 1044926383753330726) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282175639) (lf 954842291477217296) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 1144037459110920232) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771093) (lf 1004407182856798264) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 8560145024297365651492) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123705863954577) (lf 1134990677302804504) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575611) (lf 9371810782835944980538) (lf 12953575611) (lf 12953575611)) (node (lf 2056403) (lf 8707800026287440527368) (lf 2056403) (lf 2056403)) (lf 138554573062336))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315169293) (lf 927847081589604380) (lf 7315169293) (lf 7315169293)) (node (lf 128107668971721) (lf 131955623329876) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 7674638246268285353998) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559497) (lf 13087703092) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638579221) (lf 138549069316126) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434513) (lf 122607358967856) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 1062946279820984368) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349911) (lf 100065222246416) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565532897432) (lf 8265042163909842763828) (lf 105565532897432) (lf 105565532897432)) (node (lf 974871) (lf 639585914816921608) (lf 974871) (lf 974871)) (node (lf 1144050111280365750) (lf 7674638261661448142890) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 7527172407557188288576) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 93469226123276) (lf 15101305037) (lf 15101305037)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 139648178307096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 15101304993) (lf 1071946878649925644) (lf 15101304993) (lf 15101304993))) (node (node (lf 909820593553129611) (lf 3178869) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16040386703) (lf 14227767324) (lf 16040386703) (lf 16040386703)) (node (lf 42336231399437) (lf 122605076070412) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 6567806583544469602324) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509573) (lf 15033983072) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 1008908577555300392) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595473) (lf 1004403883113906214) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177961) (lf 1071984265401319528) (lf 16175177961) (lf 16175177961))) (node (node (lf 1946378251) (lf 8265042144118633463824) (lf 1946378251) (lf 1946378251)) (node (lf 3959857181) (lf 9371783759039157452854) (lf 3959857181) (lf 3959857181)) (node (lf 5973385241) (lf 1062937482117349384) (lf 5973385241) (lf 5973385241)) (node (lf 16980484317) (lf 8707746005082144538672) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 837768490630152220) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377182341) (lf 9298113886230101524552) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 1098971775351734284) (lf 1925315) (lf 1925315))) (node (node (lf 13892722831) (lf 1597475) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 8264952079822667284510) (lf 62125695639569) (lf 62125695639569)) (node (lf 990906280989769924) (lf 122608297689100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139104127639757) (lf 801730904363253796) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087049461892) (lf 9663905808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 1008918473160097832) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 1071979318270083114) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 7231916400593078714404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572064459407374) (lf 9371954874934276915216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 9298113876334496874550) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 6789194527430081380360) (lf 614427) (lf 614427)) (node (lf 17114734817) (lf 8707800059272789360708) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 7315218469) (lf 1144014369366392860) (lf 7315218469) (lf 7315218469)) (node (lf 44535120437257) (lf 139651667968076) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1062957271447273484) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398541) (lf 138549404860444) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816485367955) (lf 109961766567966) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125265038) (lf 1099000914155307022) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666995278) (lf 855777398426681386) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282224791) (lf 1134986279256391696) (lf 12282224791) (lf 12282224791)) (node (lf 31339772715033) (lf 17046683688) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 1044957721847988286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513849524) (lf 9002947946860493013028) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 123708011454617) (lf 837753097467265048) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691372703) (lf 112162668904506) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 792711602964119564) (lf 2056347) (lf 2056347)) (lf 3227907))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879669903) (lf 12885426204) (lf 11879669903) (lf 11879669903)) (node (lf 7969930299079227113608) (lf 139652204838996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 747685509006147604) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 936845489248256136) (lf 1135007169977434147) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852171315) (lf 837768490630152232) (lf 7852171315) (lf 7852171315)) (node (lf 62128917192781) (lf 122609506451536) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 855781796473192498) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307817394325) (lf 7527109330774125920272) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341803) (lf 8265069185507607035956) (lf 4228341803) (lf 4228341803)) (node (lf 1777863) (lf 765686706262343688) (lf 1777863) (lf 1777863)) (node (lf 17114833147) (lf 9002812842170206535722) (lf 17114833147) (lf 17114833147))) (node (node (lf 3557105701) (lf 8855301930079440338968) (lf 3557105701) (lf 3557105701)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 104464342564876) (lf 16980353229) (lf 16980353229)) (lf 3408153)))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 10603446300) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 9372026958916594040896) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 936839987327189004) (lf 843877) (lf 843877))) (node (node (lf 5167521805) (lf 3449251) (lf 5167521805) (lf 5167521805)) (node (lf 1071961176731369614) (lf 1135030259721961500) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 59928551661581) (lf 116009482878988) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 7674638249566820237332) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371656237060) (lf 7084234350616960499728) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 918839882200645672) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132506252353741) (lf 950356289807319082) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177905) (lf 6789149506826970382372) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671579275) (lf 7600977371862391160848) (lf 10671579275) (lf 10671579275)) (node (lf 8389091357) (lf 105565330604086) (lf 8389091357) (lf 8389091357)) (node (lf 15101272277) (lf 6789140484234552836104) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529118) (lf 8707908134668730171440) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 1080962874132037660) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 138551887888456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 882802288551657484) (lf 1597603) (lf 1597603))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 13892706439) (lf 13892706439)) (node (lf 16174686353) (lf 7084369466302363254814) (lf 16174686353) (lf 16174686353)) (node (lf 1062970472298815684) (lf 134154579509260) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127590605) (lf 936838893184614436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910023) (lf 86871082516496) (lf 1677910023) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 1008919572671741992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 1004403883784994864) (lf 1728707) (lf 1728707)) (node (lf 13724904574675183108148) (lf 8781442902787499622436) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 8191210140627843104918) (lf 810731499300290584) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956087) (lf 138550679928886) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 7674647250169005228040) (lf 1810643) (lf 1810643)) (node (lf 16980517057) (lf 8781713156148537688168) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 401445) (lf 954865381221548060) (lf 401445) (lf 401445)) (node (lf 99135754527527676485861384) (lf 123159127523406) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1062977062656868364) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750792) (lf 1144021518340046878) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602945163411) (lf 9371873817837565493278) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 1062965520469164052) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 1062942981286101034) (lf 17114734831) (lf 17114734831))) (node (node (lf 31337759285257) (lf 7600869285471334072336) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 100067638165556) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 936856480203276356) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 8707655927592038826022) (lf 2023543) (lf 2023543))) (node (node (lf 1008911880453079192) (lf 10200875032) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200686117023) (lf 9298113878533520130106) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 738671705165299724) (lf 8389402717) (lf 8389402717)) (lf 3293449))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468647) (lf 954873077803057180) (lf 16040468647) (lf 16040468647)) (node (lf 8560262142083443753096) (lf 9372081019704308629600) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 828750302298963988) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3422724115) (lf 13087752250) (lf 3422724115) (lf 3422724115)) (node (lf 3825639445) (lf 1008905279020367912) (lf 3825639445) (lf 3825639445)) (node (lf 53331750363153) (lf 130856850292846) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695729) (lf 1044936279357980728) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119307817394313) (lf 9371783738148436525072) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911211163) (lf 116560312827956) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 1044909887320064008) (lf 2023635) (lf 2023635)) (node (lf 17114816747) (lf 8707718980185845383210) (lf 17114816747) (lf 17114816747))) (node (node (lf 125356406513826) (lf 8855355973274968883224) (lf 125356406513826) (lf 125356406513826)) (node (lf 4362543153) (lf 8855355995265201438784) (lf 4362543153) (lf 4362543153)) (node (lf 1040479) (lf 129753110380556) (lf 1040479) (lf 1040479)) (lf 3391773))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192706764834) (lf 116558433779736) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115288670369) (lf 8855365002464456196160) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826975) (lf 792723697592205324) (lf 1826975) (lf 1826975))) (node (node (lf 900803498022609030) (lf 3342703) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11476983951) (lf 1008918473160097820) (lf 11476983951) (lf 11476983951)) (node (lf 13893214411) (lf 116007603634184) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 1098966279941685268) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171285) (lf 837769590141796392) (lf 7852171285) (lf 7852171285)) (node (lf 123709085573325) (lf 1004399484933111844) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 936856485370658884) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969822190145161576596) (lf 8855301925681393827856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 131953475846196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 7674512142180183867400) (lf 2023623) (lf 2023623)) (node (lf 2072701) (lf 7674674293757002055728) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 109955994943516) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 828755793682972684) (lf 1876163) (lf 1876163))) (node (node (lf 43432789794823) (lf 3359103) (lf 43432789794823) (lf 43432789794823)) (node (lf 3288670225) (lf 1144052852273938460) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 96762593673228) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722662989) (lf 8707691946493453205524) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117108257235077) (lf 837748699420655632) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 12885426216) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 1004407181917274154) (lf 132505178546321) (lf 132505178546321)) (node (lf 16174948529) (lf 7010528450110397169700) (lf 16174948529) (lf 16174948529))) (node (node (lf 1946329101) (lf 8265069165716397735952) (lf 1946329101) (lf 1946329101)) (node (lf 8389140509) (lf 112162400469046) (lf 8389140509) (lf 8389140509)) (node (lf 14564270233) (lf 6494001586253917896712) (lf 14564270233) (lf 14564270233)) (node (lf 17114816751) (lf 9002839868166017318962) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578863022218) (lf 864791188308672540) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13490512007) (lf 9298086866831360507980) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 1062947375842476044) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854093) (lf 98966985670684) (lf 26939175854093) (lf 26939175854093)) (node (lf 92484965266054652776169490) (lf 7084387480700872769566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100948774286038799349235726) (lf 1004399483456716814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598604) (lf 792724804620124198) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893331) (lf 900799095143464976) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 1144030862041055272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 1062965522348212272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 8560118002699601379364) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 106113677910169) (lf 918817891967795224) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216672799) (lf 8855301948771138011194) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 8560145008904202862600) (lf 2056415) (lf 2056415)) (lf 139654889996480))) (node (node (node (lf 22541666230281) (lf 3440987) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315267597) (lf 1144016568389681180) (lf 7315267597) (lf 7315267597)) (node (lf 128107132035269) (lf 123159530176596) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1062937482520002574) (lf 15638257863) (lf 15638257863))) (node (node (lf 114909770817679) (lf 1080971125033140276) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 9298167906335885885470) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 116009886548010) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 882802294725836848) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573028832560971784) (lf 6863008529720864587792) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288703129) (lf 8855301945472603127860) (lf 106115288703129) (lf 106115288703129)) (node (lf 778263) (lf 1062977069569114216) (lf 778263) (lf 778263)) (node (lf 17114783975) (lf 6567833617236861780010) (lf 17114783975) (lf 17114783975))) (node (node (lf 319523) (lf 9297969744653746339864) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 9298239979323086733370) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 1062930883167813644) (lf 6241755165) (lf 6241755165)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 9298239960631389061144) (lf 15503646887) (lf 15503646887)) (node (lf 869299194036617376) (lf 9298113881832055013440) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457348696) (lf 936838887815544844) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 16040419471) (lf 1144026463994478620) (lf 16040419471) (lf 16040419471)) (node (lf 13893197963) (lf 950352988990685192) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 7231862348601457147924) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 1008922875703066708) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 12214255656) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 1062972118612672548) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 1062963872007028816) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 7527172381168909221904) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 7084387493895012302902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 828750301493657608) (lf 1777753) (lf 1777753)) (node (lf 16980599021) (lf 8707718983484380266544) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 327708) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377215173) (lf 113263120072776) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 1044928579017981964) (lf 1892547) (lf 1892547))) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 7583703057) (lf 1008893184392364062) (lf 7583703057) (lf 7583703057)) (node (lf 130306960662733) (lf 116010825220108) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 747687708834709540) (lf 8389501005) (lf 8389501005))) (node (node (lf 954846693886673028) (lf 927820693310242832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 1008916274136809512) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906966672) (lf 1044951123436044330) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16846332147) (lf 8781415881189735350308) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777399830) (lf 8855446040869469945872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1024029) (lf 9371873831031705026614) (lf 1024029) (lf 1024029)) (node (lf 1007699) (lf 8707610875103090622472) (lf 1007699) (lf 1007699)) (node (lf 17114833137) (lf 8560226100085774745656) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 10134560903) (lf 10134560903)) (node (lf 7315267627) (lf 1008906378532012060) (lf 7315267627) (lf 7315267627)) (node (lf 1646665) (lf 9298167931624653324364) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1062950674377408524) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 1335324) (lf 44533509398543) (lf 44533509398543)) (node (lf 102816619602099) (lf 105563719991326) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297862) (lf 1004417075643023374) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929871) (lf 1062940782262845478) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671546515) (lf 1008885487810969616) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813337) (lf 16107044904) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206549) (lf 1044957721445335096) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705544077493) (lf 8707718976887310499876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 123708011454623) (lf 86871619387416) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405471) (lf 8855337977568157040698) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728667) (lf 8781587002582412951560) (lf 1728667) (lf 1728667)) (lf 3162371))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 892941) (lf 954868679756480540) (lf 892941) (lf 892941)) (node (lf 128107132035209) (lf 9298239993616737894484) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 8707691943194918322190) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844690577) (lf 12214255651) (lf 114910844690577) (lf 114910844690577)) (node (lf 64325255864371) (lf 139648580960286) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395977) (lf 116010826072120) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1071953479075741744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462601) (lf 9297978747454954586128) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532881048) (lf 109963242962996) (lf 105565532881048) (lf 105565532881048)) (node (lf 103367511432038938879508502) (lf 87970057125896) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523849851) (lf 8707655929791062081578) (lf 8523849851) (lf 8523849851))) (node (node (lf 1400995) (lf 102264782405656) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 7600959383852160712768) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980386013) (lf 96767761055756) (lf 16980386013) (lf 16980386013)) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 9372080980121890029592) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 15101272225) (lf 1098968476816801804) (lf 15101272225) (lf 15101272225))) (node (node (lf 15944059559941) (lf 3277173) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780697633505422) (lf 1135023662652096540) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 59928820162629) (lf 116008409006092) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 6789167512429386874900) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 1080966172666970152) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 1004407181648838694) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 1071986464424575084) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959660571) (lf 8855337954478412857360) (lf 3959660571) (lf 3959660571)) (node (lf 8389091381) (lf 7600923349557583544374) (lf 8389091381) (lf 8389091381)) (node (lf 6510288969) (lf 1071944681372106760) (lf 6510288969) (lf 6510288969)) (node (lf 1139548161054703836) (lf 8560226095687728234544) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 864790088797028380) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 801737494051029004) (lf 1925283) (lf 1925283))) (node (node (lf 10671480971) (lf 810737552788455440) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446929) (lf 98966650126366) (lf 62126769446929) (lf 62126769446929)) (node (lf 1062963875027697860) (lf 116011630624780) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104396091621) (lf 828752502127525924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087250813060) (lf 1134986279256293392) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957911) (lf 1080976068271767592) (lf 101717107957911) (lf 101717107957911)) (node (lf 942163) (lf 1098994318964588586) (lf 942163) (lf 942163)) (node (lf 2007157) (lf 7674638258362913259556) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282395) (lf 138548129792016) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244511) (lf 123157516910646) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 7674638242969750470664) (lf 1007643) (lf 1007643)) (node (lf 17114734785) (lf 8707908152260916215888) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 352269) (lf 864793387331960860) (lf 352269) (lf 352269)) (node (lf 57729259970569) (lf 9372081008709192351820) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1044949469739221004) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 878300893987373086) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213615283) (lf 112160789856286) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 116009215361044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 882798996190953514) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159239) (lf 1143993478645350416) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 1144052852273938472) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406036) (lf 1062965523287736382) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1103514964915290292) (lf 8707908128071660404772) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 123708011454609) (lf 864774695634141208) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117047) (lf 8855364999165921312826) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 828740400519954444) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293443))) (node (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040468651) (lf 1135012667535654940) (lf 16040468651) (lf 16040468651)) (node (lf 8560226109437932765320) (lf 9372081013107238862932) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 765699907515662356) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 936845490254913678) (lf 1135007169977540662) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 29140480991253) (lf 864790088797028392) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 127558315409512) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 936846589766008882) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094446217) (lf 7600896307069098344464) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840811) (lf 113261777895476) (lf 3959840811) (lf 3959840811)) (node (lf 2023641) (lf 792708304429219848) (lf 2023641) (lf 2023641)) (node (lf 16980599027) (lf 8560118005998136262698) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274414891845003001860) (lf 105563317338136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592313) (lf 9298059838636526469184) (lf 4362592313) (lf 4362592313)) (node (lf 1135030266232471756) (lf 107762877497356) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3424537)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 1134993975837704220) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 138551351017536) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1044926379994693644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167620109) (lf 3187075) (lf 5167620109) (lf 5167620109)) (node (lf 1071961176731336846) (lf 16107044892) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114947140) (lf 122606552645644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 8560081965106489327636) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190675) (lf 7822104113566684741648) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 927847081589604392) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085556881) (lf 1004399485335765034) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 8560036937906308562980) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550660251) (lf 8265060158517142978576) (lf 12550660251) (lf 12550660251)) (node (lf 532533) (lf 9371810780636921724982) (lf 532533) (lf 532533)) (node (lf 14564368585) (lf 7010501413119470108680) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 8781695110963702595632) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11074183301) (lf 11074183301)) (node (lf 89462576903014139050622984) (lf 12080021532) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 936845484885409804) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892837519) (lf 1080953530431176720) (lf 13892837519) (lf 13892837519)) (node (lf 132504104607889) (lf 7600878300367170224158) (lf 132504104607889) (lf 132504104607889)) (node (lf 1695823) (lf 1004384090293698574) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 1044925284241702948) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691192343) (lf 810727101253877776) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 1080977167783411752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 1004407182319927344) (lf 1990867) (lf 1990867)) (node (lf 112434676543674628493180980) (lf 9002803831672416895012) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 8191210140627843104910) (lf 819738698689249304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956063) (lf 139650191573046) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 7674674271766769500168) (lf 1810635) (lf 1810635)) (lf 16980385985))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288637453) (lf 1008908577555300380) (lf 3288637453) (lf 3288637453)) (node (lf 128106595147973) (lf 9298167932724164952142) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 1099008059235991564) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605734408) (lf 327715) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213598867) (lf 8265096195010743402526) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434573) (lf 1098994317488193556) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 1098971778305130538) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330428896601853558792) (lf 8855247882485865283600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94298575369917379513745432) (lf 9297978767246163886132) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974937) (lf 1062965523690389572) (lf 974937) (lf 974937)) (node (lf 8523800691) (lf 8560118003799113007142) (lf 8523800691) (lf 8523800691))) (node (node (lf 1008911880453079184) (lf 1134990677302902808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819325111) (lf 8855446063959214129210) (lf 12819325111) (lf 12819325111)) (node (lf 6510321693) (lf 765693303332175884) (lf 6510321693) (lf 6510321693)) (lf 3211535))) (node (node (node (lf 684626317392527492) (lf 3211625) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819243151) (lf 1008916274136809500) (lf 12819243151) (lf 12819243151)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 936836693356052500) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 82814444134824463330082835) (lf 12886237248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852204085) (lf 1080962874132037672) (lf 7852204085) (lf 7852204085)) (node (lf 62127843385361) (lf 1004393987374891044) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 1062950677867495480) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119309428072601) (lf 7379562399781945344016) (lf 119309428072601) (lf 119309428072601)) (node (lf 138001528610987) (lf 9298113875234985246772) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 1062924286097981448) (lf 1728663) (lf 1728663)) (node (lf 17114816699) (lf 7674728333653995716650) (lf 17114816699) (lf 17114816699))) (node (node (lf 125355399856260) (lf 112160387203096) (lf 125355399856260) (lf 125355399856260)) (node (lf 1441187619047669808) (lf 112163071557696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 130852622024716) (lf 778271) (lf 778271)) (lf 3440925))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 9371900836136794882072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953526449) (lf 113262583201856) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 828752495148040204) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609028) (lf 3375473) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040419495) (lf 1080976068271767580) (lf 16040419495) (lf 16040419495)) (node (lf 15772262603) (lf 122604673400840) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 6493992585651732906004) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 927853686511222860) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 927841584031383592) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178595533) (lf 1004407181514620964) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 1062957274937262148) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7969822186296669536392) (lf 105562780467216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 138550545711156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 738678308946083848) (lf 1630359) (lf 1630359)) (node (lf 8389615733) (lf 8560118009296671146032) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 112155286634524) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 8855355999663247949896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 855777391849848844) (lf 1876131) (lf 1876131))) (node (node (lf 9961593089371192508422) (lf 3383707) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703081) (lf 810734797835272222) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323595) (lf 116010288283660) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 9002839851673342902292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136316053) (lf 864770297587531792) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930803) (lf 1135012667535654952) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353681) (lf 950367284923760682) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 7674611236765148987428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10478164980977407000588) (lf 8855364976076177129488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 434205) (lf 9298077847537477845046) (lf 434205) (lf 434205)) (node (lf 761931) (lf 6789149491433807593480) (lf 761931) (lf 761931)) (node (lf 17114783983) (lf 9003074055346641010738) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 3288686629) (lf 900819985864507420) (lf 3288686629) (lf 3288686629)) (node (lf 15503843527) (lf 116561923440716) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 882806686598234124) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 107214463729692) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031319406406334308386) (lf 102265185058846) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929465358) (lf 1004400582968360974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399366860) (lf 828753601639153702) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10671562903) (lf 918813493921382416) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 15033172008) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 1098994319367241776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 8707691955289546227748) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123705863954585) (lf 1080947480969052184) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732696719620923932726) (lf 105565599039546) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1826971) (lf 7674728314962298044424) (lf 1826971) (lf 1826971)) (lf 1144052859925168320))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 303117) (lf 900825483422728220) (lf 303117) (lf 303117)) (node (lf 128107668906181) (lf 9298167936022699835476) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1071944681774759950) (lf 15638257831) (lf 15638257831))) (node (node (lf 97317584773257) (lf 12080021539) (lf 97317584773257) (lf 97317584773257)) (node (lf 1482805) (lf 131951999451166) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 122606956314666) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 936845490254381104) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954929301) (lf 7084369458605781860368) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565532897460) (lf 105565196386356) (lf 105565532897460) (lf 105565532897460)) (node (lf 974919) (lf 1071986467847127148) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 7010555475006696325162) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 140200551866527) (lf 138550948364346) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369885) (lf 90170691190796) (lf 8389369885) (lf 8389369885)) (lf 3522833)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 9372026936926361485336) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 1044925280483049484) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 12819161231) (lf 13825064988) (lf 12819161231) (lf 12819161231)) (node (lf 8634004080183119200394) (lf 1004407179635572744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 9002749779680795328532) (lf 16040960235) (lf 16040960235))) (node (node (lf 29138736029701) (lf 1008922877850550356) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702322573477) (lf 1135007169977434152) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858284177) (lf 950352991003951142) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194321) (lf 1071971071261786192) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080612379) (lf 7600959357463881646096) (lf 2080612379) (lf 2080612379)) (node (lf 532539) (lf 7600896327959819272246) (lf 532539) (lf 532539)) (node (lf 6510288981) (lf 936836692550746120) (lf 6510288981) (lf 6510288981)) (node (lf 16980549869) (lf 7674728336952530599984) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 138546786926620) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 9298086864632337252424) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1062942977795899404) (lf 1892515) (lf 1892515))) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416572945) (lf 10603528222) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960629957) (lf 122607894986764) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 765702107344224292) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087250813074) (lf 1008885487810871312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407855638) (lf 1080973869248479272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906933904) (lf 1062965521945559082) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662515) (lf 6789194542823244169252) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11658900736126495391772) (lf 8265096208204882935862) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 679963) (lf 6494019600652427411464) (lf 679963) (lf 679963)) (node (lf 17114833121) (lf 8707908139066776682552) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 11208302727) (lf 11208302727)) (node (lf 352293) (lf 12214255644) (lf 352293) (lf 352293)) (node (lf 40136939708425) (lf 9298239989218691383372) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1071957873766367244) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 548892) (lf 26939175837705) (lf 26939175837705)) (node (lf 100617462112403) (lf 9371810767442782191646) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 1062965520066510862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856897103) (lf 792727003643379754) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12282159251) (lf 1080943082922639376) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 1135039055815114792) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 1062965522885083192) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 8707800041680603316260) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 106113677861009) (lf 810731499300388888) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117051) (lf 109963645616186) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056395) (lf 9002947931467330224136) (lf 2056395) (lf 2056395)) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879669927) (lf 1008911876090232860) (lf 11879669927) (lf 11879669927)) (node (lf 128107668906121) (lf 9372026969911710318676) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 8707800029585975410702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 792721505079378056) (lf 12214362166) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 3557187621) (lf 9372080983420424912926) (lf 3557187621) (lf 3557187621)) (node (lf 62127843418185) (lf 122607895838776) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 1098975076840013872) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88520954912905) (lf 9371765723749927010320) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 112162266251316) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 738665108095467528) (lf 1777875) (lf 1777875)) (node (lf 8389615675) (lf 9002803834970951778346) (lf 8389615675) (lf 8389615675))) (node (node (lf 1466531) (lf 7379562404179991855128) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 7822320312737077985344) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 97867272699916) (lf 14832804045) (lf 14832804045)) (lf 3293461)))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 810734797835190300) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 15101206689) (lf 792724797103849484) (lf 15101206689) (lf 15101206689))) (node (node (lf 1946296333) (lf 3309941) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176731369638) (lf 1080987063388209180) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535388872717) (lf 14161281036) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 9002776801278559600660) (lf 16846282987) (lf 16846282987))) (node (node (lf 83417800140907063963435012) (lf 16913031292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 12482723880) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 1044957720237375526) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 1099008062188847212) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3959676955) (lf 109960827043856) (lf 3959676955) (lf 3959676955)) (node (lf 483357) (lf 8265006136212335362102) (lf 483357) (lf 483357)) (node (lf 6510288921) (lf 6125057697579801018376) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 8707800048277673082928) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 57728186064937) (lf 900818886352863260) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 8855446071655795523656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 828759092217905164) (lf 1990851) (lf 1990851))) (node (node (lf 13892706443) (lf 878300893047848976) (lf 13892706443) (lf 13892706443)) (node (lf 12953460881) (lf 9297969747952281223198) (lf 12953460881) (lf 12953460881)) (node (lf 1062970472298815690) (lf 122609505796108) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057823949) (lf 855774099891798052) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 1143993478645252112) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 1135019264605519912) (lf 135802102669491) (lf 135802102669491)) (node (lf 679955) (lf 950357389721616432) (lf 679955) (lf 679955)) (node (lf 68727329169461) (lf 8560081973902582349860) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88521357582479) (lf 139647641436176) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956091) (lf 9298167919530025418806) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 8560081958509419560968) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114603713) (lf 8781695128555888640080) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 892971) (lf 918836583665713180) (lf 892971) (lf 892971)) (node (lf 99135754527527676485877828) (lf 116562057658446) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 1062963868517138444) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389073414974177288) (lf 10603487262) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619585683) (lf 9298077834343338311710) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 950352989795991572) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 936842191719497770) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6715326495144419672198) (lf 6715425569931664982032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 7822239241346715402292) (lf 35737953542169) (lf 35737953542169)) (node (lf 9002984002601856041108) (lf 1062972120357503038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298262528114529304756) (lf 6789194543922755797030) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 864779649745617040) (lf 954846689523728408) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575583) (lf 9371873833230728282170) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 936826793187459084) (lf 6510321749) (lf 6510321749)) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 3162467) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819243175) (lf 1144019866924613660) (lf 12819243175) (lf 12819243175)) (node (lf 8560262138234951729288) (lf 131956428636256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040680) (lf 792721505279934484) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7674638256168252850312) (lf 1135014320695902262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 918833285130780712) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 129756533358700) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 1062947379332612146) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119309428007061) (lf 8855274904083629555728) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115755) (lf 8265096207105371308084) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 828737101985054728) (lf 1777815) (lf 1777815)) (node (lf 16980598971) (lf 8707691958588081111082) (lf 16980598971) (lf 16980598971))) (node (node (lf 125906229436549) (lf 7822320290746845429784) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592305) (lf 7600977398250670227520) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 114359947362316) (lf 794719) (lf 794719)) (lf 3522841)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 98959536488476) (lf 26940786663433) (lf 26940786663433)) (node (lf 55530505183301) (lf 139650862661696) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 1062940778772611084) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 1071961176328683662) (lf 1135039055815114780) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344237589254090412032012) (lf 116009617113100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 8707655917696434176020) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 83572547584016) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296319124) (lf 954868679756480552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132505178579089) (lf 950357389318963242) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145169) (lf 8707610890496253411364) (lf 16175145169) (lf 16175145169))) (node (node (lf 12550627475) (lf 8855355968876922372112) (lf 12550627475) (lf 12550627475)) (node (lf 4362510365) (lf 7822320307239519846454) (lf 4362510365) (lf 4362510365)) (node (lf 14564368537) (lf 7674584199774221926408) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544365527102) (lf 8781713125362212110384) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1135006070465789980) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 9372081006510169096264) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1044931877552914444) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 13087408144) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131954281685136) (lf 8855256897381701435422) (lf 131954281685136) (lf 131954281685136)) (node (lf 61028331806735) (lf 122606285078542) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416036) (lf 1062939682751217700) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2080563219) (lf 819734300642836496) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 1080980466318344232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 950367285326413872) (lf 1728659) (lf 1728659)) (node (lf 13724936101521842143284) (lf 6789203550022498926628) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 8191210140627843072142) (lf 837753097467166744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 34638576148511) (lf 7600923351756606799930) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 8560117987306438590472) (lf 2056413) (lf 2056413)) (lf 16175079617))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 7315267621) (lf 1080966172666970140) (lf 7315267621) (lf 7315267621)) (node (lf 110514274869385) (lf 131955220676686) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 792721504877281294) (lf 7449927719) (lf 7449927719))) (node (node (lf 88520417992841) (lf 548904) (lf 88520417992841) (lf 88520417992841)) (node (lf 6863008549520194945170) (lf 8855392005370522796062) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523155985) (lf 116009483894820) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718443) (lf 801737501433020464) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573011789929414664) (lf 98965710602256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719541) (lf 7084387492795500675124) (lf 106115288719541) (lf 106115288719541)) (node (lf 729111) (lf 1098994320709419076) (lf 729111) (lf 729111)) (node (lf 8523800631) (lf 8707691956389057855526) (lf 8523800631) (lf 8523800631))) (node (node (lf 8265006124671624741008) (lf 7084360455804573614104) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911309471) (lf 123157785346106) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 792714901499052044) (lf 6241820749) (lf 6241820749)) (lf 3293455))) (node (node (node (lf 7379382255801213173892) (lf 3309929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583345) (lf 13422362652) (lf 16040583345) (lf 16040583345)) (node (lf 5302231115) (lf 139654083887216) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 1044923084413141012) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864341) (lf 12080021544) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192721) (lf 950352990869733412) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 1098979474886524984) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428007049) (lf 7527136352371890192400) (lf 119309428007049) (lf 119309428007049)) (node (lf 102816351084699) (lf 123157382692916) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 720654014831771656) (lf 1827015) (lf 1827015)) (node (lf 16846315707) (lf 8707800044979138199594) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026919682161262724) (lf 9298077831044803428376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 9298077853035035983936) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 134151156957196) (lf 1843423) (lf 1843423)) (lf 3359007))))) (node (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 123155503644696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953526433) (lf 9371873836529263165504) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738600517712) (lf 855774093314916364) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 13690830876) (lf 12819193999) (lf 12819193999)) (node (lf 13758980235) (lf 116009215262728) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582792) (lf 6567779561946705330196) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 29138736029715) (lf 13691805772) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740181) (lf 954863182198259752) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858316945) (lf 1004417077119418404) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107241) (lf 1071964474192019524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969822190145161576584) (lf 9298023783451228373008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998013082) (lf 139650057355316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 747685508200841224) (lf 2023575) (lf 2023575)) (node (lf 8389566573) (lf 8707691961886615994416) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 123151745089564) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747322053) (lf 8265069196502723313736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 882798990016725004) (lf 1925351) (lf 1925351))) (node (node (lf 9961593097067773902854) (lf 3408255) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362477585) (lf 837756396002148382) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871749) (lf 122607358050316) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389533805) (lf 8560226080294565445652) (lf 8389533805) (lf 8389533805))) (node (node (lf 117110136283269) (lf 900799095143366672) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 1144019866924613672) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906966728) (lf 950373881993625642) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852679219) (lf 8560054952304818077732) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302559) (lf 9298086833846011674640) (lf 1302559) (lf 1302559)) (node (lf 1024053) (lf 113261912113206) (lf 1024053) (lf 1024053)) (node (lf 1007709) (lf 7674593206973476683784) (lf 1007709) (lf 1007709)) (node (lf 17114718399) (lf 8707718987882426777656) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 2617368583) (lf 2617368583)) (node (lf 401451) (lf 918834384642424860) (lf 401451) (lf 401451)) (node (lf 13893165191) (lf 8855446073854818779212) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 936849882931986444) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 102265520603164) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 9371783745845017919518) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929432590) (lf 1004403881503293454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 936839992696242214) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 927820693310341136) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 1135030259721961512) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 1062965522482430002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 9002839860469435924516) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 106113677910161) (lf 10200776728) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405495) (lf 9298023806540972556346) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 8560226073697495678984) (lf 1728715) (lf 1728715)) (lf 139654084690112))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (node (lf 892965) (lf 918839882200645660) (lf 892965) (lf 892965)) (node (lf 128106595131529) (lf 9371954912317672259668) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 6493992582353198022670) (lf 16040911015) (lf 16040911015))) (node (node (lf 114909770817673) (lf 12080930868) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825639475) (lf 9298239963929923944478) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412305) (lf 96767761342512) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762366017742) (lf 1044931881311469616) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954929289) (lf 8855256889685120040976) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717040857240) (lf 7600959377255090946100) (lf 101717040857240) (lf 101717040857240)) (node (lf 581655) (lf 1099008065611399276) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 7231916403891613597738) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 7527091320773662916632) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 139650460008506) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 91270202834956) (lf 15101305045) (lf 15101305045)) (lf 3391763)))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1138823) (lf 1138823)) (node (lf 127005875298439) (lf 138548666662936) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 123158187999296) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 1062939679260966924) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 16040583335) (lf 1144027563506122780) (lf 16040583335) (lf 16040583335)) (node (lf 1679437) (lf 950373879711924232) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 6494019607249497178132) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 954865381221548072) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085573265) (lf 1004399485067329574) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194289) (lf 1062977066146562152) (lf 16175194289) (lf 16175194289))) (node (node (lf 1946378259) (lf 7822320286348798918672) (lf 1946378259) (lf 1946378259)) (node (lf 483381) (lf 102266795671606) (lf 483381) (lf 483381)) (node (lf 5973385289) (lf 1044923083607834632) (lf 5973385289) (lf 5973385289)) (node (lf 16980549853) (lf 8560172052492199690288) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 819754091852234780) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 116561655005256) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1071950177184858124) (lf 1990891) (lf 1990891))) (node (node (lf 10671497359) (lf 3539327) (lf 10671497359) (lf 10671497359)) (node (lf 62126769446953) (lf 1134993975837786142) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854109071898132676) (lf 116011227922444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 792723705108496420) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230218758660702340) (lf 1080943082922541072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 13422362664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8855446076609772716176) (lf 1071972721200316458) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16846315699) (lf 7010555471708161441828) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777367054) (lf 9298167898639304491024) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 7674611221371986198536) (lf 1007691) (lf 1007691)) (node (lf 17114833089) (lf 9003074058645175894072) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 2885984269) (lf 1135007169977434140) (lf 2885984269) (lf 2885984269)) (node (lf 57729796874309) (lf 138552156323916) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1062953972912341004) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 1597468) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945179827) (lf 7822320294045380313118) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 1071979316391034894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 801734202898137130) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546503) (lf 9664004112) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 16912449576) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 1004417078864248894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980596) (lf 8781587017975575740452) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 123705863905425) (lf 819738698689347608) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575607) (lf 8855355991966666555450) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 87970459795468) (lf 1663131) (lf 1663131)) (lf 3195139))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819243179) (lf 1080969471201902620) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443769540) (lf 138552693194836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 738678309751390228) (lf 1908841) (lf 1908841))) (node (node (lf 936836693155233928) (lf 13087719478) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3557187605) (lf 819754091852234792) (lf 3557187605) (lf 3557187605)) (node (lf 44535388905489) (lf 122608298491966) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946225) (lf 828760198708920370) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715631349909) (lf 7084387473004291375120) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228341811) (lf 9298077846437966217268) (lf 4228341811) (lf 4228341811)) (node (lf 1827033) (lf 747672307484426248) (lf 1827033) (lf 1827033)) (node (lf 8523833403) (lf 6789203553321033809962) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 7822284261949826400280) (lf 1351717) (lf 1351717)) (node (lf 9371810785588751548574) (lf 8265042170506912530496) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16980353237) (lf 101165807632396) (lf 16980353237) (lf 16980353237)) (lf 3375385)))) (node (node (node (node (lf 1335435) (lf 3195187) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 1080950779503951900) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 9298239982621621616704) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 828753594659684364) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071953479747289230) (lf 15033171996) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 59928820162573) (lf 14966587404) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 6789194534027151147028) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840616371454885892) (lf 17047249022) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 900825483422728232) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 1062965521677123622) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175177937) (lf 6494001601647080685604) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671579283) (lf 9298059812248247402512) (lf 10671579283) (lf 10671579283)) (node (lf 1024059) (lf 8855301946572114755638) (lf 1024059) (lf 1024059)) (node (lf 5973286937) (lf 6493992579054663139336) (lf 5973286937) (lf 5973286937)) (node (lf 69827243663423) (lf 8781587024572645507120) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 1008905279020367900) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 855780690384781324) (lf 1990819) (lf 1990819))) (node (node (lf 10671480967) (lf 837759150552727568) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 6863008537417445982238) (lf 16174817457) (lf 16174817457)) (node (lf 1062970472097464516) (lf 129756532932620) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 882795697656070180) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080579607) (lf 711647908646338576) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091735) (lf 954876376337989672) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745107) (lf 950360688256548912) (lf 1745107) (lf 1745107)) (node (lf 13724936101522781798452) (lf 8707655926492527198244) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 8191075032088930599054) (lf 83565568294936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356211743) (lf 131953610063926) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 8707655911099364409352) (lf 1827037) (lf 1827037)) (node (lf 16980517089) (lf 8781713142954398154832) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 7315218445) (lf 927843783054671900) (lf 7315218445) (lf 7315218445)) (node (lf 99135754527527676485877768) (lf 8855446074954330406990) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 1071971067906097164) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750796) (lf 13087522846) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213631667) (lf 113260301500446) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 950356288330924052) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 1044928582776586282) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 6862999522521609830416) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 8264961099116549947444) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002017000365523092) (lf 1071979319612260414) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 8560081975002093977638) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1008894837821472912) (lf 1008889885857480728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114341567) (lf 116560715481146) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 87970862497804) (lf 6510321741) (lf 6510321741)) (lf 3547567))) (node (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637135) (lf 918844280247222300) (lf 11879637135) (lf 11879637135)) (node (lf 8560262142083443769480) (lf 138553498501216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 801728704534691860) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 936845490254913672) (lf 12483584058) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 3825639461) (lf 927840484519739432) (lf 3825639461) (lf 3825639461)) (node (lf 62128917192777) (lf 129757338665068) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 1098976176351641650) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715631349897) (lf 102264245534736) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 8855392017465150701620) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 936823494652559368) (lf 1728711) (lf 1728711)) (node (lf 17114816755) (lf 9002839863767970807850) (lf 17114816755) (lf 17114816755))) (node (node (lf 98967120789636) (lf 109961363914776) (lf 98967120789636) (lf 98967120789636)) (node (lf 35738356228145) (lf 8265060184905422045248) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 127554087092236) (lf 778319) (lf 778319)) (lf 3375389)))) (node (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 100059182333980) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336097181701) (lf 7600977402648716738632) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925349) (lf 792726996127137804) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 3391869) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450033) (lf 16912449564) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 116009885581324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 6789203541226405904404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 79167521783824) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 1008911876090232872) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132506252353737) (lf 950360687853895722) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145137) (lf 6494019616045590200356) (lf 16175145137) (lf 16175145137))) (node (node (lf 12550627467) (lf 112159850332176) (lf 12550627467) (lf 12550627467)) (node (lf 532509) (lf 109963377180726) (lf 532509) (lf 532509)) (node (lf 15101272265) (lf 8560027915313891016712) (lf 15101272265) (lf 15101272265)) (node (lf 14093884494345342271550) (lf 9003074054247129382960) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 12550758539) (lf 1144013269854748700) (lf 12550758539) (lf 12550758539)) (node (lf 13893181639) (lf 8265069198701746569292) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 1062946276330831884) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 1144003925214478352) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 1004392886386851854) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218402152652) (lf 1071946882005975076) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080563207) (lf 837748699420753936) (lf 2080563207) (lf 2080563207)) (node (lf 9076626847213796245654) (lf 14227767336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 936845485086998576) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 8560090981101837107236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140077751713934) (lf 864774695634042904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705591) (lf 7822284280641524072506) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810587) (lf 8707691939896383438856) (lf 1810587) (lf 1810587)) (lf 139654890127584))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 13745036271623) (lf 13745036271623)) (node (lf 401421) (lf 12482723868) (lf 401421) (lf 401421)) (node (lf 128107132035271) (lf 138552290541646) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 855771899660582926) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015049) (lf 1597480) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 116558836432926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 122606553661476) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 828759099197292592) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330573028832560988180) (lf 9297969740255699828752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107974297) (lf 102266661453876) (lf 101717107974297) (lf 101717107974297)) (node (lf 974931) (lf 1062972121565462608) (lf 974931) (lf 974931)) (node (lf 17114783987) (lf 8707800042780114944038) (lf 17114783987) (lf 17114783987))) (node (node (lf 1008911880453030032) (lf 8264952076524132401176) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200551866551) (lf 9298167921729048674362) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 882786895388639244) (lf 8389369941) (lf 8389369941)) (lf 3326223))) (node (node (node (lf 900799099506311300) (lf 3342697) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468623) (lf 1144024264971190300) (lf 16040468623) (lf 16040468623)) (node (lf 5302214667) (lf 9372081028500401651824) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 1062937482922655764) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 918844288233209928) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 1135006070465789992) (lf 3557072917) (lf 3557072917)) (node (lf 101553901283135817486237712) (lf 1004396186398179364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 936853186835775550) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6789122479188201341064) (lf 7600923328666862616592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 9298167918430513791028) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 6493893499862860808200) (lf 2023647) (lf 2023647)) (node (lf 16846250171) (lf 8707664940288851722288) (lf 16846250171) (lf 16846250171))) (node (node (lf 1026919682161262724) (lf 7822347312344609701912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575601) (lf 7822347334334842257472) (lf 12953575601) (lf 12953575601)) (node (lf 1827023) (lf 747687700647411724) (lf 1827023) (lf 1827023)) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p25826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x227c09b88730356201e4188806a0b317a428d8616a0af0cb440dc899103541562ed8595113e057c829c86b0fe722643f9505183124062827c829105a229443887fd10de06ac2d4860aa09b180c1f08fcca0970f844055029a0521ff2824c7790eee18ea823c53b0eee1cc2822c6450d05410e300877b07ca1ea2820c5370bda154a81fc5370aa540f6213854ea077191435e50398a6e153a81bc87110dd40d6346870704011fc607f82dc8fdf1fe43f840858fde057a041c083000a02126c1c65f0c8a360a819c55d0c1540c636e86e10c7540be1428380a05b0b2c1c0502b85960e126e6c5f91b9940a64528866a04f180c1e8902582a206e26e6c60b10ce22943fe88a31b99408e4339021914a228a80fc2cb067940762fc875d07721e6a80dc16105f2057280cc5f90eba0f0c3cd501584164046120863aa01f0f740a88fcca00f082c1a1489f8b2a182a42ac8a1113d20ee42a88a110754016298858d0a8e3fb47e34dcd835615a43cd4dcb8292060a402c87110091fe645087f89b5f1ff44528828904305243b2833c8fef1ff445287f6901705147e646c58bfa1b12404c199037119ae2f684270aa1186633586690b1101660f4866b00b1080e32386808403191435f41f3811a174a0f0c7151b5d00060f0881f1042226c440880b1012080c1008619000207ca6e4c1ed01fe0c3c31e4dc78bce154a6e0c645203136ee0108d9d04ca35da6dcc6610c7536ce221801e8847103c2a084229b5f19144494da78c8a1a026c1c7070d05016602c82109b03067c0ce801e991f0f241c047cb8f96000a44ac19d070920560f1832705891f3e3e780028feb194435e47d78b36154a348c4ad094e174a010c0210d2236ca3eac89b10291cee0b087d70fe9045e39d81170faa2252449c6650d01015602a85888873104c21c482380b21622212c40f084a1cec41c888111251fb60f390068f9b079c01f865703f91ce632f86808d23097c6bb43ad8d1e1a442e9420f8c76007c107863b003e1d9c0a9834083ff079c32a872d03fe002416f42c78e5a1d3a010c0211b76403c6c182f9058e35dc129826d1b5d0b0e07c82c2858f1ce46e082c71b9a19540f383ad06da0dbc6dc830d20090eb66d387391b821fb46d780211b760fcc19482c71b9a19540f1900f1b0635dc0d1827304e2372c6c0865d008e081c40587cd10460eb413587831b921a4c38c86bc90f3079c0fd47ed84a635da39ec8151136207a163cda7004236ec16383291b821ce66bb826f203510d6209803f0cae10d233ac413007e195c21b42c79b4e403c6c180211b76402c6e2840f0c8600c42a082c71b8e196c11187390e7a1e0c3f6880b0f9a20cc43c84250cea123c37486a50d8237223f6cdbb0446196c0f182028fab1f543f647398446196c0f188910f9a202c10142c7858e1ce46bb42c7a01637148078d830a82192c1638db903ce07e40fd8d77034640440038733191e405480dc2531b5d406635f90178c4e1a0280ac6930d7a090c3c882cb0aae2922809c6930d7d40466bb87150e7309ac6e442c783c6403c6c180211b7603e43938327058e20543e688912016371432185410e71403e0f3803b201e372432881fa902f227440b500f84d635da806c03b03ef079c0fb44b98aea0d02259c4b90b7612ca43ac5a308ed20de44b88368c7b1cb4170402183ce402c6e2900f004200ec6bb8d830c7a07e41728305062636e46e681e501f21c9c2a081a3022e40343f4463d8076360c6bb80210012103c0f386210c7a192c328865503ea371c6e48dcd0932150421288330f9a202c43a901104ae36ba808c27304e209b46e58d811b4e1a2c32c804703c6186c103872706460b7c6dc500fa01637140f381f703f60b941888305062618f43288d831b7237346e480f90a82079439387870e762244806c7cd102a0b241b9836f1b5e09bc6e0500b83ce00fc32b81faa0131a740478242a00f1954802c72d05c200240ff46c58bce166430b46c18d82187c36250038fc2400645287fc9fff15ac400889910b93fee396830d0ea526364c68fff1ff613b426b89a4931b40047fd899309b62632800d001184a1374614500189ea13a460f4fff89f613bc2718c409ffb25744f0806516d53fee4cc899d09c2262a7fcc0450cb608127fbc08f0ba51a263448ad09feb17f42cf85210c2d1a26556867115c91a1e344861d0d0d3fce10f82131b3d11962ff8fe288b7119422d8588995f32bc65885889fab1dfc3be863a8d2f3f540df84798332007a239c4790ae211ca34ac6970d2a174a7f8c5a303093fbe2d181869fdb21a442bc8a110a91fee42b88990ff53fae2ed81a50c123fa63fc88a110d1127623e849c9fcf122c26945638ad2158c3cd4fe58bfe10fc2418501099914262fe85091fc710fc2684fe1887e17f428484cc9fbf1dd43c94fdd890612ba7edc6010eca1dec3d48fd985160e1a7ebcda31b62088c6da47ef8ffa22943f743838f3606264028871115905fe0c4857502fd0e061c185d107013f560a58197037d3f4e35886b90c753f461cf838d14b53f3e2fd818d1f913f360cd81b89f9723a4473863a9f930edc7e14fc78bea16342ea860a9f8b3f1c7e28b9906962d927e3c9f313d20d1c4f04fc586aa0d3c5ac4fc3828206aa7e0c5d709e612727dfc5f509fa16543074fbd8b2a181a7ddc0ff05bd) (q (ReplayFast.packedGroup 6 0x18a43a650fb887e133287cc487096143de21e84c2a1eb193435e414d82a60532879c0b1099d43c609b818d035143be36d84cea1db1dac3c44fed9fda150a875c5db0c160634874c867200206a23fbc7f70351408e811860aa1cf215c434860a90b3106c2a2849b108621622eec54510ae21a430444558bba106c22a8544a1cb052c00f50e38ed61e6a870c5cf09a5437e048801ea0cf106c782505f8ad622a43d047578906132a3a8c7570c421d4282ac76f077a0e0a827c43d08fa130a802c5b109853fe63048fed0a8d1f4e0a581028c371f4c30d4ff38dd613027f5c69904853ef623e84c0914b176c85348a185960ce244ec0af2129226e25285d291331b3c260489786a23ef201cc03500721542446c1531107013c2c44881807615520a6c14d003d21fe42488408a9f14dc2a748778bea4152432c5f5209d1ff62fa87fc884b190c21246978c061a5a431c5f51fd521862ea900490bf17fc83348458bea417a161c21d1fe507960f282c28bf708947fc41ad8bf606b2307c5f50c1d0b160f282c485930794164420583c60812103c1e3040d10862078420898717dc26145478a62151a2a1c5310a8518362fa860c8f3717e43cd41b18bf606c20d4c5fb035106be2fd81ae8f3b17e43ce47998bf21e623d0c5f90f4113262fb84c8898f17dc26344c18bee1302262c5f70989000e44b80028f9f22743e74835913a20d2421c88d10891f8e44687e28ad722642b548139132204a3e8c8a10fa103ee45080fa904f228442147e7914a1f9a240c827090121764138882907f209c43f47dd90ca1f723ecc8650fb11fae44087ea8f97226c3e5461b90ee186a2dac8630b691f9e42f85b48fa321842da456b90ba15aa240c83f090103ee3f380fa80071f44001509d8ede065484e46078bea181a86ec141035717ec0d550a78b2a18262fa8608a07b166c2f6903c8f3f17e43cf4fc98bf63f2282cc5ef214d3f8e2fe90588a17142c7f148098c0620223f8c1ed0fe13fee32a8ffa8c7b07b431e41ff861a07fa7f3c5ff1fcd07f60f381fc8867104c2194437882610da398c53b0e61040e29e810283f3079c0fc421183d2084230bc5fd0c2d155e29b85568aa314dc2a845558a6e1552246c417091913362ff84cc88931054224424383d6090a267c5ff099d132e2ff84ca89a317fc26844d38bfe134a3d4c6010f5136760108d9c85c307b417042e383da0b8a16fc1ed05bd0b760f682dc9f7707b47dd41bd8c0606f20dbc603036d06e630181b88377180c0dd48898b3e222284ac3dd2129411e3af9046a01307ac80441bf8c0606fa7dec13b0b2a17d40b090531f79436e24184b48e771cec43950d98c521a02853c5370e8a429a86bc5ff087e1622854c5411a8922262fe85e90a26185a438c5f506a242a2423c18d20a120f63818889107920ee438884688ab20ec22a489f8bea227a86ac2cb2101434e23984710c8e198c34050d1828a3f32305c5f50c15433e8058318901717f40e2880aa19b0d7c0929084a19717ec09b81aaa0c3079c83050c9913220f2356c6b30d5a18ea7f1c6db1fc5228e45285f911461e6a863c76f0bf20efc3ae879aa18b176c3b78193078237366e6855d0ab60e0a836c59d20d93f8e30180bb1fc5151629885448a9f153c81e842b0d7d430e03380da9b5f17ec6d750c1887a115a85fc8490fc1222644c8888a17b073c7fa42af869a0abc1fd50bb83ce0c6a85cc03b025507ee18d81fb06391f4e00188650fa5427e1ef909ea16f176c0c6905b8bf6416a85ac2cb07b6058c0ce819f210d41b63a4906ca16704dc0af45538a6e17bc2a94fc38bf60f0c7e150b187b6058a857c531020a151a0fdc03b03f520c603c80f68fcb20c43f24849914a21220b1c7752055056e0b1855d02b5412e2fe81c5209542b627385db0bea11f485587e10fc62294446884910da130c2ac8608a07b14dc81e50ab812e137406b466b8a6e19aa445c88d111542a609d9054a13f0b2c84f50a78856153a3ebc5370bde1d243eb481990322294852c82907f541ce2c89072a0db14dc2f7906ca14700dc1904fd79eae08e47eb50a18d6e17c43c9509f86be20827edc3df03363f6c84a509d87820e0e2fc8382a1370b2c1c082850671426684b831d0e861d2c31d5097824e047c00f50958c0605440cd81bea12716142c1833ca12317bc3c9508d8eca1804846508f8906174a846c3df0ef642243d4508b8d421e4a844c6d90f91421e0a4835f06720cf42b9907d04120614090801ea0df17d42ec876b20dd0cee13683398672161c19d4383870606aa842c149210716740c150818b7a16fc1c2500f8c06403a6d7c1ab1b5e0fea812c5bf0b6e409283fc0791fdd41f6039806d003d216e452885b0ad541ee3af87630c7541e62d990188aa716742a9507785da3aca417c831105d41d6455884d911a2132839c10b02bd41462fd83c320a141c604b8df8a0df1e6c811860a9fb33f648214fcd8c060f947e6506d824a154a834cfd520d1181e2c984f70c0d41ae29d85d2a0d30f6c1c2838705ae4042341c6650d05419e28884d0a0cb1dac80c50638ace0572781c41b1e05418632581f8a067180c81950518ed641447e1505f8b2613e4304503387963f3244fc5db113d21be05781de8ffb20a441688a510e21ff44379033035541762df85d10f25371e29b8dc6a0b7) (ReplayFast.packedGroup 6 0x48d63019235156f0eec1dc83b5156d48d63008603246a2e441d98ac0a46b180430183b1076e2b1a919c57f0c02160430183ef051a0cfa918c3c3077e2b0a917c3bd179148b61f78275067d48ae30085fd0f8d48a62fe860319de32346a4817703b9489e37986590ced2b662ff86010c06489c56c83bf1575489e2ff860107820ef45d54b8d8bfe18045ea83c3171948961af81d8840b011c32d8204a4470d741a05221831a176c0d24b3b89ce13f459d521f830a07628acc58d22b13d262fe860303b5370e33b883f1021207602480bc865f05041e1881d065d366e6cd822f045a370a6cdcf490472366a90ec22b046236c290dc31b0a9a0c6290cc6512406485e3dc86c29d3f485c74f82ff1e79485e17782ed1d1146461ea919090ef04241ab88769fc716840e78fe2a42b10f426f84c2a427139426252118b4207440c15191838e4642907c0bb2129483615a81cd081548269048c2509be310260fc4f1183d482e26d84e11845307e27284f7183d482626c84eb18511b5636a84450995022607e8089003d481e2c9860ea40b139436792050f32156c2b2860922521302902c8ab115a213481b84c10ab21822889c6cf11321d7488948158e4e2052901c6930ca21afa789cf131dd61be4788520181ce12c28ffc10b10e1367e8fe8f431e3608846cf51fda3fa08541168da8a3fb36f410b8f5aa3bf222c4364da39b4608ac10f82371b29368e8ef82310432368a8efd1df1b2d47ee79d82651c8147e68fc8e3d04b238328fcc26504be3cd28fbc035010147d6129824d1c153c9671482651e4947ce19080ff05c547c68f8825304ca3ca28f8ce2d049a383a8f7c12b063d47b6003801502553de6002801102551c1e3838da69bbf377c7bc82531c9d377e12a826b1c4900ce0b6807a805f194443c402b805e00cc0158dde9ff316347fc51eb8fca21ca8f4c1c30371479e04b80daa3c719540fc4971a3c6026c04a8970a3cb37a41268de4a3c7248c04c8a54a3c30e545af51df844a3c5a160ca3b14be0b0452651dd854a07c475751db802a04c2462c8c5012a22d28ecc65103f1475e3308768a3ab13142d28608a3a7175c30451d18bae13c430451cf8076155a8e6c03b007e15428b0d1610c15472e35386a916dd47261d589b8a2f745ec43445af8b5e13028e3c72d238b19343a751c38b32179c8ded039237a40fa8e0c19b03ad46fe81f903901fe46f601e8128a37716f42df838683130f0c0c4914aa37314b4335852a8917122c00f51b789a2133c2c285cf037d19ae2cd866aa36b13d404b8e3a88f346940de81bb029e11e28d9c0a90156007a8d8c2ab1dd1446688c9072a35f1654305518f838e463a8d6c3cb03360e128d5c19b037546a62ba858508e940a681490dca34f04dc8b740ad888e02b42665189a34e0bbc8c451a79cee0bfc758506f8eba41ba8d2c197029606e28d1c73510c1439e2ea90e6865b1d7419647d3832e1f4a8d0c13722e5467e178832ca33b19dc035919b8fb221f28ccc13b10ed465e3ba8384a32b1b3c3cf517d827645f28c9cb7921cb0ea46374ff3829e439244cc4ed08fa10f444c485989da11f47f98858a32302bc0dd4085821616440c68084a31f0f548c6c0af0379462e1ea81bca3130bb473740858282021486e5187a30e096412682651c3d461e8c38e0304a63c7a8c3c24704be38027b6ce4104a63db28c2c03b230719540fe505f887a417a234c5a70c15117e234845f0b11460633186610b111d4e32a8752a2f7209c24f5179a2f245ea451c75d114618228bcc2f122f145fe32881fca2f745ec77b517d826e2afa8bdc2ed1d8145e61808eb0a0af1d7482b88a8a2ef13f430651758bb6063412f81a4a2e7042443b415f8212057a86ac3c721a9228e451886682b7018c0ad41338be21adc257412d82660024096517189e6025c431516f821621da8b6c0bb1fc945ae28e80f0a02b1d1c80a51698116007a8b3c0bb09a545961e8835d212a0b2c19c828307010d2e34987f482bf0d2c0af51639f8e45868818866a2bf105c2e9515d8caa1d328adc8730fca03628acc5d50c1140a68148fc6831306243cf51578cde1c0a80fc5750ae60f1c80f481d903a206c4029079915241e28aac19b02c542e61658163063a0c6c07e90b8a2a706541e0876f1b9945463bd8384a23f027c88f84c4a29f09041c3514d813e06a244bc063112d452e0c68fc2a29311242c450558282415243fc87f093d449689281a8a28f42ac377849ea28b18a43a74fe99fd2182a8a1c77b0f5145060a48186a27f10fc265513da06e183289dc47d0fcd44e62b98587030144de2c38182a26b173c25a4fbd887a3ef22eec5d50b1a13ac20d85dca1cf439c2a35133837e44c605980b7003d3f762828fdc90bf1b6c42f512f85ae1cc2896c5710b0a0612895c48309a544a6426886ca24f05140c351258ace130a891c41908e9448636784c7098a159c88fc5b10351447621f852aa2374084424876b0d9e1e642b284c6a233414c45251178b06134a88ac3eb0371444e42688ab0f3d418e36d84ca88b3130483a879888af116422b854120c544463b283eb0f5141560ca9054a15f1ccc85750a3806a428a887d10b221b3f4c3c9510b8ec20b3c39851098b5e1e62883c5b30f35441611f8386a20740048109079a0f23f0a880c19b037d43fe01a807ca1fb))) (q (ReplayFast.packedGroup 6 0x2b342bf80e913123d2455e40e992da03a40b786010bf617fc3e28c070bfa304c15c8c1909ca16dc65e40e982de15fc2fd87c512c618042ff8c070bfa304c4b782b9164e306427285b719c233c407492431912088453a8ced072a0a045e445b78b8216dc0758cb504d609946af92571a0d25b60b785fb0f8a18041d785c50b86259e1c38bc9072a29d24b1c6010bfe301c13c827704da3304698896f097a33940758d288f8b17ec3e2860302de2b2a3e2c5fb075e05bc1e087c520562f123e2c3c3075e17fc2e285c30bfa48d45c98b95070e09cc13887c5172e0ae44b2809f09ce1c8c66547c58bfa0f0c5ca85ff17261b3c2728cf9199e358404f80eb12c917ee2bf83af056a17ec4b38abb24461f141e083c3171a2b0c4b147c5875e2aec91182b70bfe180c4b682730f89259e2fd857f12ce2aee136896d881233924b3c2b5075e18049118967157625b4561c409157925b64bc83bd12d92af6924827119c92aee2ff860115b22f524b3c6010c062baa2fdc6010c06259c5758abb12ce17142e183af070e09b4138902b056a180420492490bf625b255dc9670b8a170c1d7838704da40ac2ff86010bf62eaa4b3c5c50b860ebc1c3826d04e209cc81582b7056a17fc55d83c3080a102467c8967160a33b46708221042a088c6448cdf1a1233ca4b3d2490d9e259a55dc5ff0c061f163e285fb15751f1630185fb247e2af22fdc405081233b41948ce08aff15fc204857c8b03017406d457f8b8a170c1d7823d070e15fc2c092350bf60d041a18305049a094c64d45fb82de17142e183af047a0e1c13c82770bf60dc43e2496f8bfe18043018acd180e027c4c447c58bfe18042fe860317922b0c5e08bbd013e25bc15c9239178517ee1298c908afb094c64b43f787ee32c21fcc30b07090fde1358d5487eb07b40f58388865f1d7419742c98d3e18ea143cce904b2337a0f1c1e30bf50a062e285c3060a496c1c2416f82de0a041fb82c907f20fdc143828102de0fc41fa923b04be34ea1fac5c50b86328468a83f51a710fe61fb828119590fde14382810f890a1e140816f197a325c676924f19da33a41fb824919de0a1c67243f58616340c91942c9998e0fe4661428182de0a041648cbf04ca3242164c28105920fd49298c9687eb0fc47a480e10afa0fd41478ca68afb15f42bf85810ade0a3c657428185920fc42e285c3060a0e1414083f102de0b242e185c5060a0e1465d857f0b020d0c13b8cfe997717f43018cc9197a489491a42c982de0fc417286010bfa180c67d830506220c4c6858c91197a331465d8cd103b200a40d180f90e4e055c1af811507de1fa41b687d50591342e67d830507e217142e186010c0609ec67f83ef1a070a1c1c44cff87e217f4301835f03b2493267dc16f194233ec13d8cbe99f705bc6508cfb1922093c1378cc099f705bc13d8ca099ef1c9c1644ca1994233dc65f8d0304920a1c67f4cf784b6093c66182871a3532866488ca7193609141438ca082df0fc430085fd02de1f0a219c28f194e096464d428f84ca097c681416f851e33dc1f8809d02de17142e186010bfa180c2db81db03b20d7c0bb87c705020e1418487930e321c5c07842818bfa18043e3857d0afe16042b79235195e097c1358d3b0e3235520b7c5c50b8615f430085fd0b02180c2db8f4903b20d7c0bb816f20da0fbc3e382b901e21c7438b851d0a461e4c18983090e8e040c1c4843303d60a0411f804100b633ec46f801e9a13192c92c428f99ee1f146a4809d07e20a3c684865124b23d2430085fd1a1534e62fe85810c0615bc90f4d0b81e21c5c3e34d0999ee1f146568d0904be34e2684c7c5195a0fe41328d02851f32b41f8828f1a1532b665683f9194d0a3e9158f49051e498c9158f490afe18042fe85810c0615bc928830d062e0cfc1f781d9245a3422147d22b1e9217f42c086030ade498c147872501ce497492852638e3a192c930c0f124b300dc43c522d8b86171414483888f8b35241f885c50b861f1492c922d24b709bc1c44d0b84ca342a92ccf4901ca17f430181d90b8618042fe85810b6e15bc0c2830f24b21e4a3e2c3f10c0217f492d87c4a45b15fc30085810c0648b292dc3f105723d226a4cd4919620fcc6564d49a4b648ec92d8d3b07f2352292dc3f124b63d2292fc6270d7d496e07283f10bfa1604301856f04ca496c9288d0b24bb0c5c90f4d0b84d6342a928c5c30b6e1e4c928525b87e218042fe92598e321f1a92bd20324ab402c258524fa49e0fcc6774cf799ee4954926524f84a6493a92ac3f10c0217f415c87c6a4a7099466f524da49a325a928c6010bfa1f0a927c26f19c9493612f8ce899ef325c12f826b19d233dc1f88719057935063328d118e22369a687cd111a72343c1118d409a9705bc0ec4a818346150424c8a809a2b03747a44d119a2a344410f8d4a9a2b086c11a8d14841b18ac106801ea49719941085249813e32f291ac6010c0648d49249231245f48bc5665249a46a18043018ab91736491e1e08b8aa48b0134108524399c2337c10b8c88a44715fc2c09222a4831024677523f8d9e102467c502b8b8a170c815523d806a01fa684c72501ce061267dd23d1a1233ec1158d149a13087c1098d08a47b340c6a082191a1d41563ae9054a4770fd41f98d38a4731b3c2728cf901d6358291bc5d922a5) (q (ReplayFast.packedGroup 6 0x213443391d4a4af0e94579525387d233241a04fe98bb63fa4910405b8412016a928d1810d0110e62c28439007a11c2882cd812209401e1ed9006a49f3de48fb45478216151a5e0c395178102161e18084a49b40fc2ab859b0869492607f9247807604c221bc03d086d49061348ee8a47f106c523523b8be21adc7ef4cc58236331291cc5a30246010255bc3bb156d477e8ef87029b8f1d246e352358e7e44ba560c06f02a62b02848c1ed03d60e0252bc7492121295652b84d914a9217e058885ea467193c3269038909f213c40381a88c37193c35e441f883e186a918c6270d791d0e3a1910aa0b7176482d4d5786ba355a916c5a30a2e11da662c19d198948ae28d86c4a20b441400f5059a0b206b2914c51d09654896311801ea3d31dec8f452238bd2146430b42a985420a9c154894c9b970d7c6e54fc98b5a3f22020c42d007247340204fbd89ae3ef290fd031197d48763ea81e4a43315dc2e94cb18bd2140c6588756a4231484362520b8b42185a904c8890d0d47d631d86af23e71214120869ea3d31b6465f51d38dca32fa891c43b224546161e19246a22b11f488a5145a28a174a1efc76507be450a8bdc7470e8218ea8aac2a9199d45163bd8cef226f0e1c246c69d0919447626e849ca22b13742614dc78b32371a6d9c4151b6543ee3f080d6997f1d941f487a8887f10fc65f508989ea026483cc6a9093d416680180d6a08f35dc30a8d6aa0671d1c3a090308d671d143598792a03f18748a2501785fe3d1a7fcc61904213fde311862b0d01334631586350ed233427f6c6230c5619fa7f3c14906813ed61a083390ec20b8248dc9d500ce246a2dac56b0b693e3e1528ee89f1b187c80b4f49807607f2792d1f3063539061eb87be9b9b187c31087809b4703fc1704d618d520aac04c8e3e9abf1a4c1214d5788160f4c3df4d5581fe0c1c16f4d5181fe0e126a7c5730aea0cf26a4c72b0f0134e669c8efa9a77187c317874c9a7339fc0ac8d908e9f1cb43a74d318c9a193c2ab4d2989b2474a691c0b108c9346e40090789a2b111c2694d138a221b6c8794d0b81160a6a65fccbf09a2341e05c801e9a0b1d4475244b98ae612e2681c2b7081533fe23a911d08e533ee0d4809d09a533e6026807e99e713ac20d8fed0c111d3e32a874e99e31b943d485cd19db133c269843f0a5d1a562e9869519d933be300877b1fee0e1a676c6e5091933a60f38318932713ac4c94b918f26153e2cd854e958f00e40c04ab7876e0ecc5c849a3956e268c5634ce59dd218547ca4ce187b6228241dc83b111d337e79b824d1ed5334620a85390b11333e354870099971c7438b8f98999309e413a87a8958302ac1048ac0998f09bc1368340998b0b4408144979f1a38e47c784970e223e420a1ce410a823772081c1430205330e2b6857b03052c162b9913680b7051c02d4ac18886016a4c4c079160a26224d1c3b3158110e623b84710c9210e2351c3e32112450a24dc4f509e2136c4d1441d89da1a8c20e849a99830c8418c872d05c532fe05a8fe6997b0f848d54cbb8162143628690fa94a30ed41d88a50996b05441f381bc996315c430b4caf8d9e136c38046338c5a07a40f586330dce0a52560c3b1076a2b02656c5db22c1057e09d815e841b07a41064ca7877248c2650cc1f2411326e272920a806700d40194c97845e487240ac2eb1029194e2ea8ff889031a4c90c40fb8a6a03ea208c411090110de32984368e0f197c3834c91828a47a2646c03703ed32261ae901e9833054488a43dd87ba4552421c145108516de2cc85b698270c5c8c24c078b3641625eac2d3208d2f261b08149242116be36785af0f392ef63b583bb1b99122e26884cf088e122a5d5c60709ee21b444587049087070c819445d809e117422444a189e612844219158972f066c30187750be2174a5c6c2b508152c9e1e4840a960b18ac31186850bf61a0256cc36308152b362cc85e720712b0e20984150c56188c2cf85210d0211ba55ec51710a52aee20986350c4616742a89039024a1d3a554cfb31f261bbc7da45fb8a46214a161cda30bf60b0c78d82291b51262620984150b4611d24b7d1a91fdd25b68fa8f2492cf0f044b1c79b035715a40d541338a3a04ca482c1ef04ce47c21bcc3790ba5170e3b285c29203141409948ff91fe1364275890091ff241426f88fe8267104c20b813290b3175c26c847d22f64562421c84310d9214e209841500f21f162d184708bf7368c6da8f35042e3d5a2e1c1490b1117060a8834088ab10f42f185970836042c2a2845510a6212442c45b78bce154221bc54d086d15fe15586a70e0115f62d385b320b50fde190864d06321cb43a6428181d210ca0b7c6d70da618ea074c6010bfa03a415c82b50f8d03a607483ff01d209bc7a4828081d315fc0b785c101d217fc2db827119920fdc2be85fb05721c6c4bf8d4f019248a22bec3f701d217042db8271199209cc6ab84bd1a9e1c6c2be82bc87ef03a41fb457f82de170407486030bf60ae42db85c304e209b46648d130afe2aa404f89408bf7170491545c382de170407485ff0b6e2c6c136857f1a25170607492408b6f348c1298cb08aff088c10a82211aa234146848c8c8afb16dc67742818afa3392074c16f0b8a170c30083af0bf61f14074827112cd03a60b786010bf617fc3e28c070c06) (ReplayFast.packedGroup 6 0x138c87b511d8bc6025c88e52e58bde174a5dec18d17794b8e0a283e12201423e2f8908ea1870a8c86152e1a17e183296fc0af1979416e0ca905a8acb173c2df85170ac90b1e32a8381061a0b1a928c64b24a111862c48461030d4b760f681e906714a8e31f92a2909f066c3bd83e5070d130e23e884f09854b6e2f68427095d4b661f680bb0f5217342e884d30b0a06fa96bd0090d2607cc12152d581820572969c52b207a14b21d9c3b707662e3a1c5c1ed03d60e2a968c53b05c12c86026923c9307260c59082ab1281260e15182a51305170e30085c2a59f19c44ca52cd8e6a2d3a965d2cb1d5d3c7e12b8f1ea463187491852cb9d9a093c6f552c99a7643d23d1cc1b18121cd45b246958c021e8c34a501788b61a1a744c00905c50c0e7448303202d3cf61808f3ca58f0bc4176514980da01e40b59148a1a3070486852c582f605a42c4433b880a0cea961c4f10c194b0695b8388811305441e781c31922102c0de808904ee15cc1a052bf8a064862883c29121291ff674588668ac720a42b187fd2042156c88352bd828e01c47f752bb8b8e12d295cc15110df06e443781bea56f0f241214e839d063acc1328dee9d073a0c73c81a31bdd3a0e01d88790ca227d677d898f84d637ba164c5390a76171c2e482c89293252473c82fb1d05252617c83031df9246e48d894900d2018c4c7491b923627d295ac49308a2108227fc6ed097a13fa768c36f06e63b4202bc0590422015c2c452b38e2a369a958c00f000e01fa738d2b11cea39bc1098e70a5634ac40d18de4a563068c6f582131bcd47c60628deaa1f7003c003807a909747c413582551c011f460a884c70ba206fa2f2c2bb039a20c22afc5a31b66007c038847088b3027c88f90fa83431a9423e85e50d9e1dac2fc843d11321164425855f104e1f440d0849ea4b72124800818d24b548e603c85a30bda109c3358517247211c408e90f91b654abe38a8686822b03e408a52ad861e3eea955c6cf1d154aa60c690e90c19488602c82110cca11d23fbcfe90aba1fda1c9c39314bd312e2f185e518951fde0c687f724414a9e63b8a9707522df294cc5db24421fe4434860ca52f07247fa522589e602648f5c559217f47ac06b4edf9dbe42fa8c5ca3b0f5e0e645c24089830e060c02480350111451e0f3922503f945160a281c323152b1e2ce8123158d44ee0a2918e836306540a083bd036142ae31f81e3084220d44064f37a1563cda892c3e503363f663bd860122893e8e03384ef0041342e68582429e8f066c3bd8fd88083166c0204f418d36090a176c2ed1e820bdc7d142ed85ce0bb47a34c2989ce30a2745c84920421312704c6930d1e0e1a6ecc313230500ae0158e8b1bb200c47044e8b805200b474551099e5a3d0c10f8f18a17f3abc75982351d7542ae12c826704ca38fa79bcf3704c209ac7014f379e6e097c7074edf9dbe08ac1138ef89dbf3b9c1178ede9d6f3b0473785411d6d41fe30c91488b4b212480091248ab3175c279860c898322144478849206e183430785a50ab2130283ac5f70bae44ea427d0bf21551e8607e81288acb10a425844c78eca1ea2262c4c7098a159488444c986c241fa0d7c4e7223e219c94b9298835b06bc0d685670ad216c42d984c920ea1e823ffc47d09ba027c2f18097031a06a442787ff1006209c3f19146a54b002400282df0c520842951c45308413a2675283011d1145768ae831c99f704d42c28cfaa43f412490f511f9092400488f51d590064754950c84d0ab2131a94cc60d0c1e169494c526d8bb2183255bc7231995268e55b89a2833b067493645438b1a150a897c761225d115e2cb8456977b17645de445589b61152614c4fd09f230a230dc61b09614a7e15580d88eab1cb43aa4967832a4084800876f12cd4a761dd86cf0f3d4a6e370877520660b4c886528182824a0294cc55d109d4a5e2d4860c909f027c42784c4a52b1b949464b29a2062ca2802c4e720094a4e38e871109654a46220846e8ca7043c329528f82aa4522946c3e322851e7e80090210f3a1e7c2d981aaa5171b1c28348658caa1d522b1c3bb105220b44329021206e11a42b14bab8ce22eaa594c8670c1925264a480651651414e829815ca513101c2048f2c9cd30bec3c44dd59baa0334734528799020e0c5dc5285929e01945975283869a0fea2d7c79f0aca16ba93fc73310c1024611f8090a4fb0ae493f427f9fca09fc2804d1589063452865c06324f9201627e88968afb40dc40291af0b52432a1c1c595026e0f0c3ae91610afa16a41c152818eba0e0a93fd1b301e144f689e88aca4fb0d440b050059092400404f81af035a159c80252778b06134233ec67d24ed49ee2d191a9030949e62ba8342a4ef19ec31d5275828e0612887d10f0e8218ec3a3910ea2bf14e48af515da2ba0c62939c4fd0c1d49c64bd84e717d525fe27c84df12fd49be35b8515095d49b616a8102a4d708246704ce983da33a2934c0711fe1141e05885072433120c26745438baa150a890c53d0a760b8a847c4832432134a7eec5ff211d10be21785508d6b17fc24185050daa3f7435a86af20d5341e04f9120816b02d4683526784160a6a932c83510f5447e04f911ea4c70aac667511fa23e159c263525d8dca14062418501227d41ae31d8fd520d5496e23e9125813e44928eac8032002)))) (q (q (ReplayFast.packedGroup 6 0x4c8c9974019919e2304483801911fa1ef44898ac309b6240c22a890f0b6e1ed448a81a1122d006600c89130f6e4cba00cc8c1120e1ba4561890308aa243c2db932e80274cb447c8909117a0a9c460801d119e162c47e8519122613a42948013120e0acc04b88d7201e23bc1a783691bdd004e2948909265a23e4153801d0b1623f445e88c1119e003400c80131112240c03e806510b2235c05e932a90b3105c29c88588a53162c47e932d11f20a9c46784170a7207542948859972e4cba294c2a7003a14a42cf86150826003420a8013263d14a646788bd120e025c0068909054e007428c891309d22304009890300fa14a46bb4519917a2304467800d002614648c68907120601f404b84dd00ca411a2c5c01d0f76397c48a401d917a0a9c46089111212139c00e89150bb24cb447c858b11ae216404e9095112e23ba00ed32d11f2162c46b819b10b2027448488bd07c206fc2ba8cbd1222139c15388c1001a105c29c801d172e4c8c46781df120e243c0958097021637843dc852a90b3162c46b88bd054e2444484932d11f2105c29c90e9122a2e5c85f88cf120e17bc04b90ad121e098442c50e99182244445e84e70bb2429c43987e5119e237c031809501a9397e1d588ce8f4f0eac48a43a3874623f22c5c8bd054e2304488890909ce027c09b88cf031a43a445242a792120a9c2c588d7117a2444273809f119e176c46f809505464b822e1c5db031a139c04f91d5223e4be22c5c909117a0a9c46b809f0026006405e86310a72105431585a1223a4bfc2c592231cca1b9c3d385c30f6a397c47783b711f9162e2d088cf25fe488c48986cf0b16245c3da88fca5ff233c45e92ff120d44760e8906f91fa183e1cf88ce8b171b3c48b87ad265d0a9e99688f9054e412c48842a7a65a23e442188fd028a066c45e890909ce162c48b83e5054e06fa2c5c909117a139c99688f9108623f40a28603082e14e43ca933111de33441dc858b0b461674307906f1206243c4348915104e2e5c467911d120d4cc699688f9108623f448488bd09ce4254153c8cf013a0a9a997c3a312294cb61ca88ce912f225c46f532b813e35f27fbc5a3082610547fb846e9833306414881bc9aef01946bb53238bde104c006801d26461542994c361264f0f3c906518b86c60e448c5532587b232428c6c413001a1054009859f0a3e4c7a0e0c1c1028a4632991d323207144a68e891291f7946361f6918c8b6f104c006801d0b6e2b34991c7490251447620d911c8a33104c20b8518a64314e420a859d0b854c7e03d8470a63b0724915531b8a4a072436253198b6e304c56647d187d61f4228cc5e90a3212c2679c58d19e53cf67688ef0920b219c694484b920a212a176c2ed1e7a0bec176513da27a431a97fc09f25fd4c5e1ea8c90a62b1dbc367879ca17f1dd485f52538b3a154285fc6030336457a76cc5e715753ab62ce9252996b3b6475648ff838e32d2429c4d510a623fa412d0bf0c11000e00188248da317bc81c468b8d161b421d6c3ad20754c4e23d86c719d9463e1b19083824a420a7f5ce151c6a085470141fba17607ea14cc1c70c0602bc96f9191231e0ad47f585cb033215d42c380570c4e199c12182989fd7071c05792df23220ad4149829b03323faa988c5f11fb91ff627286cf0ff94c3e0e492dea61b11dc23984291b654c2e10a8f848ee71d043b9530984ee0d02257c5cf095d4c1e3b082d70679494e0928554a19f0d842ce82cb21aa04948678550a14b0f1c906502f86c24832420c6151c7520c63b292528fff0f341ef82cb06ba40bc45045af828a070482645678772440c1a790a48987408442486cf09d216ba159c09f05661ffc2b384c29007210424f4439a42222242d08521106201e42028187087205fa0d6c6cf1006027c0d64fcd83363f341f285871e8e06ea982c0bb19794c0e1e7835d05960e0419d840aa60316b42b552ff812e373a83fd1cd2305208e411907ea55b1cb495652fd9d9208bc7555011a0220a6283bd0771ddd18a6314876705c20cf23f7c7ef20e54a8e01392a2a5f73d6c1158f54a5f306a443392658aba1822865c5950276432a2f2c5230bc9217631486848ce713cc44b444fa3c644440fb44218c7e113c378842124ca19ca368c6ed0cba12f405286d110ba1f7a76ec59d2071370e1128ec48847089432d8453004e190485581e30d52370a018c031084533de3508de881f303e467b4de99dba37a412a8df89d5b3ab412a8ebca5ef15047824ed984ce093476c42018e2a080297ac99d013624ba979c25304ca3ab2978d2f1012a02645434ed784a63b5a76ec26b04a63b62766cedd1d994bc64cf809b12614a0e9418de9048a3792941c25b04923ab276ec25f048e37a2766cecd04a637aa393c62f0d85045e2a0803101f21c9c17a8116884b3b742a080310e4e0bd42124257a506098c12b8ecca5073b641248ee8915f37ac6fc824b1bd10ab61569282909b44c434b4807a0161552401c807115e200c426809f098b1b3c262479f87761e7c85252ef8ab605828e7c59b0105444601f91ce983330642e89110996b02bc65a52ed83be076c0a29100a2170d843b283408ffb1ff48ac4b7b8baa17645bd47738ee6442a153c5db012a0a9c97052eb8216151285bc3bb216d04e6021813902b9151e2f08546a5d3178408581a4a5cf) (q (ReplayFast.packedGroup 6 0x1c2e66a812f1a3e114467e803703ce172c2e385390a6e14f492c8d09201619546958d251a66150459f82231a1a013486f412f88a233f401b85cb0b9214dc2dc8dd91a6604bc66a9259191a402c32883051a4a34b43c98d1d071215043c38117072a2f62097c0370a6e14f41888173025d0b2638a870b0591269622989a48fbb010c063806a89ff114c597445184ca327a125c0c90495097606284fe8497124c22840a5901e1f7405242498492092c13082471c59092e12f8249849209ac12a8e1e849338fc1298f6a848b091412d826304923ca2122c24b1c1e0914716424b849609747004c25886a304c81c4c238e4614ba428c35915f920de27c84fd18491a2e34584f509e22642345c98b09fa308a320c4ef1b890dee5f9841b18150bb696382ec86070c0c17c82f705f63a321bcc37b06f113fe023868a88a31904228883710a213fa345c0870d15325e3b08db8989703fc0954143828638e25ded28325952e460cd915095870aac20f45638776158a19dc3ff06752af61f28f46934b009c85549898bb64aa2159c58d0565045e32181168ce7175c33949158292442a2c8c59125d5190632092b49227175c67940f985ea03e22a3c5910a8d00c63218030921f176c62548b18efa22c2246c08f091924064808012921317c4887420fa5ba083a483c5ef172124162748d068943175c250490389ea498a474c19f19dd237e2f8926e917b165485948b18ec248d2452c767200d1ace2f786b2912f0eec8c2485989e647aa429c20b06811d663be912e8ddf00ec18881f68d9b09741318de4885f17b421746cb9f420cac7d34227844e1b2c7eb8235046636a2365c2271b4a3d5411b8f5a844f089c365821d043e36f2365c2271b6208947c242278436088c1108db48427089c10991090436088c79a42278d964bec113822f1ead1b2e78c8f17046a3c6a109c21304324c2a0dcc6030ba615ec0dc46bb89b22692318c1f903ee187c00382428c573c4c31586ef0de63c3a315cee90dd63b9a2fdc5a300ee06022fbce3b1c16097472a45b7821e2872000c00106b5162e0a88fb48a6b188486c45338dca4b62294c6e5028a0fb405d92d9037e160c87041118dca131a049c5e1012604440d2452588160aec3df451986c6003431a862321aa0b2c55d874d10f20c6a24fc3c92419115612c8e3a883f025406b441d86ba102a206d039062e15421d1c30b061a155a1cec1290aad0ace08590e6835b0d7c67041a185960d748ae413385be420206ac4e90359028e11a822f1b2d02862c98fbd1092241203ec8730fca035200ed2ed1979006633890c080274cb420b853911f2004c00c801d11ae2e5c48a88cf00fa071c1d1407da65a23e400e88d725be004a00ec8cf0032004c2098417003a244428d85e90961007600c801300fa007409987a6803b02844608917216e23f42ed8595014604dc00c8013265a23e448486310c6a18ac31189130dce139436790a722c23c3443588ef0a2e1fcc981801d1f96017480d407d80fa0682051c0a1034e004c46780a3056601f40ec40a38026028c48882b383a606861cf88fc8147028446085db0146400443391ae81471e9c05081a70c0a0764009890911820ad409b818d122e3f0c47780190826003420b86310c56188c2f887b92402244c37386cf11be1a0443c8877054a23a47cd8f3906ba325a050c01900264cb447c89091fc62af448889030b26137c05081cd11fa233c2ed860910ce40040518917253a2ef448981331229028699688f9002600647f1891112122af448184df0b26028446785db0c12219c80080a311fa0f343d78915075223a41b1920c814718c431a862b0c463f3c477909f073a3f2a050c909002600647f18911157a240c26f862b0c46237c34282b3001a188c28e82b910f23b94784822b1d71007648b89031212104c318862b12263fb437386cf1e0e3c442298d928033004c99688f9003216bc46b801d1312240a00ec01d1222164c484843d0032004c4298907265a23e42fb81a1014247a43d587b311de245447e86a3028249b43ac886720023f2442d40a1a65a23e44848013120e006400e81a107c61dec4888593087a112c2eb885308fa22c42fb8413081a244c29391d12252219c434886b0d8e1b343658849104e0f7c3d49215083a23bc3ac80a3014205042b585330a6a107c6ac41a19222164c48b81a112261b3c89441a1857206840e6906e8343245c2c9843d089617dc694886710d621cc800882f034223bc0a0875d26023f0a0d0c917001a18ac31188df0d0a21e476f834506c223f41dd82a107f5007600c890700262424209862b0c46073c00e890309ae068446f8685056614943628f03121d0ace48b89090c6218ac48986e70d9e19c478841a1839e00744818907082618c431187b10f5a244c48a8ed90d761a94833890e803b17ec56140199212004c46080191222007448384d9119e229443488270bae11f44678907001a188c43c809b093e099c6f2401d9182242499688f90026006448888cf0c6218d43158623003a071c46b82b5034223bc1d5891505660e947e542b3801a188c165835d10f207ec153c78d1e6d068648384d9114a219c800914b122e01f63d787a6803b241c484932d11f2004c00c891109b207640cd88fd11822444467889d015e0f8447781bf02760d3c2ba9119121e) (ReplayFast.packedGroup 6 0x31a436386cf185e140462a41b9952206e40dd44c589ca3a2a16bc10916ed06e66128a03037231147588bd707a205443d785f10eea1ee485f819b201e42548488385070e071c04e82d713521024203889f10ce2124810920f05060d043b38fd320d21e4c32a864704262cdc5a18b3d16761312758cbd70c0a3a541e390910eea0b2c981835d205a0ce40eb824104160a14484850700253a561d28b78837306e47344e93873e302a734cc25152133ce2c29100984b0eac6374b3f8f6631c20dcc1b9114f2a440ddc39f181106e65eb88a70bce1dd462285f10f72280c0dc8a91175e227c43587f3038e26a48658b3e83730f2c0cd81bb037211ec2418a91113e219c424809d18d231543679212914f179c50187e3975e0e0c56f45e78f5e31c2044c3610111166643987e50fc5127688a9123093910d60e992110b32179c67988a7086a3092453c2b5114d2cd63548b34915322a4133826b1c1922a672c82651ea5229e67987bd0f76206e3608f36886b10d420647898ed61d740a083c32032229c454885510361e24734919e991f0f0498a40198b2e01a400c4c25a39a30948c1924c93ff07ac0f68c8e93df084c113803722fd26fe4f789ff137d3a46428835586aa0d4c4ec485193c221445b24e8d802617fc8af4e818b7e0e22709ce1304b247ea709cf3b04be384a73ec17d22912176310885c9cf3011432d919c9cef15c42b9866c9cdf37746b981591c69397e3ba83889c6338e41298f668997105420b84cb002538b67168e3504c2392a716c26b04be3e1a707c2d11129380620a8417002614448314dd9811603ca22ac4551c15372671b82591c0d371696b91869af31b6c009816e8fdf063409b87ef25d12f7654b839517b935be7b6825f048e38c2329c9d915fa2d143298b3e843b35bc10f821d1af135be6b782371c3536f66b98e15044a38f231bc53725c90b6631b8761003e0b643984479a26211e26dcc1f1054a3cb2366c59d1b61096e1c18b0084a309443668ebd04b637e2128ceaf248237aa122c24504a136c62f787cd20fe1b426d4c5ef0aad36960a481850ae60cf266fccdf1d263ddc17a8f6e99bf337c74a82e91ee1337e17e82eb1d21094666f825104d23c7a128ce0304a2387a6d1c00723b5363601a81289aef15ec2bc833c818f0a7c06980c71ba9356630e90fc9a670c9c7784d2f8626478a696c3cd0d021ce43b191429a571b843b1928c922b0f4c48a421984324bf4762421984323be410a8eba843308641118eb29a5313f48ad8fbe9a4f1bac6fb4d259cfe3a043758e7c98331d940a88c1906811fb63bb87290f510bc617782f10602372459942f18fda0bbe17782e71a4a0bdc17d8eb118263bda177ceef20ee0bbc1788e7918263bf2692ceef05f239da599cb331d660bfc73c4b3385ee0be4737430196660c0417d8eb296673bf417b8ec0928b2ccc4a684f112892cce27e84f316651fb669087ed1291348601d8da30c4207f268fcf3d1da20dc47674d1d839a01cc0bf4d19828e49a2686c2cb04120ce2683c775220933f658a839914551f8e04a90c28fb7029c3e7c7cf0fb501f603e915883531f843f1900110da49940d44cf383a648aa66fc24519bd0ece8e681f687630ecc55f83b1158922be0968c4b0635095e12b88ae99df322c1ac834d13d1338e35c84b699ab05441f3913297230f945c84c9f9dca36340668df499172764591834f1615308638787a897b3187492f4b038c961a02540c5f1096129e63a5903e940b143c87949d586a22eda38dc9d50e360e6450249ef822604244f74a058ef62d7c38d83a913a9280608791a293ff043c53549d594761c6c3bd83928e371c6c3b88a9e8c9319243239038937b1634637471b937a1c6a4b5cbb709fa25aa4dec7710ef60e445f2491b801201fa264c1cd0292132238dc7711709186e30d86c08e17054405781be8a7314f496841ab8356438a27fc2fb05f22182228c35f03090fde190878d07ed100e3e087bf080e2222164ccd91ace15046ad420583d614ec29c86930ca218ea0c0c21f040904be346864d0f1a1af208bc3271605037e06f8d1904be327a06fc0df1916114467e85cb0b9215ec2b681171826195466a887923c6001464f830d0626068c68e83891a3e06140ac89b7137a088411c838d06de343469589bf1a420f3c925411781be34cc08b845119fa00ec64585770ada402c37788791a4a347c3258d2b08ea08e427f411788a233f42e585c90a6e33540978d1f201634942a081811a56418464f83051a3a0e240d18117072e29620c0ccd508a233f40978d1f201634942a080df191615dc2bd856d0cde114c23a82c90302100c64f85370b8e16e43858c21096212dc38ac0eb0e360af2385c09b14f10b262bb856d01be19bc23a8c8b1a4a114c2e385370b72246c67180eb193e349c2588495184104be06f8cd50af615b41a2818501be322c0ac845119fa079c2e485c70a6e15dc2bc900b1a4a15044ea822104723434695864b04ee199413c8cc9059234bc2698a0514021b3c4ff40df88a233f42e385370b72327c06f8cd524b2402c32886551a4a12dc6968a811a65037e097804901be00cc671412f825e347c2288cfd0b9617242dc870b182634cc92c8c8d1a121874328830b1a561e4c6968d1d07121e1c5a78be504460e341b78d0d1836348402683cf0421))) (q (q (ReplayFast.packedGroup 6 0x130221fc4cb087d0a6647f829898db17fc847443983a610e2612cd7924ce30920b7cfd502de47d20cfc19f090e41aa228c14908a131ae3e69318975f3fcc5d7448d891a0e1a0cec11d033931a61f88e9094f329e431d4c678d6e145496d8c65890e19ac2138515023a157a5ebc47d17ad318e093903e8683188c31a834098ab41b463d495b882a105c59f493f92b60e444ba493b927e0e4449d4c259af240425ebc4d721ed10be091842e87d30fa465f92dd13792f565ea8bb1937a4a32281c50309060f8405d8cf309992ebe0cd83e1071644ca5d6c11d024644c25bcc42d0aa91b2e3658f5c91031f34440442b88561552149c1e903d60a4a5aac01323652cf604a89b295e3334400f47db967a0c6a2d8caef218e2bc21a0cd79082e459c00941918136266a0c4c75d0311063e2d885b30322063c90287da867b05141f3833d06820b34104884c828f051c036818692b325843fe8958967b42bc18c47578a061d5a593c0bb25c52bde1f392b88d0719143414af58eba17e48a581411ffd2b7e0cd83e110dd2b761cc8ae88e831d045ea4adb8a7e1e0c39a8d04959f17a428190da9407042c4f045c18eca0fac2e043e587ca410a3c4c7890f510f961f285872201200e552893b15ea2bdc26e88028cb33b0c77382251b11108632c8420937b1b9400990309353041493f496799fa2d1a486c113234500662708018917b1dcc8bd86ad1fbd138e03284e301b11e263b887c88e170f9400e46a59cea185474c469f873e179a34bc1510e1602bc56085650d2d19ce481883b2111179e16b8c088bcb15946c0458189121a7a2aec9032112027498942d785ae2a422acc3c708150b5e2ac82d7117a210c56f45598b021ee43c4855d188a0b5c45e86a50b02179c2f289a90ab21ecc43390010ce631c41d48b3c8bcb157462282d7117a1a942c085e7108617943d98acf09d6481c433900112191e262ae8c4505ae22f435285810f1226a42f3855910ce40043d9890d98ce19ca3c4c7891179179e1b081490bce26a404b84f3253204148c983c7059606843b0c7610679179e3d983c706c218140e685248b03157435282d7117a160474a884315be3114486849f135231142ac8867175e440c2f3490d86c605249818c89059607344d4809709e64a640828185063a0c643a392588b03464c3528581121718143df467398e6452c5d84581917a0b5c4218adf117a0f3416b83630aba3114352890b1352156443987e509e6025c94c81050ce6102c0bf829f0b0119ce2ae8c45121626a404b8409075619ca485c2d7117a127c8c946a58d4a1ee435287bd0d4a0b5c48588bc8f130b5c24fc363093d1a9635287bb18c51a9616b8967140624341b182d7117a157463789bd108631142f186a50f11243616b88bd1086259c501890d164e31bc16b88bd10862b6c62a8adc95b7157462286a515b52c9e15a8b2711791e266388adf175e1e245bc4adb988a26a43609070921b074456d890d18c9280e3da8c6292cf259c2ae8c4505ae2d544d486c1140641c24b3c96705ae07443df4967917a0b5c3da909f12cd2e760908d1c96ab0d845c6482186c2208216bc2d715212b3e5ce8ace9007025c2f1847d24b6200a16bcc250f760b5a59ec84716a9280e35586a918d522f61ca8bd690ef13bc6dd485983a62e32339cc6d18d50b5e16b8a9082b70d5c0ad4653812e216216bca03184a1ee4631889f10e61f945d68c250ca60f2c3ba819b070e15746229191135213cc16b88bd10ee2edc3398b3c917b0f2c1388409235521de62289a909e6227c436888b10e61f9443488270bc60aac4819089158646d4363847b013a1f8e676852a85af15746228bad033646444d48097212a0f7404e812d15860b5c907852b1bc1194e61287b918c6309432987af0fc631c2329cc63184a2eb42ae8c4518d2343444f886b0fe613c45bc810915be04dc45e887705f6194a686c9ff07920b2c1ae902d1142424c61990b90482082c141828509a6004c8bd4c6d8d821aa41558e3e986717342e783849863026c83c4b9d986630c44238b9c8abb15743dd8e6898cf31c44238bae98ab31b44238bb6975b3ac45eb490b98ca210c56d818d12163b3a486cbad108e319a485ccc506c631944218adb121a242c1e487b318ce41445d6814916eb0b2c8168d0d18a9259e4b38b749da305240dd4ecf87522dd2681c3d51a0510761e8841c9d630e545484b8d879e2e32745c3d508151576247855d18c5259e1d48c648abb06e4548455b92ce219c939855d0ab64272617c5db22ed302e1d58c0a91570a2c07841b9872a06e454844c389ce1d741dc84c3232a1b3c43388ab254249ca0dcc1b917ad02a61ed8cc50596421a048c487033e02a40484b4390e61f945614b1d85564b82323c2a3163906ee3ba83db059622941c08241121106e60dd81b9188a191c1b083c725ba05245a18c2f059633148168d0d0a32315619e823f0ec2007c09081a0985f2d0c8c94b7786c242925a1c361078e4b740a487751d2a0b2c4508163205a424c45285cf04820a141418909167f134c00949bd87522dda323c8430c8e2b7c5d78141079226f41b1920d13522cfc6348c7109fa262404e809f18aa2cde24186e5222e4a324decb7918e21ebc872464790862b7c2ed818d0c8e2ebc8b090511379191e3dc8baf0bb61d748b081890b26) (ReplayFast.packedGroup 6 0x241c2f3818f25d105863eb81611215121e2438e98814b030c0524417882e1f7a364c9010d911f761ac883c89af27b426b468b817e1a2a366c2370fb918e63678c6e88631d1421841c5838a3bda24ed06d0d990d0631c83408527137424e419f8526309200bc017033d0cf61af833c90bf17c467947df885e3192364c42f18cd1a5e1f386968c6b089473c42d98c6a0b6210ec21d1b790bc617282f0869b0e7c1a6416187aa1b241ee819b0eea0a643bf81608f331ccc3a4885e82c325a44a7813b113e21ac3f9859510e20d44085816105ae26543a489068d930a641ca89768ad3036c0318b4e8ac30e64640441189fa227c43987e510d61fcc43390210b2a176c2fa82b100c634a48f380db010e068c0ae81390ac215a43f387990d921b3c05384110fbd3d1e7a38f53872a2f927a3c3991e8d2ef605d80132261292e1d589b28eff1dfc8a747d794123d547a987d71e6923068c38d5f1e6d1f5e61788730fca13f452580bf055602547a180db177a066c1ea8775070a0e1c120823f2202053c2ba805d212223044ec89951fe6102420387d703fe402c185890702860b5a3ebcf570fae0fdc79b4f57807a48847f54f55853224727a9cf3507ba3d0e1ca89ea9e6b0eac5074bbd87aa46ac525c09d1585258e2028ee690bf0acc16b48258bb6025427e882490b7168c79a4431886236a2226c5310216164442d844d02b9158e1dd85628b1f408c86342979a26217c05886db2012016414b41958b1e0652400cb95073e292a0cac1410eba14c42fc819520bd16d60e18f4283632ef46af8250832b050429881950b1e10f42b585b5100212fc0d845639052158c80090210b52169c4b14f478756297a7a1c145231d3cf60f382189e773a747c885411f3d115e03484f70ce2115a5bcc5370b3a04945bc882287d7070c1f54b798b362de2215c59b08550d36526834d14553cd61af8149024201dc0c241159e6a019403389c0804b009408a4f3582ae018c0324f298ed61dbc53049bf8a7e0e7c08589be9e3f1a7c54849a3953e0e7c60d48979346225a78dc18d013e45348018ac28ce711f436786729e27013414d4bc3a0962f0a22ec45d0b1125ee4bd839f124d3c1e88d88849e070aac04a8dea907b0d445cc40198ce220f400c4ef78b42449a1e0caa114be0f0450c424f9c923dcc1278f429b130a0c1614b9b9b123b9c1188eae95731a9c69c4897912e48bc5cd4897912e2ae256dca3b153e271c0878ada88f3469423c4ca78a3603da55ccca7157115fe36784e90afd310e27492aa985b310c4448c2c9de302c428789f69ba302bc0774d69819603446b440cf819e37426e1cd8b1b863be24fbc9f709a109a66c88d8504d235aa534ca69124a137453349f7899e15c42dd8616932b2654031806713ed26564ca806912393bbe53e8069138d3b6609b859521d534c630e8d309d9f1aec4d54b2d965a2fda698c6270d852cb659684eb09b22faa600c4dd09e6300260acc1519430e7c54d44d7994230d462384d718ad307e69886bc97df2fbc96b49ed983e27b25f7d1c10ba5013e027846e965b2fbc26b8c00929b15ec0c24883929a2cec27c827f165905ae026816b06c205f47fc404b8096220a761c10320f927764c3806717e5008e0228022937f26fc4ee4eb1873e271268ac5bf226933f60a281be981b30341cf8a94993714b468a852e937b199458144158c6a105c4de84148d1713ec3454b3f98d20d5c4f9458982f2059c2c44a85801e001c040499383ce264a39cc64b0e7129d67f981be94c70dfc39782e294a333f45164055811602f402880548047008c035405180a202f220ac415167d1f7622987dc933b07ac7ea8f40822b056408a49938caa35e20bbc17703bd1f76013863f0fba466c913498b931620de27988368d771aec4ce41818ca24962052c0870302011c052498b931613c44c9498b933a13dc4c54a2381322a12032c91f136e01945114a25925228940338a76948329d45288a630772290253aca5314ea0efc5214c2789ea13b449349ed9936309c2768c3e93a713b44cd4919923227b403389d29bfb2a6c3678a8c94ff2a2c20d8a7e95132a2454286ab15392a2635386a9151137ce04a809b13412b366eb8df30a8237f2362cacd09521b126a8c6210c5e1af234dc69b0f011e8609487a11aa13a662429009256e30ca74ac0f70e2e3cda748cc8d03ee00ec0bf4881a3c622040fb47278c421c9a60bc59d05ad27f60f882a31d5d27e62ce87cd20fe3b72429c76710a5226644c8a0b0d5627e244cc6a70d5227f243fc4ed08fa21fc44c4bf997f21a9c3548bfc97f3305c3558bf892fb0e7c04a809b12f9306679b91872466404a4a0c3c3250121be437894100d225ea437c06500c62c5a3b6c76b0eda2f9a0a5c14b032e21ba3e9c7411a5617c47e98fdf206630648bd42cd82360b343e94a798b7e2b1a0c8c0950321192632486808ef31de42de93210b3a049453c44c58d9e13124f2c9e50836279a734c5132619378628f846e9a4302c4284448b8996122a60cc77f23e50fae1f58c1899c717c46714cef87e233ba125c02704950a661ea8298868310541a0482187a620825cec363173934361858d20825f1c24097474f861a1d3a2c8c5e10b2129ae16b8a6a885f16742174d058b724aea679c1ed253511862d1846098e742448824c6f89ca)) (q (ReplayFast.packedGroup 6 0xb740b98109017e181406680bb0c662cec5de80770a5a3bcc7638eff1d7239ec19582f316b1033602f80d906c6014c0e191a5028a20240de8049049e180c64885cb02d605cc738405387aa0364202805f1086070c8d28145101206f408480bf0c0a02ec05b80130c66007c0298b3b036200ec64f85fb0a59014e02f81c3028a32440de80bb0c66004c8d28809016e007c08480d900a6172c00686030c0a052c05f81ef023600ec32c821d0bf60334068852d1b39052e2e885cb0b7e0b0c3df86870a6a475c22d85a308be46048698da70f25046e34385a324a1014e02f8c910b9616fc0e18145037a46941b180bf001a180c30281e90522014c5de80bb24963fe456385a302ea0b5c614852d1cf63c247868ee51b76044c379823715f503661ea800d00be070c0a28603192246940de88090b96036408d80490296102c13b81610432093e01b914682c30a7c04e81090bb602ec04a8b3b25c1052e12786868237017c0e18145037a027408485db1fde102c14f80bb012a30a497040d980be070c0a281bd013a32442e58809234a042405f800d1086180c841840b05ae0a7c7e388730fca09dc08d805d009203640c9923d09aa13f401a824f1fee2d2c79e801e8237017c0e181450212420c16b8fc710d21fe4648818b0bb605fc08280950349042602f8843001a046c09a814b028a180c49d810902c205f466883d502e6070c0a28603192246940de88090b96012400f816b006e1014738416187aa042402f8843001a046c09a814b0386051430191a5037a2024024816100ee168c57841618212017c0e18145037a210c08d8161026a24ec13b80490d0e01fc01b8218849f14d48eb846082130b6420282d900be210c006811b026a24ec49f81c3028a061c7f7817f0b3a1a1c3f882d7259e0f548a280bb04ee09c404e8109201a093c8fe8f271e7e0dd46cd42d987aa017c421811b026a24fc0e18145192246940de85bf013a02ec05b80130c66213456382d702120e444ac416180be070c745411b823604d402f81c3028a0d8c84182d7001a0d8c42181c3028a0f548a280b7234a05840c9c1830b4601fc00480371981046e02f81c3028a0d8c84182d7026a05fc08d81618242451405d809d177a22fc45d87fd1171057e3758f96829f1da473e414b91660e4445b4135a276017a084c97912ea1ff44b9400d874a017c1e8836125ba00341a08088801b017c0e1814507a206f481291a506c24b740068ac71779003602f810907a20d840e191a525ba04d4098800d011104d60e1814507a206f44218361234a162c0298629204e1744404818302fe168c6a782e10c7a188416c867f006e09dc76f8afc8213017c0a281c306c20f440de91a525ba2ef40e1814507a206f420e812106c22c14984405f8296017c0a78fc502be1d840848605073e04d20a7c60500be053c1cf81df02be0e448078bc482bf058402fc3a50296017c3d7806187562e1202fc3a5132a1ee44808761113e21cc3f2815f0796066c4ca8775070e0e140c9814f0296180c0d3841100be0b5c31b847b0d3a018444f85db10e61f9404a8b83098a0aac95680db120e3ff2262c8730fca21a44138b830556422406d8b6d0cd63ff2030c4fd1705017e09d889f10e61f9443587f310d2215c2ca810b0b2205742078b83170e2394030805f09fa0254561818f10c510460a581930ec22edc27e80950556036c0318aee82bf064c3b08595113e21ac3f984110722057c5c744118bb6052c3b085950326053c44f8867204221ac3f9841110e216c45c3441192c225542c7895683270e944ca87b90ec2052c0c99095013a483c44f8867098a2e1a0c9c9010ec2052c0d38b5f03262e1c3b78afd08222e0a4cac3ab132a1d84084889f029e26cc43587f302b62d3a4cac3ab02962e12480c14f02962572262cb83098a2dca46dcb5f0b1e2d62438d0cb16b1217e03182b11a511d860a583a513c104d61c89173233204d456f8b8a8a67039c237414f829e0e940b0c14b073e2d920a7c8ff038e052c1ea82b506ce102a0a5c8db033614cc0b0860506820f8456f8af7029642442ba8135029e217c4388d0712021d8434f4901913e21ac3f990730fba322a42fc161073e27ca3b0c7490bde318a34ac39f07561d82299c1610c0a21c446d83e115be052c2bd8587029e23743ba819b07c20e1c11f838505a60fd429987a91762004c139885f1a0e1a540fa87911e6d237630287c691b70e7c0b08395178921c60b0883d8756268a3b0c395178d0b3e167876082c3058414c83ab0f723d4c8b28a0f113e21ac3f98bb9169e432c4d94805a0160e8a2b4cd0b052905860b087af0ad21f5e1d58c7a8ad305843eb8805185e21cc3f284fd017e1ebc1d58b3d055615a2402c7af1e691f5e0b082990bcf1ebc52541618fae227c43587f302c2179c41e87d7100a05842f383dd10e20e545894871913e21cc3f28063012a0a8c1ca80db09f213cc2738bcb179e45b45e9480582c2179c40287d6907b2edc8658b4a900b227c43587f3107a2edc8658804907b45943ef480587562d323efc39507562f8a2f3c1610fae179c2ed87df22ca2d444028bba8fbf0e545f3418f8bb6063a2f3c16109fa02fc3eb889f10e61f9443487f912161e641ea81a7012a0aac561839501b6018c0308b150eea066c3bf80430bb60e7c94288db11ba) (ReplayFast.packedGroup 6 0x1748b58ba285270f2416b82771f8e21ac3f988690ff206343dc82bb0b1a0d74450902d05060eac5078b4f021604dc8d392e922ea0574135805d04722adc078427780be1ee41d58ae88273188c20a402d827200b42f389b4832f075c9814175a60605d40eb4139819a00b430285db05ae16343ca81971f8e21a442b813902ea32b44b441b98242428c0bf417586c605d416583c71912228481590d5205a05246bb87db05060a1430c895b0f7e3b44120920322f63f7a09cc58d195a017c30281d7260625a2016c0cd093e00b207dc3af079a40a45dd402d819a00b409c82d701f606e45db8141169609dc50441b9827203ec16b81b902820a4c3d78b5104ee2842149c0fb05ae04e40dc81410756283c5a7827786a245ba0dccfc710da222c43587f32192219c800818d0b1a14c42ed85f5177627a458587af021604dc15990f1177242cc3c2815d08ae1e1c04e87e7046608e45cf86ff08f612fc2868ba68273093c1e3835d0c0a1ffc3df90b90f32284207dc49f01f606e416b40fb80be181412783c7205a0d7496e88a10ffe082c12088d90f7e45ec85c402d819a0eac166849f05260b5c172836d056a3f1c43587f310d2215c3fc886720021634656818d00be17d447689e922fa23ac08582b321e24ba42c8815d013a04e4043802d0c86017407882770eb61cdc07d889084ef09dc5cf851701362e8a166c0cd093e033416b829303710b1602f8ae885271e5430283c706ba228496e902d050a093c3df90b904160904141895b22f5093e0e693028373017c55f8aad23fe272a0bac1ed03ce1f6a066c0cd0f66093a066c175049e06e43dc80cc837305d412782d7037225dc3dc8be50f720aec7e38867204240040c6860505260d8c0e68525075e06ac5f342938eda3f1c433818d0b1a14c42ed85f50fce21ac3f9886910ae1fe44339001031a27ac085813721e24ba42c8815d013a124402e916b17a105d612787b902ea093c3d990c50ac105d612787b902e9093e12787af1e8d093e16b839503d2093c5f3858d195a3f1c43587f30b1a25dc5af8b8f02260f3c27f90b3205e27aa127c1e9072a093c16b4277826e113207dc7d50f960b1407d424f9f8e21ac3f990c910d21fe44339001031a16345f38977195a2e3c1ae82b5079e48344f5810b056604dc87892e902ba027402e80f1049e145c04d8bd0849f2f845e68457162907a61ca81b980be2b120cbc05f1271064e3c592d682eb017c56e416b844a38620b0c1971835017e02f81930f5601f202fc17500be05ac006807d0c0a0584868870b013a0e7c2ed809503620e945b141b189fa2c720bac175001a181402f906d0f9105d603e805f0a520e7c302805f001a01f40b090d10e161a7c0ba85db0b1a182c43987e502d6027460184e7012a093c06b4175801a01f4302805f02c24344385809d02d613f434f858d0bb62d0c304407d801a0e7c60e816102ea01f40f4819300be066c0d886030eea18dc28583e1091906c63ba83f50d9101f602f8161164e05ac02f8161001a0e7c03e81b925c60274323865280fb05ac7e3816103261dd40d8805f02ea00342ed839f03d24b8c04e8095074a09dc279865300fa0a8c02e8af303360f841c592e3013a21a441388671092004c2d183850efe2c6c169867d052509de5fa84e725c20a8c58c41b182c2017c593848f037205ac7e3819302c217c485f877510e61f9405f81750336017c0a2800d0c060e7c0d892e307c20274059838b012a035c03e82a300ba093c28a86b71a0a2e5c24292570a2a168c662923b261a46048bd424f873e260a0d8c00d073e139c602417582c2017c593816b017e05840cd800d00be180c2ed839f002604d4306886710d221cc42488270fca064c3ba81b102ea167483685ef0c6e11ec97183e11b6202741c5809501ae2eb414f855108323f0413b824f25ce2fa213bc6b7094617da0bac16b001a02fc1cf81350bb6183443987e510ce21240b0805f25c6027404a817501ae0b3416c827717ae2fea13bc00d0bb6183443987e5012a017c971809d01ae0a8c13b42d9812a0e7c5f58bf50836098425042cd82d60e7c0068161017e04d40c985db0c1a21cc3f2809500be4b8c04e80d70546219c42481b10d6e093c13b921508f62e5c148c261196d09de1cf8b16849f0e7c0068c0483d31e5400688dc836305ac00680bf073e04d42ed860d10e61f940b0805f25c6027404a898301ad065e1d48b648327003441e4175873e2ffc0dc904f17d905ae006805f073e05842d7898482c30e54006839f178901c628a85ed084e105c258405b90b60b340a283e7067a2ef4426858300e2016a0a5c19302fd04d64bf9270823707b485d40538c0e13dc33891de801b003402f80530f5e210c1d58be4801b017c029918b00a6017c00681c307b2102c3d98145037a4c940cb87af108609c468f82e31aa237a2084c5db09f21664422405380a61ee402f8843023604240e1814517ca23dc5af88f9121a0b5c06c8a79262d046e02f8109026a014c00688430bb6046c1c8814b170d046e084811a8297257446d88e716b216342c9913d05ae2dac27986c916d9046e1cc839117090426029805f03860d8c68140cd819a2f9206cc3d508f103361d48b5e80a70f5406c840500be03641b18053038646940a28809037a012412786031922172c0b58843001a))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec8dc82d6810f3efc43987e510d61fcc40984fd00c60ac442f823b02b6036c0238087014e043408387ce898b24c402f89ac897f169c4a044a394be2a6c2ad8aa0892320dc24844a18ce230e2248c68b186a13bc623448d97122d6c1c18ab485bb0b74574441597ca10545dc447f947a000c5bf447985da1fc41814461945e0f0c50a445f8bbe4564434885710aa150c8768a7e88af0c8407f831a85ff115c2e0423b80c60d5c0ad82ff0475115e88383de88a30d5c51d444d86a2281a20eca97153e297c50c92371541106e7a38a50873328ac0018398883315c42c28186882f2b8c0218a1a882b2ba482a8c808823362407643c5850639c2160ca9f05820f1211bc9c710be2a6a0d7c6c7035d08a65cd82291b0a08dc75d440f96a228ac556818916150fd64238afe87b3188416f43cd987631c42ee8c50878b2a841d4ca19149a05041e1905720c90e665a48aab1612289c4238b4687232e04558910316ad0e2e5a2805f14550a4e29384d705250d0e01a87a080eb01d4037814d003e0b541a1437585ae4a9c0218a9f147628044e34341968a2ab457e8a2b2342276219ecb450457010c51541af926228640d78a8c84532e6c11582291b1d0cae27284fd12550bce203900e84ef018c13b42e1880e258a16ed287141d0b668df889523790b3e57e8b830ce22daa166c32103620c72162c64b1a590a4e7848ec7043e3b9209cd0910ef604e47078c7284ef165409b873b235d07a62ca813720a646ba09cc013016204e20d8c30b100d06ae165926b047e09041058e012131063e30281758ffe1efa089c3d30e36131c48a87650c020524264811280ff43340e6836307a624540a482cf024a33a42ce86010a6e18643bc84c708a21d94446932101261b943a5842b16f201fa008c0110309057626985830f51044e372882282130d7418e40fb8b3619ac213903d0a2e1d2c18790930672224c237409390a6487a021c0030f7200b6049802d074a2e0a016c3a505ae00b400180930f5e010c2c685db0c16219c4249001170e24145b980fb16da176c305886d111621a441380bf0c0a0aac2ae882481f7024c01682d70b1a176c30588672002212402180030f5e2e1c4828b730556209404e8fe516d6042457e404381260b5c02f8ab315ca044c02140938006024c3d7802d017e0b5c2c6805f0bb61814305886910ae05d407d815d176e458463e415d805a0b5c2c685db0c1621a407d818d0356181402f80bf0126000c3d7885702ea1dd404a8fe9020a27fc30588730fca13f415580db00ba06c404f809d10da222c434882710ce400405f860502ba0d8c0bf912d03d2063c297852b1fe209dc6289103174509de48190890d8e11ec67d41e98c1621b444585f104ee458448b81e918c109de2f888ef174e07a624184d30d8e1b8c36f870122f6422a07dc05f15ca03ec021c02d05ae176c2c6860b10d2215c2a288730fca1fe400187af00be235457584fd081e176c02140fb80be03ec572418f881238ea07dc05f05ae163401685db0c16000c3d7886901f621b4445882715d62b4c04b8ad3017e18140d88903211219cc04e86c708f633b456b40fb8126017c57282d70216017c4e5836305ae017c08589cb020a00b404a82d70b1a176c30588730fca13f415580db00ba06c404e80030eea0f24707886d11161ebc02f8aeb01f62b440848aac81f7235c68c8fe518e62b5c21486cf22ae49ea049c02d05ae16340f48093012a3fa2049c39517c2000c3d7839517ce0e540f482d70b1a176c305886722062e3c0498363005a0e5408282d70b1a176c30588730fca052427e80950556036c02e8ff1179a042458a4043812a0aac0d880db034a010c07d4093805a0b5c2c685db0c163d0c0d581e88023004448d4003874a018409f87b3031e06347a3813f079a42443bd83ab04ee33141b1802d05ae16342ed860b10ce4004001814121d6453404e8139012a3fa408280931a3231cc03b8ff10b0e450c3728c5e81270b5c2c6818f00060504875809d1e8e04fc1e6802d017e181404986e5166e450c2979276812700b40c782d70b1a176c3058867200206340018141229a0eac62f4003805a0b5c0c7818d0b1a176c30588690ff2024c4338f4704ee04fc84f877b079a1e541d58cc506c60db405f839f11e623c447a896b00062ea437291430b0e0a4c5d0925d174a45c40828ff11a3201dc639429382122c3209fc2771e8e04f41d582d70b1a320402f85db15d245845dc413d93fe0f246628363029214645ba4003a00240142d2914d08fe0f1409f813d000509de0c782d71f8e16340168f35035721ac3f988690ff2219c800818d021604dc87892d525d1063e1d582c4805b0e9401640cd8be24432016c02d12ba0e94066415d93d2458450840cd819a0b5c0ae802d0b1a063c3d78b87195a2d62066c3a5019a2ddc16b802d1406057416b858d1fd23f1c43487f9005a04b415a917504ca09ac74291d91d39063e016806082bb00b41d2805f156503ee013818e805b00b407d87b9149503ee01680cd0f660b5c13b8fc710ce4084800818d0f720aec0ae8363039a093c20583af01f606ac86e8bb882bb1ee40ae83ab1901057616b82771f8e21ac3f9886910ae1fe44339001031a1ee415d858d0a62176c2fa8cad05262ee44f4876b021604dc2c892e921e21f9c0ae809d0922) (q (ReplayFast.packedGroup 6 0x181401c81d700a61ebc3ff8b4f02260d1408485db02e9044e3d7877b07be1ffc3b283c70ab23324695827302ae044c8f1900d129211fa0abccb51a22086201cc001122a0f7c3ff827905fd00061e3860500020d748b2902d11420a0c142895b0072065c1e387751c1e1dcc1ae82cb1aee424481588a1205a3224836814905ae18642c685d51f8e21a442b87db24d6090468381f50c7500e600091650c0a065c00090cf027900060ce87b90c0a055c01c81d7212a02740008605098a08dc5154039800228ec101803923c6403420289488073080c202800102ae067451d8775078e2ccc18081af06861e341058269145600e40f882211d55080e000819d1476080c3e691e303ee07e48ec900d08620b5c54d8931159a09ac8d84203840627f45154203925e477448f4157833a00041b0820302ae12748ec82d7081228ec104c4ff1c59055e1018409078e0d840a49307033a00040ab8a3b05ae181454d833d09fe36e2101c14906c20f1c0ce88531d22000451d81af878e42443ba8b3305de0c0408287330f1a1e3c4308cb505ae0df43a28e8d20d106861298f64833b0004084c053153d000600087b900be181408481d700020f1c02982b70bb6017c2058345169e05d61d2895f13c609dc55a410980021ee400082b70086167444083c706c20524983819d0002014c08485bd0b7e17b46f98f370e2e471438487111c12132c361864f0aaa0414091805f18e608244f7829b155e02743fb4109878e0d84021859d1102052455d8f3724664c1c96e88530c7609048c340399d662ccc18083431b1608c410b8ef91d8a1994101400180020f1c4858039068a101402185ef089e04242cd805f0c0a075c0ba8340831f37ac12c8de4821317bc3ba8881054e0b6201cc90b0002017c30281d7078e102c02185ef007215cc2ba8d4f198e0b5408487cd031d04262cd8687035e4bcc1678df68073017c30281d7078e102c14f8043116217bc3ba90910bb6220499182d90e8a1e3465a823f04e609b419d837d04820b54834820f0ece214c01c85850cda19bc343842d08e21354306886d11160e945c1870504ce09ac6f240018212000402183c706c20524983840902af17bc24e836125ba16740a48f370f1a3b7420988530bde3f4c60c4001808604242f7849d0eea05240218ac70b3a0d848a083c7210a067419188530c9204140ab805f07e23a0c1d28001257a31cc45a88d3118a4a6427e88e280032c8416782191d92000475d410980a601fe1d28b8480a70e7447f80530f06000c03f81090f06014c3ff841d06e90426029878300060fac28583eb073a014c16b858d0f06000c2ec8605078e10ac263835d0596322429290931f8e21a442b87db2016068439981fb0212286419e89c70c9604142998eef03d106861e3835d114240b402982d70b1a17647e3886910ae0a0c16587db073a0aec3c1800310c204140d0862124b203c48b584d50a46117c28c826b04c239ba263c78306eb18141ba43eba6520e76029839d0f06000c03f439d8c0a1e0c1ce83eb00a645941ba43eb87a20d840e1840b056e0fac3df439d80a61e0c0018605073a10740eb930300fd10761ce80530f06000c20e87ff00fd10761ce80530f06000c302813d08390f4e39a8a3a873b014c3c18003098d0bfe1ef8915050a0be68c382f3a3b209220d8c40d100a353a029c0530a7e45940d8405380a614fc1d582f30f0618143d9841c85e70f1c848902d06ba228486781ab0c0a065a12bc38123760b541ce418fa3c6095a029c053031e06c6006807e831f014c215811185e60bfa07dc2711095014e3c1853f031e3d1c029859b0221014e3c18053121603ec15a87830d820f4c029853f031e3d1c1ae86051aae3cdc8058111081a16f417c853321260c340d845338a6611d207dc78300a614fc1ae890b07a603ec29f8783031e3d1c088440da0161032088ca2b15360a94088453f8756131e1d38a3a873b1d3c12b439387260e5c51842938d1a307a12bd111073905d634380830451014e02987830c0a05d4128c7831e8e01fe1cb8a5e80a710ac03f860503ae0eac1e9871b098e1d94302853f080a014c3e686ef110247648f190610aae166c12b85ed14560a141458cf10525014e36385d90f0609442cd8a2b00a627f44984251a30e094434c86c10d7a17b4919453f87a61c6c2638113081609cc298d2f323c906be18085491665044e2638765110212e41428cc91d9901fe2ce85370f06181403f81cd219a044c3df41118bb228ac53e8a9b0d4e2eaa03fc3ab0b3a052429b811108560f4c03f87650e36435c0d784c6822316740a48537085618041e9807f0eca245438d8111104510ae3c1890a81270d841e392dd02924c1c867859d0a6e180438d87652642208448a809307be20c43728285104614c481e842b0d82403412245318e9e471412240539472287451a82a500a514a61ab8db88a33270448989c28a1b3d1c54f450b938e0f0450c905b14bd0f3629f83cc89df1e3418d44c9970e2acc5ac838313c112463d78aa085f31ce458186610f510b9e2f68edc856302c45aa423b9fea16ec65d41a78eee1d0a0adc491131626444e989aa821b3a7c17b82f905ce3a1a083c931008626b2053c2270679021e262800d1536233446481a714760e2c7df886b0fe613f4158815b08a2021c082810f1f06) (ReplayFast.packedGroup 6 0x92203fc2bb039a01cc0368ad906c61ecc1f58b9d10f2192c30f8651052e0a643dc8dcd0caa402c75683af0f7a089c6878079049248a480492b701160b5c2f9808d01e6174c26a8cc300fe041454b85d50b1a0f3479488a3149901fe09f890f07560b5c5ef841718f22ed461b814b18b501ce24f806d80da0aec8c3806d05760bca036c2bb039a01fc13483fd05820bc43dc82bb039a1ecc2198e951e6e05cc0be806d00e61c4438b8d8101e6022c14182e1083a39c429e80b105b64714709814f1a62410416b83d303562e12215c461147d107613481731d85104e30e861f0486003c10842c187fa0d143dc87b305323d1c160439387560e4a1fec2bb039a3a4420583eb839a461c79b86930e2e376495b43d1874e0e6c539439d84ce09ac70242f785ee0bec7a843538c9a1d521a4cc6916450d1e1a38a210692290a1a3c353068e287a1c7cd3d2152335a0abc15716f90dd62f691c50aad0d0679582651c5d0bf67a682651ca90bd61358df485d731243548c7485d30bac1748fa105ea3eba174c2eb05fa0ba47d2433b991a0a0c07642eb9d523a841758ea2866b4bd404a8a2286670cd4199833b09ba139c623433b9d9e0cd624d833509ca13a44cd43358936266427e8c3e8667315c35d84f318810bc617882ff91f60e7c46542f185fe0bc41d383a511a10c8e0f581e7230d0bfe19182f107fe07ac0f3824503ce07b41fe82fe864707ac0f6838105e20c8c1d288c686470e3c17842ff8f1a0bb2178c9ff11c20e5446142e184d207ac8b442d985c20bc434981eb056a1ee416c815723b217bc2ce92330d7e48e4343817485e30b8415a91d9230d0b8615a82d902ae16746d88f3685b30a1c5be429384ca3c9a143c7bb04f32d940cac39f1475052e3b7819481b33c940fd8e8910f100364218a5f001a09a40e18013029603642da82d706c633a44d4811a829700140a2884306c604845ce814a84ef293452f90c71541093e66088790c421d1c1274269919e1e9c13b8269122109de467906f0026017c2ed87af11de235c48b8b290312135436384ca84d3183c3dd88fc84af0d7c1f4424f85c60c7211bc3db205908c61ed885320d1087e48a87be837b077c0de420f847e2eba09ac29f026a064a101cbf7073e2a0a0f8cbc5073e297a0d7cb23033b0e7c5154197874a0e3c1cd8a5282bf057c7c98f990dda3e6a0afc15f0dee1bc47ce415f82be3e520c9caa90dea1bec7dc41358de61bf47db4113826a2cb2088c39f073628ea087c3a516c9036e06d826704ca37e206dcde504d63af2049c2471bb61504713408784be094c74785411ecd014e24284b480730e3c52f40138002000c1ae803914be00361c78a3a8007014c0a883d1001a000c30287b911fe021c0de838b126202740098236810f102402988ff000600340e189310f722a6c302838b054a271c03184fd0b2a49cc43987e501b64bc41e88151046e02740df85cf0b7e233c42992dd010e1dcc7e98f370113402c25b401387a24b748a280bb00260222029c00100a6000c04987b9264e043c3d78a5f138e2a6c1e08a190ede454c2be85d7115a2a1c647879d25162a32087c00300a61242049c05300061ebc000893114321ee42514053879e000c02185ef0002014c20480390a6e06c41408f370326461a029cb8d079e0004001804300a61ee404985ef03621d2419081050c0a075c2058e83072a18140eb810f129e274455380950b2a3fa2087c10f0ae615d46638530821f17bc368810f043209b4298410f8d0e1924233903d0cca25c46e08269021308846f340938c0a075c17891e080a7000c021906d000200e61d291e0800700047a381088003014c30283c70002043c3d787b30ffe0f7c3bd800306c2101c2028b4f00fe065c01c8d51238a0b5c23f812d033901fe64691d920c2044a01cc405080e065c36092311a2217b411483430525000e08787af00a6000c00082b500a6043c3d787ff0f66024c5a783df078e00e48058c8d20c2095c142822680731ebc03f8038821f0f1c08890910002043c0d7835d049e322481688a121aa1dcc2068285050642e44ad9014835f043c1e3811100021ee48f18c8d03ee07e48ec9061201a10c47ef804323760ad40d7840701da0a2c3158a9a835f0004087811123b20ad480681f703f210c416b80430c0a347419e8e2d08a213fc4dc410f8222043c1ae82cb06320c6c08287330e92218416b4157808628ea087c10f02221ee40ab82d706c204b40218405080e18140cb878d067a28ec0cec28723120ccc19a833103e206ac66e90171d6d055e087840502221ee48c38157147610148c387750f72101420381970f1a45e4198819d0d0e28ac0d5c1f11d5e3aec10f8eaa82af101c3ba83a5032e1e340ab819d8d26241a0cbc4051e6d055e34382cf05c2096475d410f82ae065c02182d7025a28ec181873310c2043c4e341978222055c0008197056a1dd43dc918704820a9c483868723f20b3c54d89c70a5228aa0cbc11100020ad43ba87b9230e090415389070d0e0e940bac2cf23f1055e1e3920d0001044e12480ed0506196412f821c8223014c089835d0221044e4858053078e044c86a81570362000a0abc3c70596228481692dd00020c6418d81050e6621840d582d68227014c088c07f153d00e651e89c9145a14a454e400380062a7a000c0010222))) (q (q (ReplayFast.packedGroup 6 0x102421640a5a016023c3288879007636a416b8087000607ec16587af056a09c413787bb08122b348d582d7020e025454b8a4d1542458c50c408fa0ba000c80582e9011e1004052877514ae0fe407640a585d2402c052803b03210296174900b014a06466d480ed882e0b5a052c2e9049221e430f8243001e192c30e808f08021ebc0018087014a00b40e391ed0bde301c0d88a850422342c11386c7081d0296174824910f2187c1218015001e40248058ce30c96023c20087bb0f72079c01980a50a5e46a467f83cd02e2075a052c8790c3e18743d787b90f760ba4043808f08020924804900b19c603b437384bb0c960a14113824301161334239857102b61b440c88e6d1caa3e547d980a51ebd064611582ea81db092443c861f0486022c007864b0c3a40248058d0b19da1f8c10883331b7603b400982ea81db39b47db8f951f661b347d8408f85d209243dd87b9010e402c2058191007621e430f864b256e022c04780ed19c60a243158ced0fc60cd419982f51bf10ba63dd87b920ba000c805840907fe064401d830b10f2465c6f4900b04e609c480482b519c633b43f1833305ea3c2a0c8cda905ae2b341358f1525ee39fa001d1d9000618c46f484090491000e0fb8009000e40340fc84310c42187c30e91d920ba1eec043900b03ce1dd406682d7083a0b7c001841708120ad41748acd032228da20bc41704be09847288e5b0a82378a20ec7752582465a043d00b0dde34bc04391d90839021e377900b1a5e36a416b83050f0610740438405080e1204566848f04be3bb477184251ce910b656682531da639cc2a08eda8127024c6b740878dde402c6978da9080a101c6b782d7010e2b3220ecda9080a101c16b8acd04be105e79d826b0285024e0438093028510566098655082903b600a802d01da04ac6038a84882b49640bf4413867212e41858dca85d30b940fc81f70f76188400482e905be004c0d542e985ca07dc00381f90c3e478c80691d905d218c495b90811fbd0ba6124840505d2095466f44119296017c48f426995622e041e18b56846309a4118420f84d2083a05ac2690169033613480cc80eb09a403a405b84d2016a1fec26913390fae1348a7487ab09a43e9419f84d2067a00bc269002d05be134816e879b09a442643cb84d222f21e2c2690bc90ea6134869686bb09a485a435784d23b420ddc269037502a613480a8867709a466a42fd84d244ca17cc269192d0bbe13486ac85c309a47f942db84d231ca16cc2690abd0b0613486b4852f09a493e428d84d2242213bc26920650536134814c84c709a484b423b84d241ea116c269209108a61348fd4843709a47e940f584d218ea00fc269003d021600983830756291a024c2b5009228ac02481d3010a1ef4290888904761eec54486c115360a947ca8a8709b62a32042c7bd0092051c0e986871dce01241528a9a80931eec21a80f505ae0eac024802d13b62d4c1a283a515fa0d74586808505322aba024c3ab03a600b4024821b0f7a1b0450588991f1d086e21a82d70092086c1d580f5068a1ef41d286c1045208b41318b6f06ba2e94042829915a9098e04d86a91c7d08b63de8c7a84530a94626829901361fbc573421d894231ea024c0f503a6222428d802d043a329c1148081009203ca114c51b03a603cc01b83c5230d08760e984350f7a2224343802d0dde3de48fb822884370eac21a82d703a600b4509810b043622243de8c3d0d0e31fc3388069054a3a6c9278db4843710d416b802d0756284c07a834518a6026c3f7829915d903d607a83ab10b2074c3dd821b081503d60e9840b0f7a1eec21a821d01ea2a7a10ecd3b25923cdc32a8879000e4adc12440f5805a10d416b81d30f761ef4205821d154208b47bc8a2b15360a943538263007621e430e86510c9603d45c6821084c7074c3de87bb086a00b44578035194e206a116c31d057e271c515839714be0f2c1e383a906a2293210ec12d145628ec4e3835715b5086e1ea83c9082907361ca8bda83570e9454b402d839a00b40d587bb0679085e1778301255a2cca0e6c1ab20da0b641d281cc835706ac0e6c02d145506ae016818787562d3a016c2b5005905ce0b9817d84ce05f46df82151b5505f611682171eb905ce0be817304420e747a2417382e63c720becda102e709ac6b68dff044238120a7c56d0af6061a0a5c2231b0d01ce26b896c80db0bf4133826b1c1500b603681cd00e61a1c03c802d1b82145c07b402d805a0d8c03990611e6d01ce039802d06c20d8c03681cd029e40348f18c8d0c6207dc8ec81f922720024310833b07920b7c076821d21020a2c7ef91430f7e10e40a5825f027d053e039802d06c601b40e691f9082201e40a5c2cf074a051e54d867114f901ce016836305f100b60e680731d222e7443c86510c9600b40a340f59f0e03d47cc41479c5a051c11a821b1c36098c7b04147827e088c7ac826b1c2904fe7cc826b1c7903d61118f58805b01cc0e68e91173a21e4205861d051a402c32a8ead00da0f241e783d7042249140a380f50b4213545ee82d7005a4564433807fa04209da039cf3700da01cc3608fe3039a39042054073839a102c3c683c9079e01cc23c82d880e7073420583cf07921e443c6878b05020c6c8908dc480db4ca415d81cd00da2b645ce83eb10f21944039807f0826) (ReplayFast.packedGroup 6 0xdec4c38b2513ba1902063c0c90042031c069449b94ce29944928fa3144112461ac89c681a7034c6bf448d8f7a1edc23cc46708db20f453844678742268a1adc7dd13e508961658c3280cf24945338a651442019c43b40cf819236ec069835b1afd032606480ce82fb367c233817d044a08e478c446782fa367c6cc82231b290d261a48850831f119c12f818e88cf063c1328eae88c31edc197445f9caa098471d41e380be2882063c35b018e0082035ca7100be303a022c1e3102220fc40787d90cb6011431f8453134a19dc6b0806a889b320c64285d2887315cc93c44358ada25321adc0c71ad1065e0cb835b072a0e345194431972a017c521442d9302017c492434985ca2cfc1a444259bea099475c43359efa38a424c8f7a81a7032c0628d728193032419a40cf9baa034c067441d8956226a061cee51bea030c730441184764a32207c11d003d0f1e1cf8a7c86c313a4783857e86b728c41cf8b5c866b031c6ea80c11c750bae7e882ea83270ed41dc819314b50bee1c681f08393066c1f0919682bf12cc2588651090a1af2057c29902be00dc05781c90a363742057c0af0f8d064e84a880082bf02bc3e085f102be4a5c3e3415f82be02bc0c987c685d72f045364193805e146c259415f815e19d498e87c6826b057c09a86f9032502be05786b70a3a03ce80584b2815f0ae4057851d05d6071c07942eb85f60cd4175839f00be0eac60843358392488c2ba80af0a3a072498d88890bd206dc3848675095d0bae175851d015e0cb40f3819b07c202441f542fb8a3a02bc19682fa865f1a54175432d806e03c217dc02f10f2192c39242eb85d6294c1cb8a7285eb079c00f803f09610bae1d0838d14c10ba631f84530c690a3e91986c2849f12344f1422b8456282c1d589c4845708ac5068eb10f5e27c2115c79500fb2a6c60a81cd00fa2b9460a83a517060eac0e6804318aa30540e68013176e31f41c18a0883cb4b5c14e41cd953631d41d587bb18f506d61e3902c82eb38dc6e482612406393a076ce351c5a09649018e04815720641dc832c814b1554076400d994200340528175159206d43d780aa836b328400680a502ea2b245708043036a2e0c83687be836b0e94006417580be303442181cc814b003465080a502ea2f0c3dd88430fbd05d60068ca115921eec055c3ab15cd02961ca800d994229bc50b8843001a297454a87bb072e2a72043ca6b07422a4a03ac5eb0f2500060f2800104ca000c12f8d01230e3cdc3d7828f00ea00b43dd87910f164b5c1e480a51e5e28ac04a808680eb000c132825f1e5a000405580750bde000c79b91870d261ee43c6854f1c261a1c17d8174815702ac00191871e6e0a3c0da88c12012001c00a808d049e47b43c58636836b02ac001826504be3cb400091871e6e1ebc3dd878d06360afc1bb8f2f16a22c2c1c58329065e2ab2055c00100261eec5a2407584ca097c16b812d1d0a068c2db89b68003000c12f82651e6e000438380ab230e1a4c322832305f20f3c11587b91a2235043438dc11e2e0a6c280823f036a01d428b8d9701ee0884944422b80063cdc38391870d260f3c6a08d0a8003000c8c38f3701560f3c132825f1a020c8c147878d0f221e2c96b8759000200b41b0814910a6033497840018006099412f8eaf00063cdc3c5826504be34048c3828f0f224b5c3dd87b923f202ac2039289042608e414182851b2e425479c81d701ce000479986f118e902ae132800304be340479b91870d260a3c05591f90f721eec3c687910f164b5c1e481e51e5a102c109823905060a1402c8d971cce4914026866917b21624115808317de00cc03d854f07ee4a94619422b9e72039c2838f330de212f462e41e584ca000c12f84071d5d02ae0018f371a820994001825f1a023cdc8c3869306460a3c78b87b90f1a1e443c58d110e0e14d46e086871c26153c96b8501047e0f2414d82d7036a00b405583c50d22107479885411d0a35546258f2d006a07920dac26504be000c1478eaf1a024a241108d9708da20740da918083cb08846cb40a58002252c04a8a26810f254c49e83c3082224da001c0870006304c32a91e30e923fec92c82e50f1a08ac71681e5004b097c1358ee91efe36dc74e840103463e2c052802483cb08ac001878d23c61d247fd81e51c86098471941e5810e000c3c6865504561ee48f182e524b2304c71683f1051210041748e6f1ae6377471b836f064a07943ea881f06b608e4110813f137a3852174c3f104c235ec6f18e4f046605641b7832503ca1cf41ad42899bd609846fc422b80061e3432a925923c61d247fd8c13010e10241ff8de902fe09b419c81b11be237b46f78d6b1bae379c0ac8325051106c611581b0851308844e7422b82fe09ac77d8e7f1a723c0419281a3137506c61358ef48323064471982471c41064612f82531ec5023e047825f048e35c2052c32506de48743f4408f9ae6094c6d64003814a402c047865110f200ec6d48007010e000c0fd86a10f5e1ee43dd878b05ae024c6af837d09020b2c19e8191008617542c68fc715362a84526886d054a4584445838f14324c448c88dfd06561c020c8c2d718ea2a5c5d982a5028602540d181071d2e00b422640a5811e1944052900b10f200ec0038d5f1b52064416b40a5a016023c3288879007636a416b80a50323)) (q (ReplayFast.packedGroup 6 0x1e2c483830100862be41ca845703720b6c588417d8a5e04243498405081205cc1f482b70cde087408e8551043201dc3c6878b120e0cf203bc405081205cc1f48219056e047495e869303d61b0410f90f5095240f44b78077042e106c11f801f08ae05f423f4551881204242028173084904763dd811c843b14bc2028409021205cc212827104e60ad415b8409080a087420cc52d1936308c89585710b0a106491e8182843b0adc3dd821d0a920eac0a34549856e1eec228821c8a8b1eec29fd2311b4d14be2048405021205cc29841b1932e0eac493417383020fd40bf41098812042429781730362101420a81b910f2192c1f4824f0a8a14fc2048405131d15161358df6844735341118d168a8718140e6453f844614fa084c173056e10242028109045601f43da8c7500262edc1a889f4821305cc29783e9081210140848d091bd209cc2a1824f849e3bea2a1c26b1a4e37ea084c4ff0212263a27fcefb1d9608846c8424f9d96088c787410984d604246b541b180060fa415b8409080a41847488c8d201a150c6e18de91706093c1398d391a4a09ac0ac8d6a82e714bc00183e907fe10242028173182619543a7841524b20ce40d88def1ad6375c27f8159139d05ce20284090a5e000c1f482b707fe05cc806830b06722d3c58584ff0d961e1c77e44ff8a7e0ca469941738a86000c8058545063a05cc77d8f011e0a3b2c78a8e7f0652150427f8b0d168212e42aa44ffa0160eac1cb84ff160e4c0c58744ff8aaa12e450f417382e62d341d58a2882e7402c0b986a709fe2d041358acc89ff17b427f45459d2232344e68b8315722bfa2a1c2e5201a478c4a4453f9d9609ac6f3453584e609c4732452f8812036a294ceb304ce3bea228c3ab14550fa620483e904da37a2217c01317b90fa613682b70812101429880030fea194443c8d5124621b04347800504220fa42178683073a08741d58147145510be204853100060adc44487be87eb194401d8878873b3b5c6fb41338266094c1ce43d99e420994711439d849a3832179cd7b04423872149ce23048e38d2125ce4b1c9a374c7228d750496391a147c39d1c9609947a242879c46093470241738d4e2cd20b0d2312089032e29892d701b5018e02a80cb00c632347c6816101b5032e14380cb00c6323406d40cb82e6018c64680550d8235449188889238a1b140658049051e08640e2428f810601345908bc9042101263da80488197015415e8fe3019505ce0318c8d00aa461c79b8693032a05848fc8b650f76047416741618c8a482435f411d91121b02031c11d00c605840c7805518d60d2c3e691e3201a105c0ca82d716c1058608e85eb02c247648f18fdf0c6105860c78063850e05cc0b081c5049e01843da80491242018c2288d8a849f47244f141c595fe05f61d58a1c82c306540b04173850e06540b082871d22071408e8055170600b4138827304da05cc33782cf0a12222436091cb02fa14fa0b9c11d00aa00b4136827304e20a1c74881c51706093c45486870a1222248e581730a7d093e02a826d050e3a449188d111b3e2bf2099c2931c55047629891d91bd102fe2f48acf1962120c36f861a80e31a4c95b4055891a015202bc1f703f200241ec405580ae476402a8279056e461a02bc05504f20adc179824480ab09e415b805704f2015429480bf0f9a34bc8068070817f3cdc02bc27900aa476438c8407031d015613c82b704f21ee413c87b300aa1f3429485430a6a015c1e4852f0a8a16744fc85ed210212040ff80a51e9218847dd4071882e305c05240559e6e09e402a83d707921ee402bcf470a8614d45188a15145e415451f40558a52150c29a8279049e02fc17887b90f661c4438487170a5e1514099805500ae27bc141807119f2033a02bcaef154a2c041fa8a2a80ab04cc2ce85370d260bc43938d310d8610cc8e287690c9e015c2aa829b023a02d402a41338b3a1a4c0038009085e357c3938133051d151629a827905ae010c5bd858d0a4914a62a1852916fa14d4264425b95f22bbc552825b1399150e297805f147514be29782788a6b09e43de85348a7f200c50e453584f2004c297ca3707561ee45bf45298f6609e2127c24f04f105860b08a328a4b285451f9161145d093e4ae87bd0f721ecc51d824f07562dfa127c02d00be004c1d5824e88d30ee41fd8829105a408481b846920390ab61dd910310520ab2242c427207a237c603873f090a03d2290c5d72585146609b83bb07f636bc414882b0b6640843f992ef0f3512ee0a084ba8a170f6c84d420f83d6083a09cc3e30271087610e8b4e85d3009c17444159a5e1052206c07924590f461d283d0876710341d944ff900a113a0c3c72f030d046e08d82f0899707b439680f4898f1eac520401989c200620d3c1a70ef1067e1ed819e897712ec2d685ab128112ee2fc875d0ad6346a25ac5bd1d0112be1d58930822b02fc1ad839f0229128e805802f096505861cf81608943461c38c884a878f0f1c5f844678f6e11b21f8c3f10f6e119a24fc30305da04b407f91c2819728ec3a8812d073e1a7c3d180ca86f71f348ec84b286b721bc48c434986923c841338f748693093412a8f44830f0dfc34d40d1991633bc1ad40cb86d60d247528303137e28ca061c0c30196373c0688e5c8197032c8f840d3830e28aa064cbf317fa) (ReplayFast.packedGroup 6 0x6e401a8009022e1b0497881d3038e047438b918704be094c7b48495201638c208ec7b30109045e000800881db0dbc0c8408f82e60682004c2cf0e1206e4203811d01da000c43c800523b234c492c82db006a0a4c0048e1f1ae208cc0478211052a0f2420d408f806a004c0da81b112cd002601a82db01da000c08e887924b234c48ec82930012001439382cf022e084400981b503621c44047824712ce08e471e4117852a0f3c1e482e30602023c0c8822106e6045a180c2471c290b6e15b82cf8d82000c076429782e638da094ce25049a381a08ec65101db03f401ac1b9080e120403b824f01da00d40e58693023a1ebc3dc86bf00fa19148fc81290715047603b81b9090203b401a81c703961b0438b84c5023a09fe63b805f153d04761d58a97150e13cc22a40ed837200d40e392f0806b06c424080ed056e06e420380ed006a1a4c08e422b994a096464c411d849e06e40eb87b90e221b0c8fc864d023a05b405180d281db06e434986c124061afc3d7864501d900d634980350455093e127826504be3cb2127ce3504b23812115d2170d7d00d60dc86510c8a00d43d787b901db01dc203840101da47e210fc25f02ea1bc41328f3882eb099479940ed80fa00040ba80ed02522d445568b450786004c5854129854a08bc701403583721b0415d864d0ca2188401684070e2e047410f8035025208ac2178f24806b191401a81e501e108ae328864d080e087c20087170e120aec016823f0c8a07ac00f81e51e260a5a10fc11d08ae03fc176805483cb027406e8283044e28ac4ec8aad1db22d120dcc1e50d26087c3618651031e06e410fc1e50f72480c10ec077031d079610e81e481ef0aec07b421d856e3b3210cc21914ee13e4494421989e613ac4934217813631220f2c6c100ee079210ad187222200fc01d809305ad08061a08253049a38420f2c003230d06e615b86c083631ef43dd86c082fb3b0412c8eec82e7097c1238e2482b7049492940a38472028a042c02d189e31246288ad3010a27ea0a5c1d124150476190830300a903f603b918681e7004c5be40cb9e96099472740c58a7a03f434840bf9e0209ac6f84077856e0ad403b84d5017e052c1398271023a032c07980c481971354199846502b5031605f82b7018a31d40658013176d032e2028409023a14a41f482b7056a01dc05f80c5019606c41ff82671d6a0ca4755411d82960adc15a8077017e03140658c7507d210242028693023a40ec3d7807c82970adc15a8077017e03140658c7507d210242028cf7036205f408ec21902e60604009822b13aa370a065cc751106052a062c409018a000c29880c5080a10241f480770006047415b82b5017e09cc13887af0372079410081b10f1a08646e092af207a09fc62c84fd0086032a100c4d50296486459c84fd128d079627484e50d9e26c20dcc273081203140018ebf04ca37ea08ec6ed19ee09cc1338ebe818b02fc03b82b5081206e437686a719ee14d408e8273018a37ea0dcc0bf00ee0fa415a82b7081210140f281b909d213f427d8201165609fc59c4201880a102415b83e900ee13540d892310402369c10a4201817e30dc1d58a7a8373101420482b7056a0fa403b80bf03ca13541ff811d040206e40d892af0432402c0a7815f23760e5c1d58922837306e44a14201880a102415b82b507d201dc05f820103c9085610c900b030211ca100c2b500ee02fc08e827f0756032a0f2c14b0d8206c677d8ecb049e13fc10a8d091d7904764d784f109ca13dc4d089a704fe265a05fc07709aa0fa415a82b7081210143dd8543023a07940d884af12a202fc2a284ff1a12036a0d8c409056e0ad403b87bb0a86047410081b109b622244cf41e58dda1aa437b86a719ee268413988890d0e3c4208ec2b70a861eec03b84d5081204743538cf703ca09cc13889f6823b0adc2a187bb00ee0fa42048405043a047410b8df904e20314731421d89f61354343821d165e02fe12780bf0d81087627484fb185506c610084e10361085e15b8409023a37a2100c4af134d079627484f509f630b20dcc4f709f6252a0a5c94518ea2cc427a894a8173111c05c84cc8213042427084f716e104265b484e516cd032e195892c80ef01dc08482b708121014065814b0c8a4abc231817d0d26053c809903b095612943c6878b120e0b5c0dc812d23da03a418d8d5f06fa174c66e8265192906e675b8265159905f615b84090a62000c29f414b82120fa4204840502fa14c40c081b91b860e7411c814a837305f420485310006034a0bec0cb02120fa415a82b707fe1024202827304e21a4c0a781b9043205f43c887bb0f1a1e2c180833d0a6e153c9698c23059e17fc636831b06fa07920bec2b702121a4c87a80cb0d8212ac204814f037210141f4821902fa153c08e833c82fb0adc36083ff04e209cc15a85490a5a44ac2c187bf2286106a0a7c0030695032e08482b7081210946fa800304a60d2c76a407782fa14bc138914502121a4c1398405081205cc35083e9056a0adc14f84250372151481d8201083201dc3c887af0f1a1e2c48384a50b4611ac921807d06020b5c0a791410e0a032c2e98885111e0df481b831b1f8e0e420dccebb04ca37da03bc27104e610142048109056a0adc20c8a2b0d260adc0dc903b00ed06e62028409257a05cc15b83ff0f1a)))) (q (q (ReplayFast.packedGroup 6 0x7e40088099060a0c4c0f382b702d609ec05d83811bbe225c0b785cd0daa08b20b7cc210b0208ea0b5d0ef09a217342448583088a1cc407a4125a32e09bc72f411b82d6394a080c2b701a20da438c871f0dd20264138826d051e402c92c80c18202392c7ae8e6b1f5a36fc7d480c105d104061358d751c2e39242118e4481b709bc13881bc80230d1438c80111095032644b8dde802321e401d92592016036c008807505720adc068834d02de44b42d093190e46402c23880c90756126a06dc2b701b6496443c803b02fe034206dc71901b5032e065826b04ce381a06cc1db01b5014e0ef80da80230364246871905720adc068801102de1052008c48d00ea0ae415b87c31096004436c81eb04de1fb43d4874d0e4608ec2f68052802316f4395874d024a167433592532436046c17181010021046e3bd87c281b31c6415c82b703f6046c39780d906fe05ca08dc71905720adc08d817381a207ec246884b24b20c2c0bf816f869a060208dc48d00ea0adc3e1826f04e6046c3d4875f0ec605bc06c40758e3206840f1828f00ea0adc1cf84c7053e1eac03fc3fb00fe20a203ac2b9056e01d40ff81c90f6e074a03ac77505720adc03a81d3040a05cc04c41e383c606843db871905720adc1024131822604c2102c1df13e9078e15c81a10f6e0adc38787230e320a3c04c900b04de09c413681d3028a10c497181bf0c6241743a381ff24b21b2c135824a83a7076c4fa41b580be0baa0d8c31b00a9068615b819100aa0d34068906d034230243db82b714e21784607806b0b1a2b2c3d591611839068615b834d173106461d28346830301ac0ed415983c62c7a098c08306b636ea08cc473093503e6391837a8133026413582551c4502667ba82531c95008e229887b10fa20d43ec92a30132008a043c08707622b2c1de8b98810f0ec45e240478456097c1328d00805314dc78f8047010e14dc01486750b8e16e408c84b1026203e406f8719240504c638c878d0d81046603b81190e2a011a08cc0470302021c0c88435192a334c6438ceb034605644e340f984a632cc08c8c92810f0fd4023c5370a7a011c07c80470a6e00a433a8131061a021a098c53d0a76011c16f8539032214dc014867503ce172c2bd80870caa08c208cc541197103e601d830b0261011e07c8d470322353429b80290cea356c2e385b9096e15e42bd824701be09b419f8d17064e011c102923f1489011e1368d17032235346098119064e09cc1388d65199a19740238207101a205c40a826f06de354a07cc223034215e42bd8191067e16e42e48c130f26088408c826b0f0e03e20d0c1b5036206820dac5c70b7214dc0148675096e064421a85790af60cfc2e585c90b8e16e40da81d304420c9c11e826b19260564226423d8a6e00a433a89bb13ce279404d8cb2844309ac65541d384d632a20dac26b193906460c885370a7a074c92381b483a714ec29b8752836b06448ec81a0832314dc01486750b9617241888305062606840da80df071206440e9839f0a6e094c1ca8cb31926150416b8bbe836b194443c80070b9617246af826f070906462e58537005219d42e4823d071214dc1298cb3192632e465485410321068629b80290cea021a0c8c37314b100a68058028823332e41358d6681f304646544029836a00a41858317062215dc2b6822108ea06040c8826b036a00a41888317061603e411081a10447091c13680de8443192c0fd41a1836a00a41888d4d0616351c68b83270af215ec19f8d6304462c2a0c8c1b500520c5c2e485b90f2603e418583110af215ec65c8ca9195632dc123878701be09b419f8119993a0c9c5dc40f980520fd4018c031196e0984652403184be09ac6a140298ada15dc110847108ea00c40c88029194a068413580df01f2350a014c029044215b42bb847108ea19540c8872100ee0af40758c9504d6046467a424784aa094c65b40318062088601481b18caa4962018c25f032215dc2b6847508e200c414880f98e26480a018c24701bd00a60da8191089615dc2b6828708ea11c407c824d052600a41108713240606c2014c53704be335c0d18a6b005200c2149ccb904be3512126c1910a6e03e4622856d0aee0a1c23a864b08e21c841268d5d1972126408c8d66849b03e42b68577050e11c423a872103220934043864b023109366e082218a6e16e416b85c90f2632dc3c38e93152503e62b68577050e11d43258471032203e41c78721052608840c8856d0aee0a1c23a864b08e203e41c7872104990a4e65c824d810e0466809825301bd03e614f824d04be32e2018c38d14b100a61b6853714d60b946528d4519ae34f40188029106620e43ea87eb01f2046469a8305059634dc1a78a48850f0604043424d871e097c1104205996e068c66c40878b9216e43c98205010e0b24126826b1971021e29b8086840b17242dc87930a6e074c12682d704090936164826b0443324c2a08cb2840b14dc1cf8c0a836b32340da41d399b6068c65c41b58ada15dc83084748323064428985150a2e171c2dc84b7036a06e603b82bc836b19440d080df040a0d2c0018879000e357c69587c68363037c0d0c253048e32920c8c5770ada11c4684846e82e709c49714129850e094c1ec411d849a326201ac0351e46099409441178a6e4b5c3d9869a806b094c094400980ee) (q (ReplayFast.packedGroup 6 0x107407cc37d25ad018e3dd80490f6a1ef4074800900ee03e4031840708061b140b082d706ce020c19882c3038a4b340be406381f2127c03180f9093e03a400485e90c2a184c07e91bf05ae04b43de87bb0d261af4327903b0a8601dc0e289ef054a0a148fc821f028503e63dd80e90f7a48c46a880090bd21ed42fe807701f20c8422b80fb0396185430980fd0d261af481d92330c9e47b44578f791abe428c02384b1059611cc2418769251d03ee07c832101d2002403b840b0d8a47b403880fc81f3101c10e40e980ee3cda06dc70d1155008e31f802281b316544e340459c3a39446bd8027804e0112068cb290b5212fa065c59b090a109c33d92908193048c20740c18e220d2a04cc35514e101fe02a8b8280f730541e38671035d01d60cd83e11c1e083c1c3407385c20bf2011c4530cb6008c33c401b80220af2005c1ed0016006c8f740678d1e1e02032c5470ff64ba2025d1370ba500a61f190911a561dec94a928d0db21b740258bb117aa132c3a08d51070a0e04351828504e618540338313005229c403982a91a2a38b403283f31f1501ce1f1928d1a561b74848804b17aa132c5d887410d460e04033828b04e61854930402991420e141cf8e2d00e63454032897d1c8639547278325005101ce45081cf01a1019e1f1909100962ec43a0928d1a561b745ea84cb070209cc36c8d511e6d01965fc839f1511012e02580598f5a11e2025d28d0db24a541f190910d460f5413b806500ce012c2ba8059251a1b6494a83e321221dec70785a302e205ec0bc8527064207d415880f080cf076c0ef8abd25c5012e1f19091251a1a8c13b877b1c1e180403381f50ca204e41588fdf20ba003c1f585b921020fe40ec804b060a49d2033c3e3252a4a3436c86a321220f5413b8065230e019c79b406d85420672033c791008e44947ec837d0636352c18f4065857a09cc07280eb23763f7c81a86510c9e11cc039405b82ea38ea02ccadf03b1013e4c28c0509d23052014c965172613a45db4021833e004638c802100b609b4137801120160ae415b80290c62013c0a4835f067212e466384131a1a160c0c292591a12187c121808d00da4ac46f081da809f00a415b807e80530adc027802908f1013e02d827100424b8c136801105720adc0a481ad00ce015464681f7009e076c2fd80f90e460e941cd849a809f015415b87b707a1008602d826d04e209bc15c82b70042013c02c87b700c9019e3778ce12019019684a81d507a20154165843921021c8c30b404f80220ae402d8021009e09b4138900b056e1ba4080864b00cd016601082b708c1008602c82b9056e016c04c81dd04da09c413782730022402c391871f00ea01ec23980650042364c6c38d911afa09746b5407ba01600dc646808300f60b2c221843908dd01d613882732016402426782eb096601d492c90fb0c3e090a03ac473026201941cf82190041016615c82b700b207741b480d113e9016600881010c96187c02c805b04da09c4139900b05720adc374807507ca034412190fb018102660a880da80b71c3c02d404fa01634240274065822a0d6c48e897b073e01a4032406d8022079c0078007002a0f3419d806c80b71c7c391801105720adc06580c901b20cbc014805b03be37a202dd00b09660bac0f3835f013237a40ed805b07ce017c6ef821903e20fcc1b8833514cd036600882b9056e08dc02c83e3251a213c1c085730b0e076c185830503060362064c2b70f621edc064805881b303441b480988197402c02a837b191a0e941cd8118819308dc19740bf821a0c6402a406d87da0162029c36901a204a2008c2b9056e1c3c3918719094201b413782710196123402980d9028a4b8c0df91b703323454121861f00221f44064839f017e064c1da8a54819329a4216805f1802080a05fca8f126a1374545407f80520cba03ac2b706d1019e1b480d10181013e01b808300f6147c2cf804e80b30adc014848d0f8500a608086250c42187415c82b700ea0bbc3db836506d21d1c82e802901b21874310862505de016407d8cfc80b31874310862505de09bc425402982021874310862505de0adc03a83650e8e41741b480e90f561da43db871f0e461c3c1a2861f05720a7c0f7900b03ea1bbc1828125020600a40a282fd177a0ebc13a848b036e05dc23984a300b2044c216815900ce367404a811a80b30e7c03f40298052402c1f7889700b209c4121848b001e02fc23980c8817f05dc05f41018e460046080801104e605ac0b7c1eb048210420b5c1010f560adc1974101891a0044138826f0e32040415b87c300ea0d940b592e319fa417418980cb036a29020b5c2b70f8601d41b280e90e3e0044138826f04e607ac38c810105720364805802924b221e4189830508e60014003905d02d6049444b82430c4e18bc3b480c988924b1405f405987de0322008c7191096496400887b720161c7c23984b305720adc4d183ab0742019a008c70f02de1c6442581f9002202641828313056e01640b983e3096a3f7c3e141738e1e05bc38c884b2016016438f925908e612cc15c82b7065e0bac3d583ef00be0bec03340598e32212c0fc801101320c1415b83811bbe016419782eb00be131a02cc719109607e4008809910f2001c00280e90052040415c80bd053a01641088669258a37a20b7c7191096) (ReplayFast.packedGroup 6 0x37c3c6903d0a2e198433181e10f160a0407780e101fe045414e85cf0366003c00a8a8108b602dc0aa91ed066e0fda077c517111203bc08987c6822b01f404c884b0036461c34380df0a2e1e2c3c6828101fe173c540845b016e014c2b2814c81ff037c34884710b46167c0298af703b103160cd83e1070d006e00d918681331adc062407d81fe0264250807c8133045408b80fd02323f8c1d2809902360d243c6849e823704547f180fd06d504663748118822b04548c3411981fa046206fc0df04a6047208cc0ff0f8d045e07e8278822b03f400d4039874a00e207fc7af01fe0d9413c812901fe0642089c27b0f110406072853081ff1dc465f86e105e2212c3c6821b0eb2065a067c39f0921031600882448097066c1f08cbd260a4134059857b0095028e2ce91ce806f00dc922861d10f100f62748f1a805712341a540178c9a304c19191870866011c349878d21ea1b0c07f81150146033c243802b06f21d4418a840b1ab21d3438b87110e12044c11480170e5210dc01e80c50a0236cc095845d10e9033e187835280571e3407f80a3005600bc20090808147045407f8c13230e1a4c326878d0d8643d4246804708660c8c39981051182022c08084ab05ae368c8f68315005a093c388802f23f205b443080a3019e252a08acc13230e1a4c3c690f50c9a1b0c07f854d0a96044e38b802b090e12c207fcc13230e1a4c3c690f50e12193424680ff065d0406349864d25ae03ac6ac822c81ff05bc3e1405b80b6096412f8e0a81f7094428640f985da06c207bc3a5074e2a6207ac407005d01160228e58804f35cc71c8e3d004e3852075c2431a9240240f940c38c9a0332053c02f0f7a1eec0538c6b0186037603b80dc814f074409682d7018601dc3dd87bd0c221d4405380dd81fa3cdc066c6930d79029e0fe80a706960852061c0c318d6194432a8077005e074416b812d014d030e07480090c9e17a401786150002100407e8071096101860308a3a8183043c53840bd83e20e541c68a70816f0044075816502ce05a42c28575005a02dc238900b06060c8413c40b78d0e03ac0b3858510ea00b41e38011005a05940b480eb02ce161443a8149039e305405b8c0f14e22c8c27b86711d4e068c72940b7873e06741a68147152e13dc7d540719866402201fc26104d635ca017c0771d9a01dc05e80b700e6063c3288009090e00bc001834b0f7a1c5c01f90810bda01c404580c3020d00fe01f84b0805f01dc05b802f031d02f603b80b7031e02f403b8ecc817b053c328871724b203da01fc03f10f102de05b8ee904be37e205bc26b0511029e3e68416811f0c2c92440738002000c015c001201600aa031cf35138d0136047829680570004004804d01020c2c182802b0ca207b403b82d70126030434980f90696018c07a87bd0e2e1c2405e80b7014e0b441bb82c121f201cc20540bd8d260b2c1e7820b0ad1029e03b8001009a0c2c004802b01020b5c0498063016e0ddc026800100ee0c2c004802b01020b5c0498063016e0b440f686510d2603d41a587170b761b5438487bd01f20304182840b019a01ce07d828300e603740534073817a01cc8518227071502f605e8005094503ee14d820d21460cb40678106819b01dc16b823f012502de17180151abd02062f683a280c7000402682d3005f357c003802e809b4764000402b98261cb4186878d10ca1f341ba400180ee00048c38f370d261e34004812f0c9a013487a84cb091e093c38887171ab2407c8fc8081061e00ac0698235045e016c79884211e7101363c68309238d000603b9187043a01340e38407080203a40048001207a17b407d806303da01dc07c80810aae40e407f8575037e022c14180b7097243fc13182df10ba0b0c1c5404d800203a407e804d010303e434980090bda14dc03b84a7095210cc2e9878b06fe1cbc08b861a809b03a407e869301f6018c10e81d7080e002400085ed00ee155c81c80ff0ade01342e6878b06fe1cbc5319201022e004c81d824f23f2028c5a2404d800203a400485ed207215bc2ab810501fa03e407d8063043a075c2038401207a14dc03b841d25ae033408080f100ba0d0c8518081009a0a6c3848d8323f2084c4ec8689168a28ac2ed81e8820303fc0f68283056212e40938fba819b03fc07d8063043a075c07e840701d20024000903d00ee0b4c6c680f110ba0792000c21d01f6018c074800903da01dc20380fd0d26044c19091ed115e357c851803d06fe0b4c080929320761ebc066807d0cca000419e82a51fd5044e096830302ad0426084807e81f7018c074800900ee03ec3c884ad0bda461c349811300ee063c081c077080e040a089d2932075040e080816d06060c840ab41018206093a07dc0e901f6018c0f68077230e011c21981010f160dfc7a08187002a1ecc38d83d714c60eb49188363034e2b64190824f02da040a080c0e9001203ec03b91870866011c03181ed083a1a4496b8fdd21f20b9c421818f080e093c0808cc5064205b409082d902064a4c3434103a3f2028c19e410180ee101c127802d05ae01dc709810100261754021858d07a62a7c3d787b90a4a24c403e84fd05ed040603b89ad035601fc51b8b71055602542748e3a81f703f407cc5d10b8a172c2df80f880c703a400480770bfa1ed43dd85e900c6052c8c38047030e))) (q (q (ReplayFast.packedGroup 6 0x2c0268057000642048e68c8901a6000432a8879000a49646098007002a0aec00480f51c5a003402b82e5009a007c9258025804a008c013ce3f046a3962011c03f04c208e409f401f801a0004026800b0702005400382bb0caa496406d8c130036000c3d98085005e402c004829b01c6003400382bb006e03d4113866f1c5a000402b82e5009a0094179849304c2125a00ac077001200c4006800b0002013461983812102000c02b87bf002a1dec4748e0f0046007c14582c50269007e0068009006e00040f3800701e20cb400f80ad00de135a011c00d00160004026800900ee00c400187bf01ea00bc8058c330702001c07380270e720a140114027800e038c006800b0ef6180480587a90ae6161c2c1925109a614cc29340158002000c3eb8a9a8003003400382b50001003602480068003006c00a8001001a3cda00bc06513ad000679b802701ea000405f801701f1009e07e801b002a030c07a80010635006e14c8006802b002c1e4801b0f5e0054030401b8036005607a8001002a3cda00dc007005a03cc12d80f30036001c01684c8803701fc1528007005a09a45ab89df06a20d9c7c04007800e01dc07a802f001e000400d80270f761ebc0059091070230cc3ba9197235a02348e0802b00121a4c35c80150f1a003401980390206010c34082f90cca3f9a01cc55305ce241c06484a90172042402d4033801e01dc0038dc904be003c00380771b920994797402b800e03a2013c00701ea000403b801b004e029c06e831b0c9a3cda013c02f000e000400580f500ee006c3df8b9103ae003c1c08f3700121a4c06180cd2076040c32782e6803702fc07c80171e6d001e013900b26320b5c0038003003601dc805824907ea4b24049401b8006009c015900b263200cc03b800f003617342e7900900e20fe4023401ba016001c01385fd0f6a00bc0e58605039a000c0158077001e18543098031007218440af801b01ea074401d82850e720a2c7f08083044e031c4a7403b826a44fc343401b931a00ec09a801b24a2022c028403b8e721a6423784410dcd009e0038033005e402c001800b009a00ec0a78077001e1efc8408c330ef612dc707802703ce1b940b78ced03ea02d201dc00b08020e02019c0a700ad001e3de800b2016000c03b80f5001e00cc32a874f18260b1c43c92592102001c01d819b235a0ff43be89931ab20ecc0208575037e0a0c73b87112526019c13f403b8066195443c80050f7a002c00780030e9e420492c8c1300ee014c3d980f5005e402c0eb815b1b4a44b46ac83990422089c342871d0f8900ce3de800f001600cc026908080671ef407a807700a600ec007800b005e402c0f380330aae3ab481c811f2382075c2ba82fc80670b5c3d980f500ee1ef4805803b10f219440198417005e070c32586510016000c0b6813d1c5a000c08383990546011409f4033807621e432586510c3a0b5c005802f2016000c0eb9165082e3de413f80330422089c228403b8076013418e40398072395412f8ce4809b000c03b8073001e00bc031805f009a071c02b830504920c34185800b20160b3404085750b36028c880828300cf4bc471683ab14560bcc3558a25007d0136026806300be019c02b8077060a1ecc0398e2d005e075c8058081010a1aac1d58a2b00f238fc11982351af6342472c407984be3e4424a803701ce332c022c2390089019e02b830d00cd017e0318057061a017c033d00b1d59017e02b800b009a1ecc1658a9f18ee017c16e406380ee01cc02b830b2016011a026c7bf00c61e9403b807300ae0c3418581e700162f543728657014a011c040859b0a4e0132031c7bf001601dc039824906fe003c02b830d0616079c3d485730482104432b80a4804f14ac013405780ee014e001805701ee015c02982d723b203d4104405782ae014e00192a70026015c007800b2102113a021c42b008609a2026c4d7006d011e16b8ffb082d011601f8db6804f0ccc01b4023844e008c12f82610089008e09f802704d636dc7ac80231f2100de01b803984d6117a01bcf9504be395201ac03504d6097c7c540359c6e0984727400b81f6000c005401b853626f409a400b80ee3cdc01c800a802b043400b82ec8017002c0048077001e005400d87b30d5e1c2438b8f47006a15a452f825115322a8c4998013006e293c06383bf0506013201aca5f0f6600b40578a19153e0f0454b905b00c5006e32880cd00e6003c03b804d1e8e03b452f401580ee461c03980f500ee002c0048693002a17b400d8017017e43d200dc31b072611fa00acd5f011a01dc219804720121a4c03980f50ba600540618d5106361c6c033401581ea1ecc07580f8801700242f880770f16000c0058d5f2012011c21981f2801f1004017400b81fa002a006c0f500e613ba005c00b001e04cc04c807a8017461c007884b0f161e3400d86b100fa145c81e800d1fc622242cf800b00a6039423b84410519003600d884b0f1a40f403e800d0016014c1d48014801b02643e3801b230e145c425878d207a003c09980df0f161ae403e8281081a01e40e08583088611cc3488429031604e4006827d006a021c3b98256801b1f1c28b896d04021e2465f86f1075e2edc4538c752052003200ac1d90a61003e4258707230e212c95991870036040403e80991096006c8c3862d0d0e) (ReplayFast.packedGroup 6 0x41d404d8ca2803b0f6c04d8e36802b0004008818d0bb60e7c7728eeb19ce1474288852317f630140068593087a182457a8867173241d41ed87971dc1004e0008003073e26140098bfb012e01ac0ed80050f8e00446f540138002000c1cf806b130a2b2c0c68c0f0bb6002c0098c05013e06a420f40138002000c1cf806b03b6002c00280130a0a1f1a009c0011dca00443e3400b80020024001839f09aa002c607800f17f600544c284e709f2004c60240158002000c1cf80090016303c0078bfb00d62b2c2838c0509ca3054008801513e6076476c84bd1dd5005600080050016000c1cf8009181e003c5fd8507180a137c006809100d62b2c60e82ff247230242c680c1195a02a45cc400f8002135426c84f309d60052005c0010012000c1cf800b001e2fec00e87b71829007600084d509b613d42768015980a2614691800c801f00040058009000a000c1cf82ff091a305400a801b001e2b2a00ac001182a13544c2804f09f6004e241913f0019003e000839f183a141c60283a50d9e13845b28189001e0032005c001107a000a004c00100060e7c005846700020054001839f00262b2c0c6800917f6026c2f1800b0d8e001460e8c15199e0e940c4888716ca2e643fc83ab0a16069460d835f020a27cc6e392e9181100560008003073e004c565800917f6002c3638005183a123460a84db09ea13b41d28189180a26140068b65173232ec1ed822480270004001839f00122fec005930f130a004c27a84dd182a1b6c6024013800200240058003073e2fec04d85fd002e1dd42f580c5009609cc42040098002002c001839f000a12341d28b65002a0024565819b07c2202c281877f13e61b9c32f8667107a1dd400981c9018a1a7c139810b0d4a0c1c0478213000d0026000800b00060e7c002848d074a2d9460a86c7183a0bfc0c48b9907b60b2c285800706be27cc2368137232e00240dd8c0502a6006401e800d078a261200ac001000a002c2468003182a1f041cf83a516ca1b1c60e82ff0012301402784e1003600345658189001f2e641ed816315820f12004c0010eea1b1c1cf85030dbe1b8c565828d0011002e0008003073e00140058c050db61f1a005c00100060e7c0358acb181e1b1c0028c1d05fe170c4c2800f17f6028426c800d002a00442918ee508da0e940ec805506ba002a00ac00109b2305431c8cce801f000400287c70002000c1cf800500d62b2c3638c1d05fe1b4c36b8189173211b41d285f107960152005cb9900020e7c0c48c1c801306245cc40058002016400080050f5611e2002c00100060e7c607877b05fe305400283df23a642343638c0509ca13046678bfb07aa0302002c00108f20004001839f0ef60f8c607806b159630545cc8141001200145fd40098002176c1cf84f10a422624434886d013a209c4458c31199e11ec23e86c702ba3012002c00100060e7c17f83d5021d000e0008a710016286400182ff003a2a841f88c150012003c52683a1153e00544e38007019e00143cf800d0d8e34846fe4005819e001200ac35d0221003e0008a710776159c4e380150bd6003a00acfe3150e073c2d090bd0c2e00342879113151900260008a710016286400e8aa1126200540008a7100162864001801d07e2305455083bb1262035454682ff07b60e8454f839b032a06e477081d50c2a0d5c0048f89184e2a1a00ec00114e2286400187ad001f0e8454f400b800211e4000800f073e007c5508a9707c2002c00e809d01762a342628775018a09c40118a4d07ba0442011c00109ce0ee42618f89182a1c5c01a400b801e0e7c54b85af113a002c526401f8002003c7e6802321a2007a011c001073e003c00b8a9707c2232c262801d013a0e6c912819507aa2a1a00bc00108f1003e000839f001e0164550400f873e005c526904b138e0e840078a9f057e072200bc001261e412c1cf89c71262232c84a920f1fb602740598a8d15420fc460a8dfd18860d8427487e1110a2a7c27180d7253e1c0c0e4800d25e2017433782d50b3e39a2001c001073e000c550877b152e232c1cd8195002e47a41ef91d3211a30543638a8d07aa139454384c122a9005e000839b032a0e7c0018aa1152e293423c8001076e0e7c46587ab07aa3054543852110e620bc00b400380020e7c54b87950f8e1f0c088839f0046000c52640238706440c4e3886720da3f1c5484003873e232c1ed902d0596001c120908100060f2c4e381491149005600a8a4c803f2b7c2c380290221006e987800100d5005e1578006802b0ab400340139b8e1dd4093807480070d641508002801f0ee41a7813b0155003600083c680170e7c06c89c7069e11a2004ccc510b608dc0d68285087d001e00081ae800b01a428c40038776158c1fd4001801e00340008003009a002c1c080070696420461980890009001e006800b000a00040268c332102001c28e9254800b00340008057009a000c00380092016005415d801b005e03d43d980851c5a00140fd864b01a6001c15d801304d601e2009c027000e09840118e3901ce124c01b4005800e005415d800901ea38b43d9800d0016006c0008057009a0e0417280030e661954609887924b200148ae877d070a062c009801f05060cb438e802480270b5c00680010006001c01683991456004c10b8016800b000432a8879001a)) (q (ReplayFast.packedGroup 4 0x1dd42468a7121421ccc00288a70e92043a002c001000601b40358acb181e29c417f858d01820acc65689f306ae2e62001c011091a0004008800b00060e7c60a8013130a00145fd809700020e7c4c281b910823c0a002c0010022000c1cf8013130a001460a800b0012307417f8095074a2d9400d8c050d9e005422c8513159600341f0880b13e60064003401b80020e7c60e8503257e1d5c565809d0b0a1f040c6905903760f0c5cc40158002000c1cf80050026261404a8c150016002460e86cf1cad004e0008005182a0044005800900060e7c60e82ff00362b2c0098bfb0bd2141c048851b180a1b3c0c4846d074a2e6472b877516ca0f6c0dd82cb04ca383c0a98c3305ea3d3a009c0010006178c1cf801b1596001460a80110016002460e809b0d520e945b287c10bd6004c0e7861513e60054602847d195e20ec618401580022814058850909a2173c006843b0b2e12ec8588b98802700047fa800d10fe3bc46024011800200143e380010026000c1cf806b15960634607800b0012001460e82ff002200540ec8023173200945fd801d003d0096000839f012202a4087402380020e7c0358acb181e034460e401f80023e5c2888523180a0284006401d8002004400e85db0bf20e7c3cb860d10ce007c6028d130a2211ec69f87e6803f) (ReplayFast.packedGroup 3 0x80bd0002000c0028c15054a001a002c001000601b42468c0f00d62b2c00b87ab00122e640028773018100260008c1d14e20bfc0688cad031213542c685930d8e229c006800f01962fea002c001000601b400b87ab183a12340358acb181e29c40028bfb00122e6406881890d8e003a004c001000601b45388017000a2fec04d848d00d62b2c60782ff07b60024604858d01823fa416582370216420412089f30796082c0d640098002000c0368a71002e00145fd809b0eea12340358acb181e0a7c17f86b31af20084007809d25323b6408289f30aa6127415340058002000c03687ab183a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25826 : (runProg 6 (evenMask 217) (s25826,get4 s25826 0) p25826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h70 h78 h84 h87 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u23 23),Z5043,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u128 Z1661 128),Z5769,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6933 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3823,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1185 87),(R Z5166 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1913,(R (R Z5872 u60 60) u124 124),Z1913,Z1913⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7185 u16 16),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1325 30),(R Z5351 u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2076,Z6302,Z2076,Z2076⟩,⟨(R Z2864 u64 64),(R Z7373 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z613,Z4863,Z613,Z613⟩,⟨(R Z1513 u94 94),Z5646,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),Z6742,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3153,Z7644,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z997,(R (R Z5078 u78 78) u84 84),Z997,Z997⟩,⟨Z1754,Z5790,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6960 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z315,Z3875,Z315,Z315⟩,⟨(R u22 Z1212 22),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1969,(R Z6052 u70 70),Z1969,Z1969⟩,⟨Z2734,Z7244,Z2734,Z2734⟩⟩,⟨⟨Z499,(R Z4755 u78 78),Z499,Z499⟩,⟨(R Z1359 u94 94),(R Z5378 u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2093,Z6418,Z2093,Z2093⟩,⟨Z2885,Z7413,Z2885,Z2885⟩⟩,⟨⟨(R u30 Z679 30),Z4881,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 (R u22 Z1534 22) 30),Z5678,(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u107 Z2275 107),Z6789,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3237,Z7693,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3671,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1083 87),(R Z5127 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1818 107),Z5819,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z6980 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,(R (R Z4112 u60 60) u124 124),Z354,Z354⟩,⟨Z1255,Z5257,Z1255,Z1255⟩,⟨Z2017,Z6120,Z2017,Z2017⟩,⟨(R Z2784 u86 86),(R Z7305 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4789 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1411,(R Z5406 u84 84),Z1411,Z1411⟩,⟨Z2175,Z6476,Z2175,Z2175⟩,⟨Z2979,Z7442,Z2979,Z2979⟩⟩,⟨⟨Z808,(R Z4912 u78 78),Z808,Z808⟩,⟨Z1588,Z5712,Z1588,Z1588⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨Z152,Z3735,Z152,Z152⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5146 u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1873,(R (R Z5851 u60 60) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R Z7062 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z387,Z4426,Z387,Z387⟩,⟨Z1305,Z5303,Z1305,Z1305⟩,⟨Z2055,(R Z6240 u16 16),Z2055,Z2055⟩,⟨(R u87 Z2831 87),(R Z7335 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z590 u16 16),Z4837,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1445,Z5611,Z1445,Z1445⟩,⟨(R u43 Z2218 43),Z6664,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3041 107),Z7557,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4988 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1612 87),(R (R Z5747 u60 60) u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2336 45),(R Z6911 u70 70),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z979 87),(R (R Z5051 u60 60) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u128 Z1671 128),(R (R Z5776 u60 60) u124 124),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R Z2457 u16 16),(R Z6939 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z231 65),Z3828,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1189 87),(R Z5170 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z1930 109),(R Z5968 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7192,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z471,(R (R Z4664 u60 60) u124 124),Z471,Z471⟩,⟨Z1337,(R Z5358 u84 84),Z1337,Z1337⟩,⟨Z2080,Z6332,Z2080,Z2080⟩,⟨(R u128 Z2868 128),(R Z7383 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z617,Z4867,Z617,Z617⟩,⟨(R Z1517 u94 94),Z5652,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6767 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3179 u64 64),Z7661,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1001,(R (R Z5084 u78 78) u84 84),Z1001,Z1001⟩,⟨Z1770,Z5798,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6965 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3883,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u22 Z1216 22),(R Z5198 u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1981,(R Z6058 u70 70),Z1981,Z1981⟩,⟨(R u22 Z2750 22),Z7288,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4760 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1365,(R Z5384 u84 84),Z1365,Z1365⟩,⟨Z2098,Z6428,Z2098,Z2098⟩,⟨(R u113 Z2921 113),Z7419,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4891 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1538 30),Z5691,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2301 45),Z6801,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3263,Z7750,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1098 22),(R Z5132 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1833,(R (R Z5829 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z6996 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,(R (R (R Z4177 u60 60) u78 78) u124 124),Z360,Z360⟩,⟨Z1279,Z5273,Z1279,Z1279⟩,⟨Z2022,Z6140,Z2022,Z2022⟩,⟨Z2789,(R Z7315 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u107 Z548 107),(R Z4793 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1415,(R Z5411 u84 84),Z1415,Z1415⟩,⟨Z2197,Z6540,Z2197,Z2197⟩,⟨Z2991,Z7463,Z2991,Z2991⟩⟩,⟨⟨Z812,(R Z4919 u78 78),Z812,Z812⟩,⟨(R u87 Z1600 87),Z5716,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2323 109),Z6870,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,⟨(R u22 Z1114 22),(R Z5150 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1880,(R (R Z5857 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u113 Z2616 113),Z7112,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z398,(R (R Z4460 u60 60) u124 124),Z398,Z398⟩,⟨Z1310,(R (R Z5310 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2059,(R Z6248 u16 16),Z2059,Z2059⟩,⟨Z2840,(R Z7339 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z597,(R (R Z4846 u60 60) u124 124),Z597,Z597⟩,⟨(R (R Z1464 u84 84) u124 124),Z5620,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2224 43),(R Z6713 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3047 u124 124),Z7572,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4999 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1616 87),Z5753,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2357 109),(R (R Z6919 u16 16) u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R (R Z5055 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5781,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u128 Z2477 128),(R Z6943 u70 70),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z244 u70 70),Z3842,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1193 87),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1950,(R Z6032 u70 70),Z1950,Z1950⟩,⟨(R u113 Z2713 113),Z7216,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z477,(R (R Z4700 u60 60) u124 124),Z477,Z477⟩,⟨Z1347,(R Z5368 u84 84),Z1347,Z1347⟩,⟨Z2085,Z6364,Z2085,Z2085⟩,⟨(R u128 Z2877 128),(R Z7389 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4871,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 Z1525 30),Z5662,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2246 43),(R Z6775 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3198 128),Z7669,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R Z5116 u78 78),Z1005,Z1005⟩,⟨Z1777,Z5805,Z1777,Z1777⟩,⟨(R u113 Z2516 113),(R Z6969 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z3962 u60 60) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1220,Z5242,Z1220,Z1220⟩,⟨(R Z1991 u70 70),(R Z6072 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2768,(R Z7296 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1388,(R Z5392 u84 84),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6440,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,Z7427,Z2942,Z2942⟩⟩,⟨⟨Z750,Z4897,Z750,Z750⟩,⟨Z1573,Z5696,Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z6819,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3298 128),Z7819,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1102 22),(R Z5137 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1850,(R (R Z5836 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z7018 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z369,(R Z4182 u78 78),Z369,Z369⟩,⟨Z1286,(R (R Z5282 u60 60) u124 124),Z1286,Z1286⟩,⟨Z2047,Z6164,Z2047,Z2047⟩,⟨(R Z2810 u23 23),(R Z7324 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4797 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1421,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1421,Z1421⟩,⟨Z2203,Z6612,Z2203,Z2203⟩,⟨(R Z2995 u124 124),Z7477,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z822,(R Z4941 u84 84),Z822,Z822⟩,⟨Z1604,(R (R Z5729 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u109 Z2327 109),(R Z6889 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3321⟩⟩,⟨⟨⟨Z176,Z3763,Z176,Z176⟩,⟨(R u87 Z1177 87),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1885,(R (R Z5861 u60 60) u124 124),Z1885,Z1885⟩,⟨Z2647,(R Z7174 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R Z402 u70 70),Z4505,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u30 Z1314 30),(R Z5341 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2063,(R Z6272 u16 16),Z2063,Z2063⟩,⟨Z2846,(R Z7345 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z604,Z4851,Z604,Z604⟩,⟨(R u30 Z1468 30),Z5633,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2228 107),(R Z6718 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3134 109),Z7586,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u22 Z894 22),Z5017,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1625,(R (R Z5758 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u109 Z2363 109),(R (R Z6924 u16 16) u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R (R (R Z5070 u60 60) u78 78) u124 124),Z993,Z993⟩,⟨Z1731,Z5785,Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R Z6953 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3861,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1198 87),(R Z5185 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1962,(R Z6042 u70 70),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z7232,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z485,Z4741,Z485,Z485⟩,⟨(R Z1354 u94 94),(R Z5374 u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2089,Z6402,Z2089,Z2089⟩,⟨(R u128 Z2881 128),Z7401,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4876,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1529 30),(R (R Z5669 u60 60) u124 124),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u107 Z2269 107),Z6783,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3232 u64 64),Z7678,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,(R Z5123 u78 78),Z1009,Z1009⟩,⟨Z1782,(R (R Z5814 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R Z6975 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4022,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1237 87),Z5248,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R Z1995 u70 70),(R Z6094 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2777,(R Z7301 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4781 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1407,(R Z5398 u84 84),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6456,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2970 u60 60),Z7431,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z773,(R Z4908 u78 78),Z773,Z773⟩,⟨Z1579,(R (R Z5705 u60 60) u124 124),Z1579,Z1579⟩,⟨(R u109 Z2314 109),Z6833,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3305 128),Z7843,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z5142 u78 78),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1863,(R (R Z5844 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z7027 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4252,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1296,Z5297,Z1296,Z1296⟩,⟨Z2051,Z6218,Z2051,Z2051⟩,⟨(R u87 Z2822 87),(R Z7328 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z579,Z4831,Z579,Z579⟩,⟨Z1430,(R (R Z5595 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u43 Z2212 43),Z6629,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7508,Z2999,Z2999⟩⟩,⟨⟨(R Z826 u78 78),(R (R (R Z4949 u60 60) u84 84) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1608,Z5741,Z1608,Z1608⟩,⟨(R u45 Z2332 45),(R Z6902 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3357⟩⟩,⟨⟨⟨Z185,Z3793,Z185,Z185⟩,⟨(R u87 Z1181 87),(R Z5159 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1889,Z5868,Z1889,Z1889⟩,⟨(R Z2652 u60 60),(R Z7178 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4544 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1319 30),(R Z5347 u84 84),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2067,(R Z6284 u16 16),Z2067,Z2067⟩,⟨Z2853,(R Z7357 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z609,Z4858,Z609,Z609⟩,⟨Z1506,(R (R Z5640 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2233 107),(R Z6726 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3145 109),Z7608,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5032,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u30 Z1636 30),Z5764,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6928 u16 16) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z958 u23 23),(R (R Z5044 u60 60) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1668,Z5770,Z1668,Z1668⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6934 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3825,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1186 87),(R Z5167 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1918 109),(R Z5954 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u84 84),(R Z7186 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z455,(R (R Z4612 u60 60) u124 124),Z455,Z455⟩,⟨(R u30 Z1326 30),(R Z5352 u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2077,Z6304,Z2077,Z2077⟩,⟨(R Z2865 u64 64),(R Z7377 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z614,Z4864,Z614,Z614⟩,⟨(R Z1514 u94 94),(R (R Z5647 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),Z6758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3158,Z7646,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R (R Z5079 u78 78) u84 84),Z998,Z998⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6961 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z318,Z3880,Z318,Z318⟩,⟨(R u22 Z1213 22),(R Z5192 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1970,(R Z6053 u70 70),Z1970,Z1970⟩,⟨Z2746,Z7253,Z2746,Z2746⟩⟩,⟨⟨Z500,(R Z4757 u78 78),Z500,Z500⟩,⟨Z1360,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1360,Z1360⟩,⟨Z2094,Z6420,Z2094,Z2094⟩,⟨(R u128 Z2886 128),Z7415,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u30 Z688 30),Z4884,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1535 30),(R (R Z5684 u60 60) u124 124),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u107 Z2277 107),Z6794,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3239 128),Z7695,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1093 u86 86),(R Z5128 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1819 107),Z5821,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z6988 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z356,(R Z4138 u78 78),Z356,Z356⟩,⟨Z1275,Z5258,Z1275,Z1275⟩,⟨Z2018,Z6124,Z2018,Z2018⟩,⟨(R Z2785 u86 86),(R Z7308 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4790 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1412,(R Z5407 u84 84),Z1412,Z1412⟩,⟨Z2176,Z6478,Z2176,Z2176⟩,⟨Z2982,Z7448,Z2982,Z2982⟩⟩,⟨⟨Z809,(R Z4913 u78 78),Z809,Z809⟩,⟨Z1591,Z5713,Z1591,Z1591⟩,⟨(R u109 Z2320 109),Z6858,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨Z158,Z3737,Z158,Z158⟩,⟨(R u22 Z1111 22),(R Z5147 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1875,(R (R Z5854 u60 60) u124 124),Z1875,Z1875⟩,⟨(R u113 Z2604 113),(R Z7064 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z388,Z4456,Z388,Z388⟩,⟨Z1306,Z5305,Z1306,Z1306⟩,⟨Z2056,(R Z6242 u16 16),Z2056,Z2056⟩,⟨(R u87 Z2832 87),(R Z7336 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z591 u16 16),Z4838,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1451,Z5613,Z1451,Z1451⟩,⟨(R u43 Z2221 43),Z6674,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3042 107),Z7567,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4989,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1613 87),Z5748,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2338 45),(R Z6913 u70 70),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z980 87),Z5052,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1672 u94 94),Z5777,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6940 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),(R Z5171 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1931 109),Z5978,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z7195,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z4674,Z472,Z472⟩,⟨Z1341,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1341,Z1341⟩,⟨Z2081,Z6336,Z2081,Z2081⟩,⟨Z2873,(R Z7384 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z618,Z4868,Z618,Z618⟩,⟨Z1518,Z5653,Z1518,Z1518⟩,⟨Z2242,(R Z6769 u16 16),Z2242,Z2242⟩,⟨(R u128 Z3186 128),Z7663,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),Z1002,Z1002⟩,⟨Z1771,(R (R Z5799 u60 60) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R Z6966 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3884,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u22 Z1217 22),(R Z5203 u84 84),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z1983,(R Z6062 u70 70),Z1983,Z1983⟩,⟨(R u22 Z2754 22),(R Z7293 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4761 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1371,(R Z5385 u84 84),Z1371,Z1371⟩,⟨Z2099,Z6430,Z2099,Z2099⟩,⟨(R u113 Z2924 113),Z7420,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4894,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 (R u22 Z1539 22) 30),Z5692,(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u45 Z2307 45),Z6802,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3292 128),Z7754,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1099 22),(R Z5133 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1837,Z5830,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z6997 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,(R (R (R Z4178 u60 60) u78 78) u124 124),Z363,Z363⟩,⟨Z1281,(R (R Z5274 u60 60) u124 124),Z1281,Z1281⟩,⟨Z2043,Z6148,Z2043,Z2043⟩,⟨Z2790,(R Z7316 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z551 107),(R Z4794 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1416,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1416,Z1416⟩,⟨Z2200,Z6552,Z2200,Z2200⟩,⟨Z2992,Z7464,Z2992,Z2992⟩⟩,⟨⟨Z813,(R (R Z4934 u60 60) u124 124),Z813,Z813⟩,⟨Z1601,Z5721,Z1601,Z1601⟩,⟨(R u109 Z2324 109),Z6871,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z5151 u78 78),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1882,Z5858,Z1882,Z1882⟩,⟨(R u113 Z2617 113),Z7133,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z399,(R (R Z4501 u60 60) u124 124),Z399,Z399⟩,⟨Z1311,(R (R Z5311 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2060,(R Z6254 u16 16),Z2060,Z2060⟩,⟨Z2841,(R Z7340 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z599,Z4847,Z599,Z599⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5622 u60 60) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2225 43),(R (R Z6715 u16 16) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3108 45),Z7574,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5009 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,Z5754,Z1617,Z1617⟩,⟨(R u109 Z2358 109),(R (R Z6920 u16 16) u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,Z5056,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5782,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2480 128),(R Z6944 u70 70),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z258,Z3847,Z258,Z258⟩,⟨(R u87 Z1195 87),(R Z5181 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1955,(R Z6034 u70 70),Z1955,Z1955⟩,⟨(R u113 Z2714 113),Z7217,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,(R (R Z4712 u60 60) u124 124),Z478,Z478⟩,⟨Z1348,(R Z5369 u84 84),Z1348,Z1348⟩,⟨Z2086,Z6372,Z2086,Z2086⟩,⟨Z2878,(R Z7392 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z628 45),Z4872,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1526 30),Z5665,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u43 Z2247 43),(R Z6776 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3209 u94 94),Z7673,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,(R Z5117 u78 78),Z1006,Z1006⟩,⟨Z1778,Z5806,Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z6971 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3998,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1221,(R (R Z5244 u60 60) u124 124),Z1221,Z1221⟩,⟨(R Z1992 u70 70),(R Z6074 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2771,(R Z7297 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R Z511 u78 78),(R Z4766 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1389,(R Z5393 u84 84),Z1389,Z1389⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6442,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2946,Z7428,Z2946,Z2946⟩⟩,⟨⟨Z753,(R (R Z4901 u60 60) u124 124),Z753,Z753⟩,⟨Z1575,(R (R Z5699 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u45 Z2311 45),Z6823,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3299 128),Z7833,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z5138 u78 78),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1853,Z5837,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7022 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z4204,Z372,Z372⟩,⟨Z1287,(R (R Z5289 u60 60) u124 124),Z1287,Z1287⟩,⟨Z2048,(R Z6170 u16 16),Z2048,Z2048⟩,⟨(R u87 Z2817 87),(R Z7325 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4798 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1424,(R Z5417 u84 84),Z1424,Z1424⟩,⟨Z2204,Z6614,Z2204,Z2204⟩,⟨(R Z2996 u124 124),Z7479,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z823,(R Z4942 u84 84),Z823,Z823⟩,⟨Z1605,Z5734,Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R Z6891 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3325⟩⟩,⟨⟨⟨Z178,Z3764,Z178,Z178⟩,⟨(R u87 Z1178 87),(R Z5155 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1886,Z5862,Z1886,Z1886⟩,⟨(R Z2649 u60 60),(R Z7175 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z403 u70 70),Z4507,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1315,(R Z5342 u84 84),Z1315,Z1315⟩,⟨Z2064,(R Z6276 u16 16),Z2064,Z2064⟩,⟨Z2847,(R Z7347 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z605,Z4852,Z605,Z605⟩,⟨(R u30 Z1471 30),(R (R Z5635 u60 60) u124 124),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2229 107),(R Z6719 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3137 109),Z7592,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z907,(R (R Z5018 u60 60) u124 124),Z907,Z907⟩,⟨(R u30 Z1626 30),Z5759,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2381 u78 78),(R (R Z6925 u16 16) u70 70),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,(R Z5071 u78 78),Z994,Z994⟩,⟨Z1742,(R (R Z5786 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z6954 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3866,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u87 Z1199 87),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1964,(R Z6044 u70 70),Z1964,Z1964⟩,⟨(R u113 Z2725 113),Z7233,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z488,Z4745,Z488,Z488⟩,⟨(R Z1355 u94 94),(R Z5375 u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2090,Z6404,Z2090,Z2090⟩,⟨Z2882,Z7406,Z2882,Z2882⟩⟩,⟨⟨(R u109 Z660 109),Z4878,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5671,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u107 Z2270 107),Z6785,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),Z7679,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1010,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1010,Z1010⟩,⟨Z1784,(R (R Z5815 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z6976 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4034,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1247,Z5251,Z1247,Z1247⟩,⟨Z1996,Z6104,Z1996,Z1996⟩,⟨Z2781,(R Z7302 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u43 Z522 43),(R Z4786 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1408,(R Z5399 u84 84),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6464,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2971,Z7432,Z2971,Z2971⟩⟩,⟨⟨Z774,(R Z4909 u78 78),Z774,Z774⟩,⟨Z1582,(R (R Z5706 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2315 109),Z6842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨(R u22 Z1107 22),(R Z5143 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1866,Z5845,Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R Z7032 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4301 u60 60) u84 84) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1299,Z5298,Z1299,Z1299⟩,⟨Z2052,Z6226,Z2052,Z2052⟩,⟨(R u87 Z2823 87),(R Z7330 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4834,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1434,Z5596,Z1434,Z1434⟩,⟨(R u43 Z2213 43),Z6638,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3011 43),Z7526,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z827 u78 78),(R Z4950 u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u87 Z1609 87),Z5743,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2333 45),(R Z6904 u70 70),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3384⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3794,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1182 87),(R Z5160 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1890,(R (R Z5869 u60 60) u124 124),Z1890,Z1890⟩,⟨Z2660,(R Z7182 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z429,(R (R Z4578 u60 60) u124 124),Z429,Z429⟩,⟨(R u30 Z1320 30),(R Z5348 u84 84),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2068,Z6296,Z2068,Z2068⟩,⟨Z2856,(R Z7358 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z610,Z4859,Z610,Z610⟩,⟨Z1507,Z5641,Z1507,Z1507⟩,⟨(R u107 Z2234 107),(R Z6727 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3147 109),Z7612,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5033 u60 60) u124 124),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5765 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6929 u16 16) u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),Z5046,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u128 Z1669 128),(R (R Z5771 u60 60) u124 124),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨Z2435,(R Z6936 u70 70),Z2435,Z2435⟩⟩,⟨⟨(R Z193 u84 84),Z3826,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z1187 87),(R Z5168 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1924 109),(R Z5956 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7190,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨Z1335,(R Z5356 u84 84),Z1335,Z1335⟩,⟨Z2078,Z6320,Z2078,Z2078⟩,⟨(R Z2866 u64 64),(R Z7379 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4865 u60 60) u124 124),Z615,Z615⟩,⟨(R Z1515 u94 94),(R (R Z5650 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6764 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u30 Z3165 30),Z7647,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R (R Z5080 u78 78) u84 84),Z999,Z999⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6963 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3881,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u22 Z1214 22),(R Z5195 u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1972,(R Z6054 u70 70),Z1972,Z1972⟩,⟨Z2748,Z7255,Z2748,Z2748⟩⟩,⟨⟨Z501,(R Z4758 u78 78),Z501,Z501⟩,⟨Z1361,(R Z5380 u84 84),Z1361,Z1361⟩,⟨Z2095,Z6422,Z2095,Z2095⟩,⟨Z2889,Z7417,Z2889,Z2889⟩⟩,⟨⟨(R Z693 u16 16),Z4885,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 (R u22 Z1536 22) 30),Z5685,(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u45 Z2299 45),Z6796,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3242 128),Z7728,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1096 22),(R Z5129 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1827 107),(R (R Z5825 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z6994 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,(R Z4140 u78 78),Z357,Z357⟩,⟨Z1276,(R (R Z5265 u60 60) u124 124),Z1276,Z1276⟩,⟨Z2020,Z6128,Z2020,Z2020⟩,⟨(R Z2786 u86 86),(R Z7310 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4791 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1413,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1413,Z1413⟩,⟨Z2177,Z6486,Z2177,Z2177⟩,⟨Z2989,Z7449,Z2989,Z2989⟩⟩,⟨⟨Z810,(R Z4917 u78 78),Z810,Z810⟩,⟨(R Z1594 u23 23),(R (R Z5714 u60 60) u124 124),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2321 109),Z6863,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z5148 u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1877,Z5855,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z7065 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z396,(R (R Z4457 u60 60) u124 124),Z396,Z396⟩,⟨Z1307,(R (R Z5307 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2057,(R Z6244 u16 16),Z2057,Z2057⟩,⟨(R u87 Z2833 87),(R Z7337 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z592,Z4839,Z592,Z592⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5614 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2222 43),Z6690,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),Z7570,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4993,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1614,(R (R Z5750 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u45 Z2339 45),(R (R Z6917 u16 16) u70 70),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z981 87),Z5053,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1678,Z5779,Z1678,Z1678⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6941 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1191 87),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1939,Z6000,Z1939,Z1939⟩,⟨(R u113 Z2708 113),Z7200,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z473,Z4676,Z473,Z473⟩,⟨Z1342,(R Z5361 u84 84),Z1342,Z1342⟩,⟨Z2082,Z6350,Z2082,Z2082⟩,⟨(R u128 Z2874 128),(R Z7385 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4869,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5656,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u43 Z2243 43),(R Z6773 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3195 128),Z7667,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,(R (R Z5086 u78 78) u84 84),Z1003,Z1003⟩,⟨Z1772,Z5800,Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R Z6967 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,⟨Z1218,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1218,Z1218⟩,⟨Z1986,(R Z6064 u70 70),Z1986,Z1986⟩,⟨Z2762,(R Z7294 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R Z508 u78 78),(R Z4763 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1383,(R Z5386 u84 84),Z1383,Z1383⟩,⟨Z2100,Z6434,Z2100,Z2100⟩,⟨(R u113 Z2928 113),Z7424,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4895 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1542 30),Z5693,(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u45 Z2308 45),Z6806,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 Z3293 128),Z7759,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1841,Z5833,Z1841,Z1841⟩,⟨(R u113 Z2553 113),(R Z6998 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,(R (R (R Z4179 u60 60) u78 78) u124 124),Z365,Z365⟩,⟨Z1283,Z5276,Z1283,Z1283⟩,⟨Z2044,Z6154,Z2044,Z2044⟩,⟨Z2793,(R Z7320 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u107 Z554 107),(R Z4795 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1418,(R Z5413 u84 84),Z1418,Z1418⟩,⟨Z2201,Z6554,Z2201,Z2201⟩,⟨(R Z2993 u124 124),Z7475,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z820,(R Z4939 u84 84),Z820,Z820⟩,⟨Z1602,(R (R Z5722 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u109 Z2325 109),Z6872,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318⟩⟩,⟨⟨⟨Z172,Z3761,Z172,Z172⟩,⟨(R u87 Z1175 87),(R Z5152 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1883,Z5859,Z1883,Z1883⟩,⟨Z2626,Z7159,Z2626,Z2626⟩⟩,⟨⟨(R Z400 u70 70),(R (R Z4503 u60 60) u124 124),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u30 Z1312 30),Z5312,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2061,(R Z6256 u16 16),Z2061,Z2061⟩,⟨Z2843,(R Z7341 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z602,Z4848,Z602,Z602⟩,⟨Z1466,(R (R Z5629 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R Z6716 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3115 45),Z7576,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5012,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1618 87),Z5755,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),(R (R Z6921 u16 16) u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R Z5060 u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5783 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2481 128),(R Z6947 u70 70),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u22 Z261 22),Z3848,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u87 Z1196 87),(R Z5183 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1956,(R (R Z6038 u16 16) u70 70),Z1956,Z1956⟩,⟨(R u113 Z2718 113),Z7225,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z480,(R (R Z4724 u60 60) u124 124),Z480,Z480⟩,⟨Z1349,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1349,Z1349⟩,⟨Z2087,Z6384,Z2087,Z2087⟩,⟨Z2879,(R Z7393 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4873 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 (R u22 Z1527 22) 30),Z5667,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u43 Z2249 43),Z6779,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3211,Z7674,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1007,(R Z5118 u78 78),Z1007,Z1007⟩,⟨Z1780,Z5807,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z6972 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4000,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),Z5245,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z1993 u70 70),(R Z6080 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2772,(R Z7299 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z512,(R Z4767 u78 78),Z512,Z512⟩,⟨Z1390,(R Z5395 u84 84),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6450,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2965,Z7429,Z2965,Z2965⟩⟩,⟨⟨Z755,(R (R Z4902 u60 60) u124 124),Z755,Z755⟩,⟨Z1576,Z5700,Z1576,Z1576⟩,⟨(R u45 Z2312 45),Z6824,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3300 128),Z7834,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z5140 u78 78),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1858,(R (R Z5840 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z7023 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4241 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1292,Z5290,Z1292,Z1292⟩,⟨Z2049,Z6182,Z2049,Z2049⟩,⟨Z2819,(R Z7326 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z559,Z4826,Z559,Z559⟩,⟨Z1425,Z5592,Z1425,Z1425⟩,⟨Z2205,Z6616,Z2205,Z2205⟩,⟨Z2997,Z7502,Z2997,Z2997⟩⟩,⟨⟨(R Z824 u78 78),(R Z4946 u84 84),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u87 Z1606 87),Z5737,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),(R Z6895 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3326⟩⟩,⟨⟨⟨Z180,Z3765,Z180,Z180⟩,⟨(R u87 Z1179 87),(R Z5156 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1887,(R (R Z5863 u60 60) u124 124),Z1887,Z1887⟩,⟨(R Z2650 u60 60),(R Z7176 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z404,Z4508,Z404,Z404⟩,⟨Z1317,(R Z5344 u84 84),Z1317,Z1317⟩,⟨Z2065,(R Z6278 u16 16),Z2065,Z2065⟩,⟨Z2850,(R Z7349 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z607,Z4855,Z607,Z607⟩,⟨Z1477,Z5638,Z1477,Z1477⟩,⟨(R u107 Z2230 107),(R Z6721 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3141 109),Z7593,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z929,Z5023,Z929,Z929⟩,⟨(R u30 Z1627 30),Z5761,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6926 u16 16) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R (R Z5075 u78 78) u84 84),Z995,Z995⟩,⟨Z1743,(R (R Z5787 u60 60) u124 124),Z1743,Z1743⟩,⟨(R u113 Z2506 113),(R Z6955 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u87 Z1200 87),(R Z5188 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1965,(R Z6046 u70 70),Z1965,Z1965⟩,⟨(R u113 Z2726 113),Z7234,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,(R (R Z4748 u60 60) u124 124),Z489,Z489⟩,⟨(R Z1356 u94 94),(R Z5376 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2091,Z6406,Z2091,Z2091⟩,⟨(R u128 Z2883 128),Z7407,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4879,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1531 30),Z5674,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2272 107),Z6787,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3235 u64 64),Z7682,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R Z5125 u78 78),Z1042,Z1042⟩,⟨(R u43 Z1789 43),Z5816,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z6977 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z348,(R (R Z4040 u60 60) u124 124),Z348,Z348⟩,⟨(R (R Z1253 u84 84) u86 86),Z5254,(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨Z2006,(R Z6108 u16 16),Z2006,Z2006⟩,⟨(R Z2782 u86 86),(R Z7303 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4787 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1409,(R Z5404 u84 84),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6466,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2972 u60 60),Z7434,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z775,(R Z4910 u78 78),Z775,Z775⟩,⟨Z1584,Z5710,Z1584,Z1584⟩,⟨(R u109 Z2316 109),Z6843,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R u22 Z1108 22),(R Z5144 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1867,(R (R Z5847 u60 60) u124 124),Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z7056 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z384,(R (R (R Z4303 u60 60) u84 84) u124 124),Z384,Z384⟩,⟨Z1301,Z5299,Z1301,Z1301⟩,⟨Z2053,(R Z6234 u16 16),Z2053,Z2053⟩,⟨(R u87 Z2828 87),(R Z7332 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4835 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1440,Z5598,Z1440,Z1440⟩,⟨(R u43 Z2214 43),Z6646,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3018 43),Z7527,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z828,Z4981,Z828,Z828⟩,⟨Z1610,(R (R Z5744 u60 60) u124 124),Z1610,Z1610⟩,⟨(R u45 Z2334 45),(R Z6905 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3388⟩⟩,⟨⟨⟨Z189,Z3799,Z189,Z189⟩,⟨(R u87 Z1183 87),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1892 45),(R (R Z5870 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,(R Z7183 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4580 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1323,Z1323⟩,⟨Z2069,Z6298,Z2069,Z2069⟩,⟨Z2859,(R Z7360 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z611,Z4860,Z611,Z611⟩,⟨Z1509,(R (R Z5644 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u107 Z2235 107),(R Z6732 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3150 109),Z7619,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z933 u84 84),Z5034,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u128 Z1658 128),Z5766,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6930 u16 16) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z962 u23 23),(R (R Z5048 u60 60) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u128 Z1670 128),Z5773,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R Z2456 u64 64),(R Z6938 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z1925 109),(R Z5966 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7191,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z462,(R (R Z4640 u60 60) u124 124),Z462,Z462⟩,⟨Z1336,(R Z5357 u84 84),Z1336,Z1336⟩,⟨Z2079,Z6328,Z2079,Z2079⟩,⟨Z2867,(R Z7380 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z616,Z4866,Z616,Z616⟩,⟨(R Z1516 u94 94),(R (R Z5651 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),(R Z6765 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u30 Z3176 30),Z7648,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1000,(R (R Z5083 u78 78) u84 84),Z1000,Z1000⟩,⟨Z1768,Z5797,Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R Z6964 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3882,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u22 Z1215 22),(R Z5197 u84 84),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1975,(R Z6056 u70 70),Z1975,Z1975⟩,⟨(R u22 Z2749 22),Z7278,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z505,(R Z4759 u78 78),Z505,Z505⟩,⟨Z1362,(R Z5381 u84 84),Z1362,Z1362⟩,⟨Z2096,Z6426,Z2096,Z2096⟩,⟨(R u49 Z2902 49),Z7418,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z724,Z4887,Z724,Z724⟩,⟨(R u30 (R u22 Z1537 22) 30),(R (R Z5690 u60 60) u124 124),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u45 Z2300 45),Z6800,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3246 128),Z7744,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z5130 u78 78),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u107 Z1828 107),Z5828,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z6995 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,(R Z4146 u78 78),Z359,Z359⟩,⟨Z1278,Z5267,Z1278,Z1278⟩,⟨Z2021,Z6132,Z2021,Z2021⟩,⟨Z2787,(R Z7314 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),(R Z4792 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,(R Z5410 u84 84),Z1414,Z1414⟩,⟨Z2178,Z6518,Z2178,Z2178⟩,⟨Z2990,Z7451,Z2990,Z2990⟩⟩,⟨⟨Z811,(R (R (R Z4918 u60 60) u78 78) u124 124),Z811,Z811⟩,⟨Z1599,Z5715,Z1599,Z1599⟩,⟨(R u109 Z2322 109),Z6869,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨Z160,Z3758,Z160,Z160⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z5149 u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1879,Z5856,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z7070,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z397,(R (R Z4458 u60 60) u124 124),Z397,Z397⟩,⟨(R u30 Z1308 30),Z5308,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2058,(R Z6245 u16 16),Z2058,Z2058⟩,⟨Z2834,(R Z7338 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z596,Z4845,Z596,Z596⟩,⟨(R (R Z1463 u84 84) u124 124),Z5618,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u43 Z2223 43),Z6694,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),Z7571,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4994,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1615 87),(R (R Z5751 u60 60) u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2356 109),(R (R Z6918 u16 16) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R (R Z5054 u60 60) u124 124),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5780 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6942 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1192 87),(R Z5177 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨(R u113 Z2712 113),Z7215,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z475,(R (R Z4684 u60 60) u124 124),Z475,Z475⟩,⟨Z1343,(R Z5367 u84 84),Z1343,Z1343⟩,⟨Z2084,Z6356,Z2084,Z2084⟩,⟨(R u128 Z2875 128),(R Z7388 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4870,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 (R u22 Z1524 22) 30),(R (R Z5660 u60 60) u124 124),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u43 Z2244 43),(R Z6774 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3196 128),Z7668,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R Z5115 u78 78),Z1004,Z1004⟩,⟨Z1775,(R (R Z5804 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z6968 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3886,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1219,(R Z5206 u84 84),Z1219,Z1219⟩,⟨Z1990,(R Z6070 u70 70),Z1990,Z1990⟩,⟨Z2763,(R Z7295 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z509,(R Z4764 u78 78),Z509,Z509⟩,⟨Z1386,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1386,Z1386⟩,⟨Z2101,Z6438,Z2101,Z2101⟩,⟨(R u113 Z2937 113),Z7426,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4896,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,(R (R Z5695 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6812,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3294 128),Z7764,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1101 22),(R Z5136 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1849,(R (R Z5835 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z7012 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,(R (R (R Z4180 u60 60) u78 78) u124 124),Z366,Z366⟩,⟨Z1284,Z5279,Z1284,Z1284⟩,⟨Z2046,Z6160,Z2046,Z2046⟩,⟨Z2795,(R Z7321 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4796 u60 60) u84 84) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1419,Z1419⟩,⟨Z2202,Z6608,Z2202,Z2202⟩,⟨(R Z2994 u124 124),Z7476,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z821,(R Z4940 u84 84),Z821,Z821⟩,⟨(R u87 Z1603 87),Z5728,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2326 109),(R (R Z6885 u16 16) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩⟩,⟨⟨⟨Z174,Z3762,Z174,Z174⟩,⟨(R u87 Z1176 87),(R Z5153 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1884,(R (R Z5860 u60 60) u124 124),Z1884,Z1884⟩,⟨Z2628,(R Z7173 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4504 u60 60) u124 124),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u30 Z1313 30),(R Z5340 u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2062,(R Z6264 u16 16),Z2062,Z2062⟩,⟨Z2844,(R Z7343 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z603,Z4849,Z603,Z603⟩,⟨(R u30 Z1467 30),Z5630,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2227 107),(R Z6717 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3121 45),Z7578,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z883,Z5015,Z883,Z883⟩,⟨Z1621,Z5756,Z1621,Z1621⟩,⟨(R u109 Z2361 109),(R (R Z6922 u16 16) u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3555,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R Z5069 u78 78),Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5784,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,(R Z6949 u70 70),Z2483,Z2483⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨(R u87 Z1197 87),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1959,(R (R Z6040 u16 16) u70 70),Z1959,Z1959⟩,⟨(R u113 Z2719 113),Z7228,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z484,(R (R Z4728 u60 60) u124 124),Z484,Z484⟩,⟨Z1353,(R Z5373 u84 84),Z1353,Z1353⟩,⟨Z2088,Z6386,Z2088,Z2088⟩,⟨(R u128 Z2880 128),Z7399,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4874,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R u22 Z1528 22) 30),Z5668,(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u43 Z2251 43),Z6781,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3226,Z7675,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R Z5122 u78 78),Z1008,Z1008⟩,⟨Z1781,Z5809,Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z6974 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4006,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1236 87),Z5247,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z1994 u70 70),(R Z6086 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2774,(R Z7300 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u43 Z519 43),(R Z4768 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1392,(R Z5397 u84 84),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6454,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2968 u60 60),Z7430,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z772,(R (R Z4905 u78 78) u84 84),Z772,Z772⟩,⟨Z1578,(R (R Z5702 u60 60) u124 124),Z1578,Z1578⟩,⟨(R u109 Z2313 109),Z6825,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3304 128),Z7837,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1105 22),(R Z5141 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1862,Z5843,Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R Z7024 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4244 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1293,(R (R Z5295 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2050,Z6186,Z2050,Z2050⟩,⟨(R u87 Z2820 87),(R Z7327 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z565,Z4827,Z565,Z565⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨Z2206,Z6620,Z2206,Z2206⟩,⟨(R Z2998 u124 124),Z7507,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z825 u78 78),(R Z4947 u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u87 Z1607 87),(R (R Z5740 u60 60) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),(R (R Z6901 u16 16) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩⟩,⟨⟨⟨Z182,Z3773,Z182,Z182⟩,⟨(R u87 Z1180 87),(R Z5157 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1888,(R (R Z5866 u60 60) u124 124),Z1888,Z1888⟩,⟨Z2651,(R Z7177 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R Z405 u70 70),(R (R Z4542 u60 60) u124 124),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u30 Z1318 30),(R Z5345 u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2066,(R Z6280 u16 16),Z2066,Z2066⟩,⟨Z2852,(R Z7351 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z608,(R (R Z4856 u60 60) u124 124),Z608,Z608⟩,⟨Z1503,Z5639,Z1503,Z1503⟩,⟨(R u107 Z2232 107),(R Z6725 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3143 109),Z7595,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5026 u60 60) u124 124),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1630,Z5763,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6927 u16 16) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3581,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R (R Z5076 u78 78) u84 84),Z996,Z996⟩,⟨Z1744,Z5789,Z1744,Z1744⟩,⟨(R u113 Z2507 113),(R Z6959 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z3874,Z309,Z309⟩,⟨Z1201,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1201,Z1201⟩,⟨Z1967,(R Z6050 u70 70),Z1967,Z1967⟩,⟨Z2731,Z7238,Z2731,Z2731⟩⟩,⟨⟨Z495,(R (R Z4752 u78 78) u84 84),Z495,Z495⟩,⟨(R Z1358 u94 94),(R Z5377 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2092,Z6410,Z2092,Z2092⟩,⟨(R u128 Z2884 128),Z7411,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4880 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R (R Z5677 u60 60) u124 124),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u107 Z2273 107),Z6788,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3236 u64 64),Z7683,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1082 87),(R Z5126 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1815 107),Z5818,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R Z6978 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,⟨Z1254,(R (R Z5255 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2012,Z6112,Z2012,Z2012⟩,⟨(R Z2783 u86 86),(R Z7304 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4788 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1410,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1410,Z1410⟩,⟨Z2155,Z6469,Z2155,Z2155⟩,⟨Z2978,Z7439,Z2978,Z2978⟩⟩,⟨⟨Z776,(R Z4911 u78 78),Z776,Z776⟩,⟨Z1585,Z5711,Z1585,Z1585⟩,⟨(R u109 Z2317 109),Z6844,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨Z146,Z3733,Z146,Z146⟩,⟨(R u30 (R u22 Z1109 22) 30),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1869,(R (R Z5850 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R Z7060 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z385,(R (R (R Z4304 u60 60) u84 84) u124 124),Z385,Z385⟩,⟨Z1304,(R (R Z5300 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2054,(R Z6236 u16 16),Z2054,Z2054⟩,⟨(R u87 Z2829 87),(R Z7333 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z588 u16 16),Z4836,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1442,(R (R Z5605 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u43 Z2217 43),Z6660,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3037 107),Z7553,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z829 u78 78),Z4986,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1611,Z5745,Z1611,Z1611⟩,⟨(R u45 Z2335 45),(R Z6910 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3390⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3800,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1184 87),(R Z5164 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 Z1905 45),Z5871,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2675 u124 124),(R Z7184 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4592,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1324 30),(R Z5350 u84 84),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2072,Z6300,Z2072,Z2072⟩,⟨(R Z2862 u64 64),(R Z7371 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z612,Z4861,Z612,Z612⟩,⟨Z1510,Z5645,Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z6736,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3151 109),Z7639,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z934 u86 86),Z5036,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u128 Z1660 128),Z5768,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6932 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25826 ok25826)
