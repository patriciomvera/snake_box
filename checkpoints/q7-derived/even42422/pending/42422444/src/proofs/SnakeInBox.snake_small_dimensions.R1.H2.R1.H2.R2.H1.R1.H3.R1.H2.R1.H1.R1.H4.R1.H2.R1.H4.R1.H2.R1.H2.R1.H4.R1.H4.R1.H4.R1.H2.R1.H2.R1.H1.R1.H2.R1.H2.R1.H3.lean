import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s20713 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 9298239971626505338924) (lf 1155209) (lf 1155209)) (node (lf 11879702697) (lf 17248993330) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568621101266) (lf 127556905418802) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3457297)) (node (node (lf 82209907429036952849055752) (lf 9298086866831360507980) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1126004373065261226) (lf 909804095509250060) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 8523603999) (lf 3318163)) (node (node (lf 981886983952629915) (lf 1157532865769537548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1026937276964864197) (lf 882790193923571734) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 62129722466349) (lf 8043564121643404345360)) (node (node (lf 1333096279248805896) (lf 141303082745878) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 114912858267791) (lf 134155988795414) (lf 114912858267791) (lf 114912858267791)) (lf 136905775456473) (lf 9371900838335818137628))) (node (node (node (lf 11342585993) (lf 8043708253324154880046) (lf 11342585993) (lf 11342585993)) (node (lf 64325524299813) (lf 1157559258209747018) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711884953) (lf 135255501078596) (lf 16711884953) (lf 16711884953)) (lf 3227941)) (node (node (lf 1946361877) (lf 9298140911126400680014) (lf 1946361877) (lf 1946361877)) (node (lf 16980091053) (lf 891802895702589454) (lf 16980091053) (lf 16980091053)) (lf 1827033) (lf 3277173)) (node (node (lf 103914386186381) (lf 1157532865903755278) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147913) (lf 135250936365078) (lf 128106595147913) (lf 128106595147913)) (lf 9298240007368016167084) (lf 6346382606463792283672)) (node (node (lf 163831125229611) (lf 1157540563290570778) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027448525) (lf 108862657413156) (lf 14027448525) (lf 14027448525)) (lf 138004481663163) (lf 7527091324072197799966))) (node (node (node (lf 1207006484530167821) (lf 9298113875234985246772) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1107989974287311014) (lf 141303754948724) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 138003676356819) (lf 3277107)) (node (node (lf 5838675991) (lf 9372081028500401651824) (lf 5838675991) (lf 5838675991)) (node (lf 17114325167) (lf 108861583441940) (lf 17114325167) (lf 17114325167)) (lf 15906709733) (lf 3473789)) (node (node (lf 105014032031887) (lf 1157532866306408468) (lf 105014032031887) (lf 105014032031887)) (node (lf 128656686547147) (lf 13287964694) (lf 128656686547147) (lf 128656686547147)) (lf 1153054011597586640) (lf 9371783742546483036184)) (node (node (lf 97318390292621) (lf 1157559255659610148) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 13288914994) (lf 46734814781461) (lf 46734814781461)) (lf 9445872510601273245884) (lf 9150566932148176764958))) (node (node (node (lf 1215997190170869775) (lf 8043735281518988918842) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622809) (lf 666609714020384780) (lf 16711622809) (lf 16711622809)) (lf 6241755165) (lf 3293509)) (node (node (lf 2080612379) (lf 1157554855733985288) (lf 2080612379) (lf 2080612379)) (node (lf 1450145) (lf 108861583671316) (lf 1450145) (lf 1450145)) (lf 136904835670185) (lf 6641530507245635469328)) (node (node (lf 160531650773029) (lf 11141128214) (lf 160531650773029) (lf 160531650773029)) (node (lf 130306960629963) (lf 111063962566678) (lf 130306960629963) (lf 130306960629963)) (lf 1135043461982748852) (lf 9297933718055750565916)) (node (node (lf 97318524510375) (lf 1157540564364312618) (lf 97318524510375) (lf 97318524510375)) (node (lf 134704470319253) (lf 8707809052178392956970) (lf 134704470319253) (lf 134704470319253)) (lf 3318163) (lf 7822230229749414133804)))) (node (node (node (node (lf 1220749) (lf 8855247898978539700270) (lf 1220749) (lf 1220749)) (node (lf 11879686289) (lf 141302815031364) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 1062964968028782642) (lf 8120901719) (lf 8120901719)) (lf 3424537)) (node (node (lf 7674638256168252833928) (lf 9298113888429124780108) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 1098955282677383180) (lf 4094074909) (lf 4094074909)) (lf 17114587351) (lf 3490145)) (node (node (lf 15944730714125) (lf 1157554856002420748) (lf 15944730714125) (lf 15944730714125)) (node (lf 14362935495) (lf 127553683800086) (lf 14362935495) (lf 14362935495)) (lf 132507057873101) (lf 7527109330774125920272)) (node (node (lf 128104447402149) (lf 17248993302) (lf 128104447402149) (lf 128104447402149)) (node (lf 122609439662223) (lf 135255768793110) (lf 122609439662223) (lf 122609439662223)) (lf 9445854497302812229816) (lf 9371927859933582409756))) (node (node (node (lf 13490266249) (lf 9372026949020989390894) (lf 13490266249) (lf 13490266249)) (node (lf 846777897163456660) (lf 141302815146066) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 50033349713947) (lf 135256306401396) (lf 50033349713947) (lf 50033349713947)) (lf 3506473)) (node (node (lf 46732801187861) (lf 9372026966613175435342) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 945833992576712718) (lf 8523341883) (lf 8523341883)) (lf 1810649) (lf 3424633)) (node (node (lf 8117414157133615939724) (lf 1157554856136638478) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8560262142083443769540) (lf 13288914966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1040497) (lf 7526983234382605828120)) (node (node (lf 129205167055019) (lf 1098966830100152346) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432137) (lf 891820489365291044) (lf 14027432137) (lf 14027432137)) (lf 1135045110511911098) (lf 9371783745845017919518))) (node (node (node (lf 112710479126669) (lf 9371783759039157452854) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639541) (lf 74770146312200) (lf 8120639541) (lf 8120639541)) (lf 138003407855819) (lf 3350935)) (node (node (lf 3691241495) (lf 10805583894) (lf 3691241495) (lf 3691241495)) (node (lf 1564861) (lf 1062930883167830036) (lf 1564861) (lf 1564861)) (lf 16443613413) (lf 3383707)) (node (node (lf 1318945) (lf 127554154561556) (lf 1318945) (lf 1318945)) (node (lf 59928551710789) (lf 129749620244502) (lf 59928551710789) (lf 59928551710789)) (lf 2007157) (lf 9371864807339775852568)) (node (node (lf 103915460059277) (lf 141298654036010) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045589) (lf 16510140466) (lf 64327672045589) (lf 64327672045589)) (lf 14093889002893577273406) (lf 9372026940224896368670))) (node (node (node (lf 113810124972175) (lf 9371927876426256826426) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439015923739) (lf 108861046571020) (lf 32439015923739) (lf 32439015923739)) (lf 16980353243) (lf 3539273)) (node (node (lf 6107144219) (lf 1157503178955145228) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 1062930883168059412) (lf 1613893) (lf 1613893)) (lf 1117020815994978472) (lf 7895909104260166680592)) (node (node (lf 11611218085) (lf 17247387670) (lf 11611218085) (lf 11611218085)) (node (lf 8707854109071898132676) (lf 134153707094038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140204444672215) (lf 7822230220953321111580)) (node (node (lf 105015105872015) (lf 141303754342442) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406084) (lf 127556502716466) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3482023) (lf 7600977387255553949740)))) (node (node (node (node (lf 1613973) (lf 8855274920576303972398) (lf 1613973) (lf 1613973)) (node (lf 3959857203) (lf 1157562556342026308) (lf 3959857203) (lf 3959857203)) (node (lf 8120901705) (lf 16510681138) (lf 8120901705) (lf 8120901705)) (lf 3440925)) (node (node (lf 679957) (lf 9298140910026889052236) (lf 679957) (lf 679957)) (node (lf 8389107741) (lf 1108000966449971212) (lf 8389107741) (lf 8389107741)) (lf 17114587295) (lf 3342701)) (node (node (lf 51129237069837) (lf 1157506477624295438) (lf 51129237069837) (lf 51129237069837)) (node (lf 1477229061658451976) (lf 1125984577425457174) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 132507057823917) (lf 9297996761853464100880)) (node (node (lf 128104447385737) (lf 91270270894106) (lf 128104447385737) (lf 128104447385737)) (node (lf 999913480378695822) (lf 945840589646479386) (lf 999913480378695822) (lf 999913480378695822)) (lf 69827377979483) (lf 8043537107742221467678))) (node (node (node (lf 1155085) (lf 9371783757939645825076) (lf 1155085) (lf 1155085)) (node (lf 1098981675319459988) (lf 1157562557281550418) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 104576584816600607743361050) (lf 135255501127754) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244331)) (node (node (lf 117110136316053) (lf 9372026969911710318676) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325111) (lf 8707809036785230168078) (lf 12819325111) (lf 12819325111)) (lf 1777873) (lf 3539321)) (node (node (lf 34636696870935) (lf 141297176461332) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663051) (lf 134151559610390) (lf 1663051) (lf 1663051)) (lf 7583948847) (lf 7527055291976643887128)) (node (node (lf 128655344124075) (lf 1157562553523453978) (lf 128655344124075) (lf 128655344124075)) (node (lf 1728595) (lf 127556637720612) (lf 1728595) (lf 1728595)) (lf 68727732084797) (lf 7896125284738862252062))) (node (node (node (lf 13758734477) (lf 8043681238323460374586) (lf 13758734477) (lf 13758734477)) (node (lf 12416639157) (lf 1125974681820774408) (lf 12416639157) (lf 12416639157)) (lf 9224371956933029675210) (lf 3473729)) (node (node (lf 84628054252200188107210760) (lf 1157503178686709768) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105535) (lf 693635709831168020) (lf 2105535) (lf 2105535)) (lf 16443547813) (lf 6641512492847125954576)) (node (node (lf 270353) (lf 141303754162196) (lf 270353) (lf 270353)) (node (lf 51132458639373) (lf 108864805044246) (lf 51132458639373) (lf 51132458639373)) (lf 1675405039931916340) (lf 6862900449926877265948)) (node (node (lf 6936768500368374268044) (lf 141300398866500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530437) (lf 1062942977795964970) (lf 119311307530437) (lf 119311307530437)) (lf 1056895) (lf 9371864816135868874792))) (node (node (node (lf 113260302041231) (lf 9372080998813587701818) (lf 113260302041231) (lf 113260302041231)) (node (lf 94905178124558541550665754) (lf 1098955282677153804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980353229) (lf 3293515)) (node (node (lf 50031738740763) (lf 725164211797442572) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 945864783331737620) (lf 117111747322053) (lf 117111747322053)) (lf 15906726059) (lf 7526983229984559317008)) (node (node (lf 12148121765) (lf 17248600086) (lf 12148121765) (lf 12148121765)) (node (lf 8707854107422429315212) (lf 1062960569982205974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139654621749430) (lf 9297996768450533867548)) (node (node (lf 3288719401) (lf 17248600114) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 111063962566706) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765) (lf 9150503889449974857772)))) (node (node (node (node (lf 22541666230281) (lf 8855355985369596788782) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140480991253) (lf 17248993478) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 945864786552963140) (lf 14564384969) (lf 14564384969)) (lf 3408159)) (node (node (lf 417819) (lf 9298276018015710412876) (lf 417819) (lf 417819)) (node (lf 16980091067) (lf 108861180788750) (lf 16980091067) (lf 16980091067)) (lf 761937) (lf 3457393)) (node (node (lf 85837127663781805736230924) (lf 1157515273717448718) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128106595147973) (lf 108862657298454) (lf 128106595147973) (lf 128106595147973)) (lf 139104127590605) (lf 8043708236831480463376)) (node (node (lf 8560118009301034107016) (lf 141297579343898) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436448785) (lf 127556637638682) (lf 5436448785) (lf 5436448785)) (lf 1702428837122097210) (lf 7527055295275178770462))) (node (node (node (lf 42334217805837) (lf 9371864822732938641460) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 141304023285882) (lf 135802102669479) (lf 135802102669479)) (lf 138003542139083) (lf 3391789)) (node (node (lf 14295670933) (lf 9298239996915272777818) (lf 14295670933) (lf 14295670933)) (node (lf 12819292335) (lf 91269397397524) (lf 12819292335) (lf 12819292335)) (lf 1712289) (lf 3375485)) (node (node (lf 52231030431771) (lf 765700457271476244) (lf 52231030431771) (lf 52231030431771)) (node (lf 120410416455883) (lf 945849385739436054) (lf 120410416455883) (lf 120410416455883)) (lf 7584194641) (lf 9297969744653746339864)) (node (node (lf 59926403964941) (lf 1157536165915082788) (lf 59926403964941) (lf 59926403964941)) (node (lf 14631469267) (lf 7748542328248197529636) (lf 14631469267) (lf 14631469267)) (lf 139105067245805) (lf 8043708244528061857822))) (node (node (node (lf 25840603766799) (lf 9298077849736501100602) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 1062924286098292744) (lf 12416622761) (lf 12416622761)) (lf 8389369947) (lf 3178821)) (node (node (lf 972878685320454292) (lf 725164211529007112) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105533) (lf 91269397626900) (lf 2105533) (lf 2105533)) (lf 128108474212521) (lf 9371630615761105649680)) (node (node (lf 1319057) (lf 90170758299670) (lf 1319057) (lf 1319057)) (node (lf 114912724082885) (lf 1062957271447273494) (lf 114912724082885) (lf 114912724082885)) (lf 136905641074869) (lf 9371657643955939688476)) (node (node (lf 8707709974640019669132) (lf 141304022745210) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206611) (lf 909835987789103146) (lf 134705007206611) (lf 134705007206611)) (lf 2105599) (lf 7527055302971760164908))) (node (node (node (lf 9346855575561) (lf 9372026963314640552008) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015911211163) (lf 765688905822715916) (lf 105015911211163) (lf 105015911211163)) (lf 6376087631) (lf 3490125)) (node (node (lf 120409073885339) (lf 765700456734605324) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369576645) (lf 1108000966986842132) (lf 15369576645) (lf 15369576645)) (lf 1126029664986939562) (lf 7527046280379342618640)) (node (node (lf 11678318759) (lf 141301337702422) (lf 11678318759) (lf 11678318759)) (node (lf 5302214671) (lf 1098993765584617494) (lf 5302214671) (lf 5302214671)) (lf 13872528070710125068344) (lf 8855355975473992138780)) (node (node (lf 3288670225) (lf 141301337702450) (lf 3288670225) (lf 3288670225)) (node (lf 122609976631495) (lf 134153707094066) (lf 122609976631495) (lf 122609976631495)) (lf 3162383) (lf 9371900847131911159852))))) (node (node (node (node (node (lf 1220745) (lf 9372026947921477763116) (lf 1220745) (lf 1220745)) (node (lf 11879702673) (lf 141304022384690) (lf 11879702673) (lf 11879702673)) (node (lf 1108004270019068102) (lf 1062960569982206002) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3490065)) (node (node (lf 6493974569610265067656) (lf 7896161338824648720460) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004373065261210) (lf 945832893065084940) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14967070935) (lf 3375457)) (node (node (lf 119859250954395) (lf 945844441829752844) (lf 119859250954395) (lf 119859250954395)) (node (lf 118211393167559) (lf 108861986127894) (lf 118211393167559) (lf 118211393167559)) (lf 68726792233005) (lf 6862999522521609830416)) (node (node (lf 10920724719606218129416) (lf 134151224066070) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 122609439695047) (lf 16510681110) (lf 122609439695047) (lf 122609439695047)) (lf 136905641238745) (lf 8855419025868775440412))) (node (node (node (lf 13490069641) (lf 8855392014166615818286) (lf 13490069641) (lf 13490069641)) (node (lf 64324987297813) (lf 135253487525962) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 135253487829066) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 29139004497941) (lf 9371927887421373104206) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091037) (lf 765690005334343694) (lf 16980091037) (lf 16980091037)) (lf 1827025) (lf 3309941)) (node (node (lf 121506572230797) (lf 108862456840206) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107132035269) (lf 93469628776470) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007368015970476) (lf 7526974227183351070744)) (node (node (lf 102816082665643) (lf 127554154610714) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448521) (lf 945846087204618276) (lf 14027448521) (lf 14027448521)) (lf 1144052860663447770) (lf 8043600158137004769310))) (node (node (node (lf 10537279629) (lf 9372026952319524274228) (lf 10537279629) (lf 10537279629)) (node (lf 3825655833) (lf 1157562559563251828) (lf 3825655833) (lf 3825655833)) (lf 122610245066907) (lf 3424565)) (node (node (lf 30238650343447) (lf 9372081032898448162936) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325151) (lf 909808493555531796) (lf 17114325151) (lf 17114325151)) (lf 16443580645) (lf 3506557)) (node (node (lf 122606218076303) (lf 1157536164841340948) (lf 122606218076303) (lf 122606218076303)) (node (lf 128657491853515) (lf 111055640870934) (lf 128657491853515) (lf 128657491853515)) (lf 1153054011597390000) (lf 7822338305145354944536)) (node (node (lf 130304007577771) (lf 141303754293284) (lf 130304007577771) (lf 130304007577771)) (node (lf 64327135158293) (lf 115459861659698) (lf 64327135158293) (lf 64327135158293)) (lf 2089087) (lf 9298140884738121613342))) (node (node (node (lf 1216014782356914191) (lf 8855419042361449857082) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1531963) (lf 693631310174011404) (lf 1531963) (lf 1531963)) (lf 8389369885) (lf 3342661)) (node (node (lf 32437673631771) (lf 1157559253780561928) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105521) (lf 909808493555761172) (lf 2105521) (lf 2105521)) (lf 1117024664621449416) (lf 6862891436130552741904)) (node (node (lf 160532187643941) (lf 93469293232150) (lf 160532187643941) (lf 160532187643941)) (node (lf 121509793849485) (lf 115462009143318) (lf 121509793849485) (lf 121509793849485)) (lf 1135043461982617780) (lf 9371720694350722990108)) (node (node (lf 97318524477583) (lf 141302814818346) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704738771141) (lf 108864805044274) (lf 134704738771141) (lf 134704738771141)) (lf 3350935) (lf 8855247897879028072492)))) (node (node (node (node (lf 1351821) (lf 9371756733043346669614) (lf 1351821) (lf 1351821)) (node (lf 16174686381) (lf 1157554859760517188) (lf 16174686381) (lf 16174686381)) (node (lf 5973401625) (lf 1098993765584617522) (lf 5973401625) (lf 5973401625)) (lf 3490073)) (node (node (lf 188437) (lf 9371900864724097204300) (lf 188437) (lf 188437)) (node (lf 8389107765) (lf 135249325867020) (lf 8389107765) (lf 8389107765)) (lf 14967038111) (lf 3514795)) (node (node (lf 33537051025429) (lf 1157559254048997388) (lf 33537051025429) (lf 33537051025429)) (node (lf 14362984647) (lf 1062934181702746134) (lf 14362984647) (lf 14362984647)) (lf 132507057873069) (lf 7822257235954015617040)) (node (node (lf 128104984289447) (lf 137449758998550) (lf 128104984289447) (lf 128104984289447)) (node (lf 999913480378728646) (lf 135256305729558) (lf 999913480378728646) (lf 999913480378728646)) (lf 9445854497302006923448) (lf 9298239962830412316700))) (node (node (node (lf 110511187435657) (lf 9372080992216517935150) (lf 110511187435657) (lf 110511187435657)) (node (lf 1098981675520925860) (lf 1157554860700041298) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626072694811) (lf 1044950575827533898) (lf 67626072694811) (lf 67626072694811)) (lf 3522857)) (node (node (lf 10537345173) (lf 9372081009808703979598) (lf 10537345173) (lf 10537345173)) (node (lf 4228309023) (lf 127552878690318) (lf 4228309023) (lf 4228309023)) (lf 1810641) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 1157559254183215118) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7969930299079227113608) (lf 115459861659670) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 925743) (lf 8043492068447412797464)) (node (node (lf 102266259734699) (lf 1157559254988521498) (lf 102266259734699) (lf 102266259734699)) (node (lf 16174948557) (lf 7748515306650433257508) (lf 16174948557) (lf 16174948557)) (lf 1144052309766652090) (lf 8043681222930297585694))) (node (node (node (lf 112711552868493) (lf 7822338321638029361206) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825541145) (lf 108860778135560) (lf 3825541145) (lf 3825541145)) (lf 120410684874907) (lf 3375425)) (node (node (lf 47832447049751) (lf 88521021857818) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564857) (lf 1098959680723664916) (lf 1564857) (lf 1564857)) (lf 15906676933) (lf 3539327)) (node (node (lf 270367) (lf 141302814638100) (lf 270367) (lf 270367)) (node (lf 42336231399437) (lf 134148203626518) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867093) (lf 9372026936926361485336)) (node (node (lf 130304812884139) (lf 11140481057) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135043605) (lf 108863060066346) (lf 64327135043605) (lf 64327135043605)) (lf 1153061709118423230) (lf 9372080983420424912926))) (node (node (node (lf 113811198713999) (lf 9298239979323086733370) (lf 113811198713999) (lf 113811198713999)) (node (lf 67623924949035) (lf 945832893064855564) (lf 67623924949035) (lf 67623924949035)) (lf 14832804045) (lf 3162443)) (node (node (lf 50031738724379) (lf 1157506477490077708) (lf 50031738724379) (lf 50031738724379)) (node (lf 178125984563269) (lf 1098959680723894292) (lf 178125984563269) (lf 178125984563269)) (lf 1117024664621220008) (lf 9371648630159615164432)) (node (node (lf 125905692598437) (lf 107762944606230) (lf 125905692598437) (lf 125905692598437)) (node (lf 8117504253868195217548) (lf 137452242026518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140204444672183) (lf 8855247889082935050268)) (node (node (lf 855780697969082534) (lf 1157562554597195818) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8117540287063797563540) (lf 1062957271447273522) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3514795) (lf 7822338316140471222316)))) (node (node (node (node (lf 1613989) (lf 9297996778346138517550) (lf 1613989) (lf 1613989)) (node (lf 1378133375436881971) (lf 111063963279434) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973286937) (lf 1099008059235991602) (lf 5973286937) (lf 5973286937)) (lf 3473693)) (node (node (lf 221207) (lf 9150666036628746534988) (lf 221207) (lf 221207)) (node (lf 12685107381) (lf 666610811652964366) (lf 12685107381) (lf 12685107381)) (lf 778333) (lf 3285391)) (node (node (lf 85837127537679366701088780) (lf 88520215674894) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101460473106039078920) (lf 91270471254038) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 139104396091597) (lf 9371783738148436525072)) (node (node (lf 6789194545579406164104) (lf 765700457674129434) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465225) (lf 127553683996698) (lf 5436465225) (lf 5436465225)) (lf 69827377979451) (lf 6862963501421172195358))) (node (node (node (lf 24740957921293) (lf 7822338320538517733428) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424645268) (lf 141303083761772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439179) (lf 1062977069502005330) (lf 121510733439179) (lf 121510733439179)) (lf 3260715)) (node (node (lf 12147990677) (lf 9372081013107238862932) (lf 12147990677) (lf 12147990677)) (node (lf 12819325103) (lf 1108000966584188942) (lf 12819325103) (lf 12819325103)) (lf 2105561) (lf 3187075)) (node (node (lf 52228882915351) (lf 725164212334313492) (lf 52228882915351) (lf 52228882915351)) (node (lf 181424653697099) (lf 16510140438) (lf 181424653697099) (lf 181424653697099)) (lf 1040463) (lf 7600842268271616311320)) (node (node (lf 1417261) (lf 1157518573728776228) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 1062958374717325348) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672658288700) (lf 8043699237328807100446))) (node (node (node (lf 112711552966797) (lf 9371846811632964010042) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 765686706799460360) (lf 12416639145) (lf 12416639145)) (lf 8191345281055680184474) (lf 3506497)) (node (node (lf 84628054252200188107194376) (lf 1157506477221642248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548473) (lf 7748326146669990330388) (lf 1548473) (lf 1548473)) (lf 15369543845) (lf 6862873421732043227152)) (node (node (lf 1319071) (lf 1157562553120800788) (lf 1319071) (lf 1319071)) (node (lf 59928551661581) (lf 909834881834975254) (lf 59928551661581) (lf 59928551661581)) (lf 1675407238955171892) (lf 7526983236581629083676)) (node (node (lf 8707709976289488486564) (lf 17248878758) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134704738771155) (lf 135251339132970) (lf 134704738771155) (lf 134704738771155)) (lf 1056893) (lf 9298239969427482083368))) (node (node (node (lf 113261375783055) (lf 9371864833728054919240) (lf 113261375783055) (lf 113261375783055)) (node (lf 103916399583387) (lf 135249325637644) (lf 103916399583387) (lf 103916399583387)) (lf 14832738461) (lf 3342667)) (node (node (lf 6107389979) (lf 738678858970333196) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 1098987170662613012) (lf 125907840344261) (lf 125907840344261)) (lf 16846250187) (lf 8043492064049366286352)) (node (node (lf 125906229502117) (lf 111061479538710) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898083468) (lf 135253486813206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136356019486902) (lf 9371783744745506291740)) (node (node (lf 3288719377) (lf 111061479538738) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834291348) (lf 115462009143346) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301) (lf 9298077842039919706156)))) (node (node (node (node (lf 40133852274697) (lf 9298077843139431333934) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 1157540566511796298) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885015) (lf 135253219377220) (lf 16711885015) (lf 16711885015)) (lf 3440927)) (node (node (lf 679963) (lf 9372062994310682837068) (lf 679963) (lf 679963)) (node (lf 12685058221) (lf 945833992576483342) (lf 12685058221) (lf 12685058221)) (lf 729169) (lf 3482023)) (node (node (lf 86322065875085) (lf 91270270795790) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514274869385) (lf 945846087204503574) (lf 110514274869385) (lf 110514274869385)) (lf 130307497500845) (lf 9371900831738748370960)) (node (node (lf 1400875) (lf 882794047985975322) (lf 1400875) (lf 1400875)) (node (lf 7583965257) (lf 135253219033114) (lf 7583965257) (lf 7583965257)) (lf 140204713140459) (lf 7600842271570151194654))) (node (node (node (lf 1206988891270283277) (lf 7822347327737772490804) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 135802505322663) (lf 1157559260491448428) (lf 135802505322663) (lf 135802505322663)) (lf 121510733373595) (lf 3506477)) (node (node (lf 954862087519273109) (lf 9372026973210245202010) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292319) (lf 765693303332192276) (lf 12819292319) (lf 12819292319)) (lf 9445732885817342951584) (lf 3391869)) (node (node (lf 52228882882575) (lf 1157518572655034388) (lf 52228882882575) (lf 52228882882575)) (node (lf 129206509478091) (lf 1098971775351734294) (lf 129206509478091) (lf 129206509478091)) (lf 13577380161132188794928) (lf 7527091320773662916632)) (node (node (lf 59926403915789) (lf 1157540563961659428) (lf 59926403915789) (lf 59926403915789)) (node (lf 14631485651) (lf 8707809048879858073636) (lf 14631485651) (lf 14631485651)) (lf 9445872513900345131196) (lf 8043735266125826129950))) (node (node (node (lf 43432789811215) (lf 9371864826031473524794) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 135249057431560) (lf 16711622837) (lf 16711622837)) (lf 6241869853) (lf 3195205)) (node (node (lf 972878685320454280) (lf 1157532865501102088) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515697) (lf 945847191145693204) (lf 1515697) (lf 1515697)) (lf 136905372803273) (lf 5829873768000938803216)) (node (node (lf 1351717) (lf 141298250317846) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 1098986069003108374) (lf 114912724082829) (lf 114912724082829)) (lf 139104664461493) (lf 6346436651858344083484)) (node (node (lf 8707709976289488437388) (lf 93469293297706) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785941) (lf 135253219164202) (lf 121510330785941) (lf 121510330785941)) (lf 2105597) (lf 8855220876281263800364))) (node (node (node (lf 44531361882121) (lf 9372081006510169096264) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001528610971) (lf 891806194103304204) (lf 138001528610971) (lf 138001528610971)) (lf 8523604059) (lf 3391829)) (node (node (lf 120409073901723) (lf 1157518572118163468) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377247941) (lf 738675003700232214) (lf 125908377247941) (lf 125908377247941)) (lf 1941613) (lf 7600833256674315042832)) (node (node (lf 12215189671) (lf 15570575382) (lf 12215189671) (lf 12215189671)) (node (lf 6375989263) (lf 135254023749654) (lf 6375989263) (lf 6375989263)) (lf 1693423836756377656) (lf 9298077833243826683932)) (node (node (lf 7583703081) (lf 17248878642) (lf 7583703081) (lf 7583703081)) (node (lf 135804116164807) (lf 16510402610) (lf 135804116164807) (lf 135804116164807)) (lf 3211535) (lf 8855419034664868462636))))) (node (node (node (node (node (lf 1351817) (lf 9298276000423524368428) (lf 1351817) (lf 1351817)) (node (lf 16174686383) (lf 141300533329988) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568621101254) (lf 135253486813234) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3522833)) (node (node (lf 7674638256168252850316) (lf 8855392030659290234956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9224227824150619963546) (lf 127552744472588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14967070927) (lf 3408225)) (node (node (lf 119859250970779) (lf 1157540562351046668) (lf 119859250970779) (lf 119859250970779)) (node (lf 117661570236615) (lf 909811792090447894) (lf 117661570236615) (lf 117661570236615)) (lf 1639371844329504812) (lf 7527082309176361648144)) (node (node (lf 97318121824421) (lf 141303619682326) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813078204559) (lf 137454523727894) (lf 113813078204559) (lf 113813078204559)) (lf 136905641238713) (lf 9150566931048665137180))) (node (node (node (lf 11342651529) (lf 9371900848231422787630) (lf 11342651529) (lf 11342651529)) (node (lf 93091568025198314593222676) (lf 141303754604618) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 67626206978123) (lf 16510681286) (lf 67626206978123) (lf 67626206978123)) (lf 3326245)) (node (node (lf 46731190542357) (lf 9150666037728258162766) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 891806194237521934) (lf 4228341815) (lf 4228341815)) (lf 2105567) (lf 3252619)) (node (node (lf 121508719730837) (lf 1157540562485264398) (lf 121508719730837) (lf 121508719730837)) (node (lf 128107668906181) (lf 11140481046) (lf 128107668906181) (lf 128107668906181)) (lf 9298226494919463764140) (lf 8043483061248158040088)) (node (node (lf 129204361732267) (lf 141302814687258) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948559) (lf 1062939679261081636) (lf 16174948559) (lf 16174948559)) (lf 1144052860663447738) (lf 8043618172535514284062))) (node (node (node (lf 11611021453) (lf 9372080995515052818484) (lf 11611021453) (lf 11611021453)) (node (lf 3825639465) (lf 137455463571578) (lf 3825639465) (lf 3825639465)) (lf 138003676356811) (lf 3424567)) (node (node (lf 47830836387863) (lf 141296371245064) (lf 47830836387863) (lf 47830836387863)) (node (lf 516153) (lf 945837291111366676) (lf 516153) (lf 516153)) (lf 15638241477) (lf 3539325)) (node (node (lf 999903581619609754) (lf 945844442366623764) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 128657491869899) (lf 115454224252950) (lf 128657491869899) (lf 128657491869899)) (lf 1153054011328954544) (lf 8855355973274968883224)) (node (node (lf 95119232770189) (lf 1157562554194542628) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327403610181) (lf 129753513033778) (lf 64327403610181) (lf 64327403610181)) (lf 8523833439) (lf 9371927861033094037534))) (node (node (node (lf 1216014783430656015) (lf 9150566947541339553850) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 34638576050203) (lf 76969169567756) (lf 34638576050203) (lf 34638576050203)) (lf 14832853205) (lf 3457353)) (node (node (lf 50029859676187) (lf 141303754063880) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105505) (lf 945837291111596052) (lf 2105505) (lf 2105505)) (lf 1117024664621449384) (lf 7600761199080276983824)) (node (node (lf 160532187676709) (lf 141298653020182) (lf 160532187676709) (lf 160532187676709)) (node (lf 130305886871693) (lf 15570878486) (lf 130305886871693) (lf 130305886871693)) (lf 1117027413064843444) (lf 7600842270470639566876)) (node (node (lf 105015105904807) (lf 1157554858015686698) (lf 105015105904807) (lf 105015105904807)) (node (lf 134705007206597) (lf 909834881834975282) (lf 134705007206597) (lf 134705007206597)) (lf 3416479) (lf 7527109346167288709164)))) (node (node (node (node (lf 1613965) (lf 7600878309163263246382) (lf 1613965) (lf 1613965)) (node (lf 11879653521) (lf 1157559257807093828) (lf 11879653521) (lf 11879653521)) (node (lf 8120901717) (lf 135254023749682) (lf 8120901717) (lf 8120901717)) (lf 3375389)) (node (node (lf 221205) (lf 9298122895628379537484) (lf 221205) (lf 221205)) (node (lf 4094009373) (lf 135253218918412) (lf 4094009373) (lf 4094009373)) (lf 17114587343) (lf 3539297)) (node (node (lf 51129237069845) (lf 141303754096652) (lf 51129237069845) (lf 51129237069845)) (node (lf 1646665) (lf 1098962979258581014) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 8043618164838932889616)) (node (node (lf 128105521160359) (lf 141304022384662) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191291231262545068174) (lf 137455463251990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445854496202495295672) (lf 9372026939125384740892))) (node (node (node (lf 110512261177481) (lf 7600896326860307644468) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675520925844) (lf 1157559258746617938) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 67626072629275) (lf 8707809069770579001418) (lf 67626072629275) (lf 67626072629275)) (lf 3162411)) (node (node (lf 12147957909) (lf 9298140914424935563348) (lf 12147957909) (lf 12147957909)) (node (lf 4228243487) (lf 1062927584633176078) (lf 4228243487) (lf 4228243487)) (lf 2105565) (lf 3473785)) (node (node (lf 1302559) (lf 141303754113038) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769480) (lf 15570616342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523751503) (lf 6641602569237720039448)) (node (node (lf 128654538801323) (lf 141303754211354) (lf 128654538801323) (lf 128654538801323)) (node (lf 14027432081) (lf 909835987386449956) (lf 14027432081) (lf 14027432081)) (lf 2072701) (lf 7600977379558972555294))) (node (node (node (lf 11611119757) (lf 9298077847537477845046) (lf 11611119757) (lf 11611119757)) (node (lf 8120639529) (lf 945830694041600008) (lf 8120639529) (lf 8120639529)) (lf 138003407855771) (lf 3408193)) (node (node (lf 13745439023113) (lf 17248878625) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564849) (lf 135249862508564) (lf 1564849) (lf 1564849)) (lf 15906676901) (lf 5756068777307456864272)) (node (node (lf 270365) (lf 1157554856539291668) (lf 270365) (lf 270365)) (node (lf 59928551710733) (lf 16509190166) (lf 59928551710733) (lf 59928551710733)) (lf 68727597867061) (lf 9372080980121890029592)) (node (node (lf 130303739125901) (lf 11141390386) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 945849385739501610) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153061708849987774) (lf 8043618178033072422952))) (node (node (node (lf 113811198828687) (lf 9372026955618059157562) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924949019) (lf 127552744243212) (lf 67623924949019) (lf 67623924949019)) (lf 16980353237) (lf 3195211)) (node (node (lf 3959676955) (lf 88520081457164) (lf 3959676955) (lf 3959676955)) (node (lf 178126521434181) (lf 135249862737940) (lf 178126521434181) (lf 178126521434181)) (lf 16846266603) (lf 6346391609265000529936)) (node (node (lf 12148088997) (lf 141300398063638) (lf 12148088997) (lf 12148088997)) (node (lf 8707800064226900869260) (lf 945866977925742614) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905775308983) (lf 7527109337371195686940)) (node (node (lf 855780697969082510) (lf 107762944606258) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 9003002018649834406036) (lf 135253084110898) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567) (lf 8043699245025388494892)))) (node (node (node (node (lf 882795696851353736) (lf 9371783754641110941742) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 1482805) (lf 17248878790) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 135255768793138) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 417815) (lf 9298239989218691383372) (lf 417815) (lf 417815)) (node (lf 12685107373) (lf 666610813532012558) (lf 12685107373) (lf 12685107373)) (lf 778329) (lf 3408241)) (node (node (lf 85837127663781805736280084) (lf 141296773808142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912455614661) (lf 90163309215766) (lf 114912455614661) (lf 114912455614661)) (lf 139104396091565) (lf 9298077826646756917264)) (node (node (lf 8560118009301034123428) (lf 1157518573057687578) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448841) (lf 135250265391130) (lf 5436448841) (lf 5436448841)) (lf 68727731871803) (lf 7527046288075924013086))) (node (node (node (lf 42333143965709) (lf 8855355988668131672116) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 141303620632692) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1108015264798965842) (lf 138003542139091) (lf 138003542139091)) (lf 3309867)) (node (node (lf 14295474325) (lf 9372026971011221946454) (lf 14295474325) (lf 14295474325)) (node (lf 12819325087) (lf 693635708220522516) (lf 12819325087) (lf 12819325087)) (lf 1777825) (lf 3219847)) (node (node (lf 34636696870927) (lf 738678859507204116) (lf 34636696870927) (lf 34636696870927)) (node (lf 181425459003467) (lf 93461844148246) (lf 181425459003467) (lf 181425459003467)) (lf 1040431) (lf 7527082313574408159256)) (node (node (lf 24741897609229) (lf 882795697723179044) (lf 24741897609229) (lf 24741897609229)) (node (lf 119861130461395) (lf 1098987171736354852) (lf 119861130461395) (lf 119861130461395)) (lf 114852675792889672121417788) (lf 8855355976573503766558))) (node (node (node (lf 918828892453732493) (lf 8043699252721969889338) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 108860778364936) (lf 12416639129) (lf 12416639129)) (lf 9224371956933029675162) (lf 3522881)) (node (node (lf 828750302635262088) (lf 88519813021704) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1548465) (lf 738671706104954900) (lf 1548465) (lf 1548465)) (lf 9003074085041038983332) (lf 7526956208386795044880)) (node (node (lf 1319069) (lf 88521021014038) (lf 1319069) (lf 1319069)) (node (lf 100344827939109294114947084) (lf 945863679390810134) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104933028053) (lf 7600770212876601507868)) (node (node (lf 8707655931444491223180) (lf 141303620092020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 891820489767944234) (lf 119311307530389) (lf 119311307530389)) (lf 1056889) (lf 9372026945722454507560))) (node (node (node (lf 113261375897743) (lf 8043735289215570313288) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001394393259) (lf 1125976880844029964) (lf 138001394393259) (lf 138001394393259)) (lf 16980353181) (lf 3391821)) (node (node (lf 102815008792731) (lf 1157515273583230988) (lf 102815008792731) (lf 102815008792731)) (node (lf 13758963909) (lf 135253218983956) (lf 13758963909) (lf 13758963909)) (lf 16846250155) (lf 6420241635954756255760)) (node (node (lf 1026919682631073957) (lf 141300800765974) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1695823) (lf 127557442355222) (lf 1695823) (lf 1695823)) (lf 139654554370230) (lf 7822338307344378200092)) (node (node (lf 3288702993) (lf 141300800766002) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748167) (lf 15570878514) (lf 119311441748167) (lf 119311441748167)) (lf 3293453) (lf 9371864818334892130348)))) (node (node (node (node (lf 40134926016521) (lf 9371864819434403758126) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 141302815080522) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 7748542345840383574084) (lf 14564368585) (lf 14564368585)) (lf 3522847)) (node (node (lf 679987) (lf 9372081008709192351820) (lf 679987) (lf 679987)) (node (lf 16980091061) (lf 1098956382188781582) (lf 16980091061) (lf 16980091061)) (lf 106390194915959185433296928) (lf 3506545)) (node (node (lf 103914386186389) (lf 141298385403918) (lf 103914386186389) (lf 103914386186389)) (node (lf 128107132035271) (lf 127554354970646) (lf 128107132035271) (lf 128107132035271)) (lf 139104127393965) (lf 9372026932528314974224)) (node (node (lf 163830319906859) (lf 909815645750247450) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436416017) (lf 91270471368740) (lf 5436416017) (lf 5436416017)) (lf 140204713140411) (lf 8043564129339985739806))) (node (node (node (lf 1207006483456327693) (lf 9371873829932193398836) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 104465954168998) (lf 141303754883180) (lf 104465954168998) (lf 104465954168998)) (lf 138003542139035) (lf 3162419)) (node (node (lf 2080579607) (lf 9298276037806919712880) (lf 2080579607) (lf 2080579607)) (node (lf 17114325175) (lf 81367216078868) (lf 17114325175) (lf 17114325175)) (lf 1925349) (lf 3416479)) (node (node (lf 86441664369572614550798358) (lf 88520618557460) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 129207314784459) (lf 135251339067414) (lf 129207314784459) (lf 129207314784459)) (lf 132507057856721) (lf 8043618169236979400728)) (node (node (lf 90673421238059478307651596) (lf 141302814769188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 93469628842026) (lf 1744981) (lf 1744981)) (lf 9445872513900345000124) (lf 8043744273325080887326))) (node (node (node (lf 43433863553039) (lf 8043708259921224646714) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 135253218885640) (lf 12416524441) (lf 12416524441)) (lf 6241820701) (lf 3227973)) (node (node (lf 7969822190145161560200) (lf 1157540562082611208) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515681) (lf 765693303869227028) (lf 1515681) (lf 1515681)) (lf 136905372803241) (lf 6346382602065745772560)) (node (node (lf 29140078370853) (lf 11140341782) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849541) (lf 135253084110870) (lf 121509793849541) (lf 121509793849541)) (lf 139104664330421) (lf 7527046286976412385308)) (node (node (lf 1433647) (lf 141298653085738) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 7748542331546732412970) (lf 134704470319301) (lf 134704470319301)) (lf 2105593) (lf 9297942734051098345516))) (node (node (node (lf 82209907429036952849072140) (lf 8043708269816829296716) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001260044443) (lf 7748398199865981878284) (lf 138001260044443) (lf 138001260044443)) (lf 6376087583) (lf 3424597)) (node (node (lf 102265185861787) (lf 88520081686540) (lf 102265185861787) (lf 102265185861787)) (node (lf 14295867589) (lf 91269800083478) (lf 14295867589) (lf 14295867589)) (lf 68727060930637) (lf 9371720687753653223440)) (node (node (lf 12215238823) (lf 17248878614) (lf 12215238823) (lf 12215238823)) (node (lf 114912858300615) (lf 1126015363751493654) (lf 114912858300615) (lf 114912858300615)) (lf 13872528070710125068344) (lf 9371864809538799108124)) (node (node (lf 7583703057) (lf 141303082745906) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 137452242026546) (lf 135804653068487) (lf 135804653068487)) (lf 3375377) (lf 9298140892434703007788))))) (node (node (node (node (node (lf 1613961) (lf 9372080991117006307372) (lf 1613961) (lf 1613961)) (node (lf 11879686313) (lf 1157540566109143108) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951430) (lf 127557442355250) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408153)) (node (node (lf 7674638256168252850312) (lf 9150539935839179931724) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 1062926485121548300) (lf 4094124061) (lf 4094124061)) (lf 14967038159) (lf 3440993)) (node (node (lf 1286173) (lf 141302814572556) (lf 1286173) (lf 1286173)) (node (lf 13826064583) (lf 945840589646282774) (lf 13826064583) (lf 13826064583)) (lf 1639378441399271468) (lf 7822230214356251344912)) (node (node (lf 101716168335525) (lf 16510099478) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439694991) (lf 1099008059235991574) (lf 122609439694991) (lf 122609439694991)) (lf 9445854497302812360920) (lf 9298140883638609985564))) (node (node (node (lf 13490135177) (lf 9298239972726016966702) (lf 13490135177) (lf 13490135177)) (node (lf 134702322458773) (lf 1157562556744679498) (lf 134702322458773) (lf 134702322458773)) (node (lf 67626072694859) (lf 135255769530476) (lf 67626072694859) (lf 67626072694859)) (lf 3424553)) (node (node (lf 46732801155093) (lf 9298239990318203011150) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 108861181018126) (lf 4228341807) (lf 4228341807)) (lf 1826977) (lf 3408249)) (node (node (lf 8117414157133615939732) (lf 141302814588942) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128106595131529) (lf 107763280150550) (lf 128106595131529) (lf 128106595131529)) (lf 9298240007367613317292) (lf 9297861658262689251352)) (node (node (lf 129205167038635) (lf 1157554856941944858) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448465) (lf 135250936479780) (lf 14027448465) (lf 14027448465)) (lf 1144052860663316666) (lf 9297996769550045495326))) (node (node (node (lf 13758505101) (lf 8043618185729653817398) (lf 13758505101) (lf 13758505101)) (node (lf 3825639449) (lf 141304023400570) (lf 3825639449) (lf 3825639449)) (lf 122610245001371) (lf 3359035)) (node (node (lf 47832447000599) (lf 88520082333708) (lf 47832447000599) (lf 47832447000599)) (node (lf 96718788214909369626001440) (lf 127553281114132) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15638241445) (lf 3359103)) (node (node (lf 999903581619609742) (lf 1157540562887917588) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1679437) (lf 15569666070) (lf 1679437) (lf 1679437)) (lf 9445818463007429755056) (lf 9298077831044803428376)) (node (node (lf 130303739125925) (lf 93469629751338) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327672045637) (lf 134151559610418) (lf 64327672045637) (lf 64327672045637)) (lf 8523833407) (lf 9298239963929923944478))) (node (node (node (lf 96217938927759) (lf 9298140900131284402234) (lf 96217938927759) (lf 96217938927759)) (node (lf 67624193450011) (lf 882782497342144524) (lf 67624193450011) (lf 67624193450011)) (lf 14832853197) (lf 3490121)) (node (node (lf 3959660571) (lf 1157562552315494408) (lf 3959660571) (lf 3959660571)) (node (lf 9445588753034933305504) (lf 127553281343508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1080992018976014504) (lf 7822122127965194256400)) (node (node (lf 99517413531813) (lf 10804936726) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960629957) (lf 129755660517398) (lf 130306960629957) (lf 130306960629957)) (lf 1135041811574325428) (lf 7527082315773431414812)) (node (node (lf 96218744414351) (lf 1157559256062263338) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 945863679390810162) (lf 134704470204565) (lf 134704470204565)) (lf 3449251) (lf 8043618180232095678508)))) (node (node (node (node (lf 1351829) (lf 8043618181331607306286) (lf 1351829) (lf 1351829)) (node (lf 16174686377) (lf 141303754555460) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 1126015363751493682) (lf 5973385241) (lf 5973385241)) (lf 3391773)) (node (node (lf 417813) (lf 8855419052257054507084) (lf 417813) (lf 417813)) (node (lf 8389107757) (lf 8707809035685718540300) (lf 8389107757) (lf 8389107757)) (lf 14966972575) (lf 3244397)) (node (node (lf 33537051025421) (lf 1157562552583929868) (lf 33537051025421) (lf 33537051025421)) (node (lf 1477229061658452036) (lf 135250265194518) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 139104396091621) (lf 8855274904083629555728)) (node (node (lf 128104447402121) (lf 738678859909857306) (lf 128104447402121) (lf 128104447402121)) (node (lf 999913480378728590) (lf 108861986324506) (lf 999913480378728590) (lf 999913480378728590)) (lf 2056315) (lf 9372080982320913285148))) (node (node (node (lf 110512261243017) (lf 8043618184630142189620) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098979476296204436) (lf 141303754670162) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825608357357961242) (lf 1108000970610720842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195179)) (node (node (lf 14295441557) (lf 9371927890719907987540) (lf 14295441557) (lf 14295441557)) (node (lf 8523341855) (lf 135249460084750) (lf 8523341855) (lf 8523341855)) (lf 1810593) (lf 3506553)) (node (node (lf 17044242358287) (lf 88520618328084) (lf 17044242358287) (lf 17044242358287)) (node (lf 8560262142083443753096) (lf 129753513033750) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8523751471) (lf 7527046284777389129752)) (node (node (lf 128655344107691) (lf 1125988427864424474) (lf 128655344107691) (lf 128655344107691)) (node (lf 16174948553) (lf 945864784405479460) (lf 16174948553) (lf 16174948553)) (lf 68727732084845) (lf 7822338308443889827870))) (node (node (node (lf 13758603405) (lf 9372080996614564446262) (lf 13758603405) (lf 13758603405)) (node (lf 8120639513) (lf 1098953083653898248) (lf 8120639513) (lf 8120639513)) (lf 138003407790235) (lf 3440961)) (node (node (lf 84628054252200188107210772) (lf 1157502079175065608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564833) (lf 1125981278890541076) (lf 1564833) (lf 1564833)) (lf 16443547845) (lf 5829855753602429288464)) (node (node (lf 270361) (lf 1157559254585868308) (lf 270361) (lf 270361)) (node (lf 44535388872717) (lf 137447141163030) (lf 44535388872717) (lf 44535388872717)) (lf 66528305913909) (lf 6346391615862070296604)) (node (node (lf 130303739076749) (lf 11141128242) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400518164) (lf 127554757738538) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105473) (lf 9371783751342576058408))) (node (node (node (lf 95668115996815) (lf 9372062984415078187066) (lf 95668115996815) (lf 95668115996815)) (node (lf 67623924883483) (lf 1062926485121318924) (lf 67623924883483) (lf 67623924883483)) (lf 14832803997) (lf 3244363)) (node (node (lf 6107160603) (lf 141296639590412) (lf 6107160603) (lf 6107160603)) (node (lf 178126521466949) (lf 1125981278890770452) (lf 178126521466949) (lf 178126521466949)) (lf 15906726091) (lf 6862900443329807499280)) (node (node (lf 15369314469) (lf 13288874006) (lf 15369314469) (lf 15369314469)) (node (lf 8707854109071898132620) (lf 127556905418774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139654621749462) (lf 8043618171436002656284)) (node (node (lf 855780697969049742) (lf 141300398063666) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9002984002601856041108) (lf 1126007667169984562) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3383707) (lf 8855355984270085161004)))) (node (node (node (node (lf 1122313) (lf 8043699246124900122670) (lf 1122313) (lf 1122313)) (node (lf 64325524299827) (lf 141303620354164) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564384981) (lf 135256305729586) (lf 14564384981) (lf 14564384981)) (lf 3359007)) (node (node (lf 679959) (lf 9372026965513663807564) (lf 679959) (lf 679959)) (node (lf 12685107357) (lf 78068681195534) (lf 12685107357) (lf 12685107357)) (lf 778321) (lf 3441009)) (node (node (lf 85837127663781805736280076) (lf 725164211931660302) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119310502125765) (lf 882795691481792534) (lf 119310502125765) (lf 119310502125765)) (lf 132507057627309) (lf 9371864802941729341456)) (node (node (lf 8560118009301034123400) (lf 88521021210650) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965261) (lf 945864783734390810) (lf 7583965261) (lf 7583965261)) (lf 69827243499579) (lf 8043555122140730982430))) (node (node (node (lf 42334217707533) (lf 9298077846437966217268) (lf 42334217707533) (lf 42334217707533)) (node (lf 1396149973103861782) (lf 17248993512) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 121510733439131) (lf 3326251)) (node (node (lf 117110136348821) (lf 9372081014206750490710) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325179) (lf 738671705165316116) (lf 17114325179) (lf 17114325179)) (lf 2105553) (lf 3309947)) (node (node (lf 52228882915343) (lf 1157515274120101908) (lf 52228882915343) (lf 52228882915343)) (node (lf 181425459019851) (lf 108863060000790) (lf 181425459019851) (lf 181425459019851)) (lf 647215) (lf 7822230218754297856024)) (node (node (lf 59926403964965) (lf 1157532867380150308) (lf 59926403964965) (lf 59926403964965)) (node (lf 14363033811) (lf 135253219115044) (lf 14363033811) (lf 14363033811)) (lf 114852675792886373586534460) (lf 9298077834343338311710))) (node (node (node (lf 1171471) (lf 8855355991966666555450) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 945830694041829384) (lf 16711622839) (lf 16711622839)) (lf 9224371956933029609626) (lf 3547567)) (node (node (lf 972865490711117960) (lf 141296371154952) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1548449) (lf 891802896105242644) (lf 1548449) (lf 1548449)) (lf 136904835899561) (lf 7822104113566684741648)) (node (node (lf 1319065) (lf 141297579147286) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114897932) (lf 127556502716438) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104933028021) (lf 8043492070646436053020)) (node (node (lf 8707709976289488486540) (lf 17248993446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330785989) (lf 7748515309948968140842) (lf 121510330785989) (lf 121510330785989)) (lf 1056881) (lf 9372080988917983051816))) (node (node (node (lf 1187857) (lf 9298239987019668127816) (lf 1187857) (lf 1187857)) (node (lf 138001394393243) (lf 7748371178268217606156) (lf 138001394393243) (lf 138001394393243)) (lf 6376087639) (lf 3457357)) (node (node (lf 120407194837147) (lf 91270270779404) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295834821) (lf 7748542319452104507412) (lf 14295834821) (lf 14295834821)) (lf 15772246187) (lf 6862963493724590800912)) (node (node (lf 100617059377319) (lf 115459526115350) (lf 100617059377319) (lf 100617059377319)) (node (lf 52232104534031) (lf 1062964968028782614) (lf 52232104534031) (lf 52232104534031)) (lf 2039929) (lf 8043699236229295472668)) (node (node (lf 7583703085) (lf 115459526115378) (lf 7583703085) (lf 7583703085)) (node (lf 135804250415303) (lf 129755660517426) (lf 135804250415303) (lf 135804250415303)) (lf 3326221) (lf 8043708252224643252268)))) (node (node (node (node (lf 40134926082057) (lf 7822347324439237607470) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864357) (lf 1157554860163170378) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711885001) (lf 1107996572161491012) (lf 16711885001) (lf 16711885001)) (lf 3178789)) (node (node (lf 1220629) (lf 8855392031758801862734) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 1125977980355657742) (lf 12684992669) (lf 12684992669)) (lf 1827037) (lf 3539313)) (node (node (lf 121506572230805) (lf 88520215904270) (lf 121506572230805) (lf 121506572230805)) (node (lf 128107668906183) (lf 1062939679260966934) (lf 128107668906183) (lf 128107668906183)) (lf 9298240007368016167116) (lf 9372080975723843518480)) (node (node (lf 163831125213227) (lf 945844442769276954) (lf 163831125213227) (lf 163831125213227)) (node (lf 7583965201) (lf 7748398213060121411620) (lf 7583965201) (lf 7583965201)) (lf 139105067163867) (lf 8043591150937750011934))) (node (node (node (lf 1207006484530069517) (lf 8855392017465150701620) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 135252682408119) (lf 1157562559026380908) (lf 135252682408119) (lf 135252682408119)) (lf 122610245066955) (lf 3227955)) (node (node (lf 3691192343) (lf 9372063014101892137072) (lf 3691192343) (lf 3691192343)) (node (lf 12819226783) (lf 882786895388655636) (lf 12819226783) (lf 12819226783)) (lf 1917156) (lf 3441021)) (node (node (lf 86441664369572614550798350) (lf 141297176690708) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119860593524939) (lf 107756703334422) (lf 119860593524939) (lf 119860593524939)) (lf 132506789224625) (lf 9297996766251510611992)) (node (node (lf 90673421238059478307602444) (lf 1157554857613033508) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327135158341) (lf 107763280150578) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513899808129212) (lf 8855419026968287068190))) (node (node (node (lf 43433863667727) (lf 8855364999165921312826) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 7748542312855034740744) (lf 16711622825) (lf 16711622825)) (lf 8389369933) (lf 3260741)) (node (node (lf 1269787) (lf 141302814539784) (lf 1269787) (lf 1269787)) (node (lf 2105529) (lf 882786895388885012) (lf 2105529) (lf 2105529)) (lf 132506789159081) (lf 6420169578360718196752)) (node (node (lf 1315079681447624741) (lf 11141390358) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130305886871749) (lf 1126007667169984534) (lf 130305886871749) (lf 130305886871749)) (lf 1135043461982748884) (lf 8855211860285916020764)) (node (node (lf 3154468879) (lf 1157532867782803498) (lf 3154468879) (lf 3154468879)) (node (lf 117112149942421) (lf 8707773023381373927466) (lf 117112149942421) (lf 117112149942421)) (lf 2105585) (lf 7527082324569524437036))) (node (node (node (lf 82209907429036952849072136) (lf 8855365009061525962828) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 855787295844155546) (lf 108861046800396) (lf 855787295844155546) (lf 855787295844155546)) (lf 8523604055) (lf 3359067)) (node (node (lf 119857371906203) (lf 882794047046451212) (lf 119857371906203) (lf 119857371906203)) (node (lf 15369609413) (lf 84665750994966) (lf 15369609413) (lf 15369609413)) (lf 68727060930605) (lf 7600842263873569800208)) (node (node (lf 1384489) (lf 129753177489430) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 129757942218774) (lf 114912858300559) (lf 114912858300559)) (lf 136905775554793) (lf 8043708243428550230044)) (node (node (lf 11879702701) (lf 141303619682354) (lf 11879702701) (lf 11879702701)) (node (lf 999917878962176198) (lf 945866977925742642) (lf 999917878962176198) (lf 999917878962176198)) (lf 3440913) (lf 9150666019036560490540))))))
set_option maxRecDepth 524288 in
private def p20713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc38b8021004613aa0dfc15d02e6149c2ee85d91136176c44e85df112e173c25982e505be00c400080091116238446280dd09fe1d243fa8415049e01142be87170d6207f41cf8081034b17b4302415d82e6149c2ee85d91136176c44e85df112e173c25982e505be0b6400b8929001203743a48415049e057438b804500861fd43be84ff129a32bc0518549046620e20aec5dd0bb2226c17282df002e12cc494800901ba1d241278415029e00340188cb902ba1f4429385db113a177c44b81fd073e006c43984d9037e1fd4026877d0522069441c81f70bc31534051894e834b0b6429382e302e6074c2ec85dd1136173c16f82330a9215f425f86a9034a069c2f3881d10b6193c15382c6837f173c27f81bf0a76282c34b82eb0bce198435485e10afa188c2a681629253005c16f82e302e617640ae87d10326149c2ed889d0bbe225c25b84ad05ca0b640ed80890fea1c5c27f8c97121200cc03c877d125204a40f381ab01ea01ba0aec01702e6149c2ec85db113a177c44b84b709660b9417182df05b2337c0ed80890fea1c5c27f8019137e24243a4815d0066037441c80b30ef9337e2ee85d9113609340bf8017197205cc2ed889d0bbe225c2e784b305ca0b7c16c800901ba1d2427284150032130c38b8233008a010c41c87f50efa153427f8cae997318e40b9852719720b64171800903b5335e00c88de999b00040cc4cb98a4e17642ed889d0bbe225c65c87f498d700a40cc4173801605ca31cccd713f507de2ee85db0ac106fe0fb84ff051e06fc29d8c6b0c7105ce666817299bb09f44ab417382e6177c26385dd09c933362ec8ccd02da20e266cc4c70bbe17740c484e4999b17742ed821502e6131c2b081730bba176444d85db113a153426385df0bba13940c489d482e7149c2ee85d91136176c44e85df112e28cc27f87f519b213440b98ccc99b30b6429382e30bb2177c44b85db113a28cc27f87f503ae336451a85af134b269451c4cdb945202744fd49a589ea176c2ec85a504fa27ec04c89a499b3176c2ee89fb0ac2089c66bc08f1295335604e8a2899a70bac668cca302c1333e2ee85db09921582445c5dd0bb2226c2ed889d05be0b642a4854d0a9620e44458233013e02dc058877d0e92053423182910232105412780d30d7b183c35e8606999717a434c45278bb6177c29184fb0bba176444d889d0b9e12cc17282df05b2332c02680090efa000406e8ccf0e9220e420a824f195e152400582328a47149c25e8522999f17742ec889b0492176c44e854d09f6173c25982e505be332c02680090efa037465784150e91332e27d85dd0bb2226c2ed889d0b9e12cc25682e505be0b64665800502e2003c41c80dd0256153412487490efa10546574ccb89f617742ec889b0bb6227417182d903a2240426084c91996333641c854d1469332e2ee85d91136176c44e85cf05be0b6411980ad017202cc3a4888b0efa1054127854b195d332617182d902e2331e00081da998b177c2ee8a35138206442754cc38afa0c4c3568cc18d36199265fc4c109c532f60098007033132ee05c8232997313fc5194cb78bba176c267855e996b17742ed855e996712cc16f86b4996307f41cf853a85170a2c2db4caf8522118c656c57d0b6e32ae3538ca98d7a1aea653c4b705ca0b8c0258088994b17742ef84e49947188c650c6810cc1327e1148560993b15241164c9b87ce157a64cc54d19232704648894e992f279448481b5137d32562ef85db096e12b426680130a42149c277836a992712cc17282df01b1324610c89fe991f003c0ed4c4b8696312a646c4b709660034000832e8df30d2c0da80790df1322e11181649203177c2ed84f10a3d1a0e24e85c90d8e1a0a47fc8ff12020b9a49bc2f108d60daa2a3c5df0a8d24d649b893505cd193632682c69913059c0cc4c878bda1a32344c6bd0c7118ee2f586890939117e22f8503037e0d5c31d86798d1619e2363c6c90d8d26d64db89b505cd3216254832e990713b42924c8187ce08aa270c4e10b1923ce103829b02ce23d447982e698ff081c14d816703a131f60ab86b509660b9a63dc4f5097d31e626084be81ab055c06a4c7785e20cba4edc4ed097d11c623885c0939327744ed82e6938f271c4e482e692770ac413f4939927224ec1734c758666311e623819e8d6b055c06d45fb8bf61ad43364c7389ee0d12323c6c90c8d31c635e860e98df0b1c34c869b0ca131b61ef83b898d71af434a4c69893a19fc364868298cf134425f47db8bb61f6c40d463785c60b64009800d03b5178e2f1863698cb18dc17585e30cc5318e19b8c470341318635a85fa8cdf1a9433746258bc6189262fc1b718bb059462dc61f0c59315e2ef85db18ad316601b890898af071c2904c558632138a629ca41077e283a4abcc53012a02644ab4c539332024c4b44c51896612b4007801307e51ace1ee855e8c3f1acc30f4c4f8bba176c16f82d90ac2313411445f18d6617c2626c5dd0bb60f842af46418d2619023eec671066d1f6e2ef85db0fba1f6a625c335189330fc1754c478c6a19c63408670988b0d24621c33518830bbc61fc66b0cb31acc32c4c3d8bba17641fd856e8fbb177c2ed85010a06209a3edc7dd09fa1f6a61dc34905dd18c635286309173140428188b89873027404a8978986f0b8c16f81770329) (ReplayFast.packedGroup 6 0x17642ef88c10522118c0a682e305be0b6416885fd0c1a01fc08a8017019a31f43a5407b88460a2c0838103084610ac03d4579992212dc256834308be0dca03dc28b01be041c64884a505ca0b8c16c82d1050213dc639857900f603fc0a3806d070a06b40078003199e076a03dcc910bbe176425982e505be0364475807b0e9515e62ef85d909660b9416f82d9013e03643a580a3108608a4633822c8857108c2ed85d90af10a2e2ef85db0bb2129417282d1028a1f2414588bb01ca10ac4d8857989e6168a215c5db0bb2177c46082d905a210aa03dc5d90bba177c45f824f082a176c460829108c6053464885cf096e0b9417181150c1e1794303868501a6127400b807b112d10ae2c78595050621b2145c5db0bb2177c460829108c6053464885cf096e12cc25682e505be10ac2bc874b01b2027c67481151356185433085eb0d8616dc1458ce08af304642ec85df05a212941728145017a1f22293c5d90bbe0b44252811905ca05143e485db1182177445f85cf096612b420a824f018a22d41d984550b1e12fc2bc85490a9a0fa442184d30a4d15e614884630b6632ac2bc445f8bbe1764008800705ea0bf443c88b119ee33e2215c09302310a2e14884630b9e12b42528549099e1acc67241198bb617642ef88c10522118c2ee88bf0b9e0b7c16c845f0bca1aec08c867509f60a2c2db88430a9210aa33acc9111de26042ec85df19220b64171811903b6200c0dd895a8857152c11980b911610466002811886af027c05280d90e9509261b7874902b908962a682490449046622f85e50c1e176c2ec85df1182118c0a68c910bba22fc25b82e505c6022438e867b116210ac2a4854d1086046465c80331006059c1ab88790fa202c467c4357992217642ef84b705c60b94044871d0bb62304231814d08be1794307842b0a92177445f854d1086046465c803502ba19ec45884b319ea31da08cc5df0bb219ec45884b705c60b9464880890e3a19d430785db1182118c25984ad05be027c08c80dd07e61d2c17482f102ba00d41cc8cfb06ad10ae2ef85d908be179433d88b1096e0b8c1728c9101121c7435d860f0bb6230414884630b9e12cc16f85b30b6e13ec215809f01ba1d2c0518843023233d419782f102ba00d467dc749119e059c00c87d4823317642ef82e505be12cc04f80dd0e96028c42184b705c63244044871d10f21f4408c81670066200a215c58f0bb2177c25b82e305ca3244044871d0bb623041488463029a12b42528cb9022a00d406f815d06e60bc443c8cf907ce0f7c22a8a2d085622ea67cc5d90bbe12dc17182e51922022438e84b305be0374469801b0e9519ee2ec85df096e0b8c1728c9101121c7435d867b0c1e176c460829108c605342ee88bf0b9e12b42a5840d0b6e13ec67b8cb9079e00d4174837302b933de2ef85d909660b9416f809f014a33da08cc5d90bbe12dc17182e51922022438e85db11820a44231814d09660b7c08c88cf013e006c67bc0dd0e9533d62ec85df096e0b8c1728c9101121c7422f85e50c1e176c460829108c6053467a82f102ba00d408b80df12ad33d626385d90bbe12dc17182e51922022438e845f0bca1aec2ed88c108c6177445f85cf095a13944778033006a200c0ae816706e6210c27d828a88bf176c2ec85df11820a440a68c910bba22fc2e784b7096612b417282e30c0e1a9c67a884319ee1d2c20a824f01a2033c00b809f014a0224458871d0032006c3ea887919f6056c0b388030066117c67c83f288bf07d417482f102ba0e6422f4cfb8b9e0b7c16c823319f315242be4cf58bb217742ef88bf0c0e33d43a58cf799260b8c16f82d905a2000c63e4cf58492053420a80a3019d32060a78c808d6717742ed86b28c131aac3044cf3845207da648cce70bbe17642ed88c10bba22fc17182df05b2002c00480010452210c2a68c9103ee130c64681990fa1193e32782c699e313142714cef829e034c0408ced8c121aac2ff40b7916202dc4214ceb896e12b43308c4d0992133c1b44ce98bb617642ef88c10bba22fc2a5854d116202c44214ce785c60b7c16c82d1000231f2672c4550b1e16ca671c6b50e95338627d837299bf1a2c3054ccf8bbe177425b84b300220cac65f8a1499730a4408c428b8a9a0a2a651c2490af9322617182df1911207624e86018c121aac34345e98bd2180230bc6c90c2d198633080031039320606986bd0231222e26186b0903b320444547498bbe176c2ec8749103a2302640c4c30bba176c2b080b90abd24a617182d903b61d243fa48c5842a158244dc09d140d057e0af8ca305d9225e044871c911705744458cb305c60b7c44b800f0331225e25b84b3065e176c2ec87d1146613f443d874d0efb1df43eb488b8bbe176c17182d90a4613246678901044e00240e84873941e0d24512485b803a237a41cc5db0bb212dc259832f10f6006c46f481d8a02201a3fac5db0bb2177c46084b705ca0b8c16c808903b61c7c40380370a0224223a4c5df0bb21d223e8c5df0bba13ac2ec874b0faa21e43bec01f11bd1d2627e850310051ac62ef85dd096e12cc19584e28cc30f9c65b452785be0b646408228837f0bbc651816282e7177c2ee818f09c9057665c81730a4e17642ed889d0bbe225c2ee84ad05ca0b8c16c815d037e076c3fa84ff12122384001812b0efa)) (q (ReplayFast.packedGroup 6 0x176c2ec82e5095a0b6420683570256201c44e822500721e3a1e6c5db0bb20b8c16f8c8d19ce000443d874d03321df20f9c6610bca0f3425e800903e50f3600183cd142a0f342ed85dd1936222a2f2c5db0bb2002433085e7016202bc001874d194e179438f45e78012103465a45e58022000c44588388b6f130c25f45798bb6176425b84b305c60b7c0cc832d0fae10c642d887a879b0024058c5dd0bb610c4058866106ae133c64d42258bbe176c112815c816312b421882d905ca04ac1e680b106ae177426785db05fa157a058c2e505be12cc06c82d9095a04ac2ef85db0bb212dc171815d0a461d244a68981121202c42bc80070112238406686d88af31d24515894d0bb212cc25683eb14160f043c080390ff10f3621889570bbe176c25282e505a2149c1ab815d0a461d244848a0b0696287c22580ff079a051a1abc4b7095a0dac1b984ef06ad149e26786b2818f176c2ec80c7116d14361de855e8863103417182d90862198400781db0a1a12fa24bc6c308ef1a2c30a4431881a10c422fc17103ed031e063898888631034215c2df05b233ca0f9c4b7095a0d5c25f84cf06e5069e20681a7097d03c60f987890ee603c43ac41f383e61ea40728868881b0b8c16c84d10992076a1e6c5dd0bb612dc2568385067e0d1425e84ef060e157c178837284db0f34206826d04de2772206c9eb04d2280a1e7c5ed0c390f364ca89b104d626621abc5df0bb61324290428b8bbe176c26484f10a410926637853a83e703ac07187c48253133c25f411984de067a05bc0b10dd600e437e40b1806a00dc3b1407b8bbe176425682e505b2324403d878d0256000c05b8c91023202c44854119992217642ef807b0f1a0b6425682e5025602ce2ee85db016602d42b140b1816217642ef84b705c60b9464880890e3a02dc25682d900f61e34094812b0966238c03c892b19661d2c00d887900220dac1b9832b09de0e141a280f700e102c62ec85df096e0b8c1728c9101121c7405b84ad05b201ec3c6812b09660b7c33088e301621f5400c8ce281630b6464884ad05ca17642ef807b0f1a04ac33080b70162046443c40b785b2324425682e50bb2177c03d878d0256176c46085dd117e152c2a680b6823317642ef84b705c60b9464880890e3a12b416c807b0f1a04ac471801b01561d2a058c5d90bbe12dc17182e51922022438e80b105b212b403d878d025612cc08c8011001e0cbc0e884d9120104662568c9105b20b942ec85df00f61e3409582e3191d02c60ae8c910bbe176c2ec88030a461d2462c407b9922176c2ec85df1182177445f84b705ca0b8c16f82d905a20464058808918fa1c743a5807b02ba00d446780cd0036006447588790faa1984485854d108607cc112c5230e9224220f9c2e305b232240b38c7f09b224040ed407b896e324403d84ad08be0daa058c07b0bb617642ef88c11922177445f85cf096e12b400b81f3116202c43a58415049e08942a4824902ba0dbc27d8cae849305342ed85d90bbe23042318291002e07cc458828b06ae045c64882e305b200e440182490bb2177c2ed88c108c60a4400b81f3116202c43a585dd117e105412782250a92173c27d8cac844b176c2ec85df1182118c148801703e622c414580b10e96177445f8415049e089404f80a310860b7c16c822c86af17642ef801703e622c4058874b0bb6230423182910516177445f8415049e08940518843013e0b7c16c8c9d0c2a17ac36185d90bbe176c46084630522173c2db8c9100f612b425b84fb06de057416c82e30e92092600281da844b053421840b1851601ec2ed85d90bbe23041488463029a32442ee88bf0b9e12dc25984ad05ca0b8c16f82d901b233a4058809f1086045430886150bce17ac32186c3044a16dc0ad84fb03b60922145c07b1922177c2ec84b7096612b425282e505be0b4406f81450f92038c072886d1176115c22985a10a4e1d2c06c8ce919d60f7c4858a0d14420dac1a5815c83e701ec2ed85d90bbe230414884630bba22fc2e784b3095a129417282df05a2152c20681f301be05143e480e51176115c229858f076216cc35f85e70cfa0d5c1e641f38bb217742ef88bf081a176c460854b00f60a44231814d1922173c25b84b3095a0b9416f84770e96036404f81150c2218542f385eb0cfa1b0c1e785b705d20dac0ae866106a6242a03dc5db0bb2177c460829108c6177445f84b305ca0b7c14580df03e6005c03d88b108ee1d2c21580d888ef10340a6824f014a10c606986bd022910ae00181f280f707cc14585df0bb201ec45d844b01be176c460829108c6053464885cf096e12cc256800707d60fa404f85490cc204541b9861509f617ac36185b683e7177c2ec842b03e622c2215c5d90bba177c45f82e305a20b6416f8c7d0e96093c20a85db1182173c2a5867b0bca1a9c2be41f38bb2177c17182d105b20b7c08c8c7d0e9612dc1728c9101121c74145807b1176112c0f988790036025c46e41f38bba176c25b84b3095a0bdc19783eb07d202e4261856080f7177c2ec807b08ee22d425984a508f222a416882e508fa1f240a3838507fe0ec42ed88c108c60a2c06f8331092e015c034871d00da20a40f9842b0bde19fc218858f08460ee40838103095a0b6414084f7035a0d0c2bc851b038e0d7c62783f30006333a215c1190bb6) (ReplayFast.packedGroup 6 0x32c400c84fb0fae0dcc44e80af02d224a2053c0ad0002002c00480a6815f17642ed889d100e00dc11240ad804a176c2ec85dd11860b9425b84b3095a0b8c16f82d9000e003400980110256022411980dd0f1e1c7c422874d0146253c469854f003622cc17b887a810b079c0d8402d916602943c7402b8056021401689270097177c2ee8049863233c2016c0850056176c2ec82e5096e0b8c493802d0e3e021c00b8321009500b602483bd005a021448c8921004a24ac1ab85db0bb2000c00480af016a2344474874d0f1e006c00c803319a20bb2024c025010a24ac0168357009200ac2ed85d90bba230c17284a505c60b7c16888b30a9e21141db8147122a1f2c00180ad11a21d3400d8019018621ec3eb884f0606064c0bb81f28093021449080251256176c2ec84b3095a012449240c783a20dac291408580560b9425982df010a04ec19080db0bb617643a685d90bb612dc17182e50056021409d8321010e1c7c25282df05a2051c3e5805900b620ac4558303116e17ac06280c711ae213c00c824102ee1f5a053c0250bb6176417284b3095a0b7c16c823301ba0d5c1f988450e9a029c4a7413b805a060409d40a7814e22ca0c0c09f0bb6176417284b305be06043a6800301b506062ed85d90bba230c20a8191002e06020c8c02d0bb6176417284b705c60b7c0438199079906062ed85d90bba230c12788cd0b9e034c305868b0d5e15ea042c0850096237c01680030277009451a89bd0bb6176416f82d90791012e03d85db0bb221ec1cd85dd1186104418886670d161abc01680250bbe173c16f82d909c61314025823306ae328c422404b8bba177c01584e3098a0c2402583fb00062392025c003009502162ed85d910f60b9425b84b305c60b7c00b80870e3e006c06d874c8097236c01288e30bb6176425984ad11ba01261f483bf116500be27884cd18ad00b600785db0bb20b9425b82e3005a1c7c0028086805b001400585d90bb60b9416f84b301ba1d340ad8025095a0b6409580850f1e029405188b3108a0fcc269802d006600d4403889d02ce0bc43eb8ca5086100b617485db0bb21774461807b05be0b44467804b003221ec3eb82f111e60892015c02f0bb2176c25b82e305ca00ac043871f005a004400784b70bb6176425685790d6213041b987f5113900b601785d90bb612dc17182e50056021c38f84b3095a0b7c16c80dd02561d343c78049002600b4042c8eb11a601e4488402f801200ba025c415073e07f40a8801b01020c4c30286570cd101262ec85db05ca0b7c25980dd0e9a009425b84ad06560fcc43d88b300360294469402f804a00340058357142d00b601285db0bb20b9425682df05b2027c09582330f1e028c422402b8bb617642ee88c30276179409d81fb06520c9c01585d90bb600b438f8151002e012434586030102012c34f86570c561a6434d86ad0c16177446185cf03021f5c01781910e9a1054069857d013e0d5a025c03100f6176c2ec85cf096e12b429d84fb065a2812024c5d90bb604ec19481fb002e177446186290636063c3eb824d030100b6011813a8057005c01285db0bb21774461807b05ca12dc25984ad05c6126c24c839f072e1c7c44e8085005a00ac025804900621f5c3a688070f1e09341468c81014a14c2194c4b7096604ec00383288793252c1198223108907ee03d85db0bb207ec0fe87d7005a1c7a18dc4b7094a0b8c168831a86af00942ed85d90bba230c25984ad05be0b6411983f3108a153c459413b8bb6176443d8017004a0b9425282d1028e1f2c2f3874d06ae28d4493813b12f90d5e2ec85db0bce1d3443d80170bbe177427581910bda000c2ed85d90bba230c127802500f6173c25984ad05be0b641198845079210344a782e9014e0d5a2f6c5d90bb6179c3a684a505a20b940a387cb10f6005c0128cc512b604ec48c43c98bb6176425282d105ca051c3e582231262244409dc13b0791179e17284b305be000c06c43c98296176c2ec85dd1186104403d839b004a173c25984ad049e15ec35486ad0d5e1aac34d868b0d0e1994305849d0626034c1e482e90a63027c1abc3f311650c6e1c881ef03e7176c2ec88ab0a6201ea058c68b0c05009e0fe839f00f90096058801706360d5c0f985490bb617642ee88c300f6177c2e782e5095a0b6400081f702561e3c0a6802710f613ac1cd8411004a00843a6871f049e07f42be86a90d5617fc34b8081196200cc27d8cc9100d009e2ed85d905b207cc25682e5000204ac3c7814d000a005c2a485dd118601ec2e782e3004e008c3a6871f049e10540fe839f0afa1aa435585ff0d2e0204658803309f6076c40340b18bce12dc25980b106560bdc65b40b185be07cc1ab82d90162002c67945eb8bba17642b745e78bba0c6c1ab85df09c50f3638f8cd70fad0c6e2ec85db079a21140f982e5096e12cc17182df0636179c06e832f0e9a21ec46f801f0fae05b40cc45318a6220aa2f3c00101622852196c35306e6227218dc5d90bb607cc2a485dd118601ec2e782e509660b7c174831b10f60cb400b840d049e03643a6432d8bb6176417284b709660b8c16f80dd11be1d3400d871f001a022218dc4b709660c6c196800d01611796126824f0fae00bc3a6431b86362852206c39b0822330a1e6c3570bba176c462435789a2130c1e684cf03e6))) (q (q (ReplayFast.packedGroup 6 0x204427685a50b4612b4252857908a603ec022806e8af317642ed881109da15e2459c81109da225c45580c705c60b7c0bc84bf09823332408c81107930f2419648b1912e22ac00080c69157204426684bf09da28e466c89d886af177c2ed8356905706cc4154045896e0b8c02280c7000a0222022c5df0bb60112427c5df0bb612dc25984ad06d6031c42785229153008c044489d99521852022c045008e148a44dc0fd008601ba408c81113d20b4416c82df05c620444e4832d187a02744f048118b1e0b64168828111362274500826b0a56177c29488108fbb1f7431a489d8bb2226c500826b0a562052418c22b043620c21e4ca03148e30f41e4489b865a30f42ff4897865a012c29ac9fb146e30f466a452b8a6a14ac03d488b85c60b7c65e487b813a27ba43cc27d0361217e44d89ee90b728a41df8a34904b208c51683c1129d208e1df83cb128d207e2ef85d9104a208c296881e90870b8c16f82d905a2216c1df8091126a210c49f485b93f2023c4a3483985c60b7c16c82d11072271a427c169000a1fe4197484593ea023c4a14843843606fa41cc1df123920ae1a385228a1b143417640c78bbe176c25b84ad05c60b64063482983a2148a413c4ef097d201e26684be900713bc1a047f9898232923fac46508ad1fa610285428faf1edc071877a8fab01d403887d1840602223e5c2b9047d1f264be897b05cd1e3e0a081e900e91e3633883328f1317dc33946bd877a1af23c0c44d07751ac61a486b08efb241448182e68ec726844cf82e68eb3024456f474d8416150a3a5cc69085d1d261d283068e3b06240bc47018cd6196461d46fd837200fa343c6870ce51bae1dc83b707ea110236cc2b903d90a662d585a305321702364c2570b111af621183b88d7702645fa43d987b20ee2359c09516c51ac619a86af88460ee41de82ee8d570c7418f844107760ee41fc83d909751aa622683b887b70f6c1dc45c9861a1722353c0951785110621a844109751a962d485c105921732350c3d707711a7e1ee83b68d370e942a146998836100234bc097167d1a4e0c581788d1f03fc0aa812309751a3604b8b408d17025c04e8b408d0f178c0ce4685849e180a340c315060d19fe18c83068cfb027404b8b248cf7025c04e8b148cef0c64184467588361622334c21b02c9199e26284be8ccb30fc1994661823e005213dc253047d09de13b827b05cd195e1a6865580f200fa2e4c5c9060d194e0bf81608c9705f40bd81dd02fe192a328c1dd0339192e0ce8c5b02c1175631186350ba9192662483328c8f19ac339861f0c8b178c2eac161033a17460bf81dd02f117261ba83328af7046c081414f869a0cca015c14f005507ce20781f288bf134422f40ad829e02b2062c5d3018913862ee84e0829b17542bd4117829a045a08ac14d0229044e0a6811282a317442e4408182a2020203ec15100f914ee2eb853a81a7053c06940cf829e033a068c14f01a116ce2e985b28b6b174c2da45f78c9217da2fac6810be9190e34d86768c571aac32246298d9219fa313c6930d411876352868e8be71a942f9449d8d1a127230ac68509390b1e32982c68c231944163413d829604f209fc14b027d01fe0a8807e893313cc24c40b5809a02d209dc5db027506462ed8190804f0544013460f8bae32c2305c00b1929181e1d4893688e3176c238408982b20222041c1590105021e0ac8086824f0554093414782a6051a0a2c153028915162ef85448a87177c2a145418bbe150206bc15701ad03660ab80d88b83176c2e0458d8bba16322e6c5d90b99162e2ee858a8b1317742c445878bba161a2e5c5d90b9516fe2ed85be8b7b176c2de45bb8bb616ea302c6ab0c4d180e163849d190e1952138c2c704e2191c3254601858e195c32a417382e61ac22f6c17709c90a0e2ed85d90b45069e27a85ec82d712fc25984ad05c60b7c16c82d103ce02140d68179050605ac0cc8021000e0004001806f034e0fcc07d83b88bff30e44fc809712d117f627881cd035d0b9617284a505c60b7c16881e7035a05ac0a28199004201ba2f7c1e702f917b64ab85eb84fa179e2ed85d90b49179650d809d13e915f603d85df0bb6217c2c988a68933176c2ec84988af30b6416885a50b46113413f453188960d1224dc5db0bb211242d14499889e168a218c1b7033d103602281da879b13f40ae40ab99ce0b9425682d9015504ae4fd809512f902ae055812a87930274518439b9362026450143579022164c413432d92e202544f843298b2e16540124327868e0cd218dc5db02ba21642c888548627077c0ce431186221bcc02f87008623016c02e879c844b224444784ff0fd907ee29687e909fe22020f9c14d014a092c06940b5816a0a7c06d4191854616fa0c0c3a908ce12ea09dc55d08da16f206ec5db04b6155c2c440db82aa04aa062c2910b6902be20c8487074612ea056c40b018a033a053c21b04462b82016c3e1077100ae1278415093a180406740258bb2176c012874d1926000c0154025805600b4001802b015a00944a7800506ad00b605680250bb6176417284b3095a0b6404f83f3014e04ac016402b8bb2176c17282df0966036c3a685dd1186173c20a824f00561aac354857a805717642ed84b705c60b9405380890e3e02b403d839f03fa054401580570b9e12b42ff869700fe) (ReplayFast.packedGroup 6 0xe521e6c2df00f60b8c0cc802905b2331a1cac07b05c60b7c0ca81990052177c0a687ef000217aa187c4b705f612b4014816b099e0da41a4815d0a5a199461d42f98bba176c44c84ff0fe105ae03d816f02d509362ef85dd0bb62254449854d106905ae03d82df0bba176416c8a370ae230dc11589bd0bbe17642958a3513f6086c40585291011053617d84bd065a0c1c2f381ac825700a451d81b713cd031e50e8349069a0f34504407b818e009429480c700f60cb417282fb0bbe17742ed85d9117a229c3e9824d025615bc18184eb10ee104450e814d0d5a33040b582f9112905ae1ca8349061d04ae06382e502d60bec01485df0bb60b8c16c82f9112a216c0958031069a076c4dc81bb10010be617d8029096e12b41b78369006204ae26283cc818f01ec19682e502d60bec01485df0bba12dc25685ff06d2179409584d509d61f1c42c885b10fe29042d78a47018e275c17c89e890b70bec43948598bbe17742ec84b3095a15bc61e830307d2229443f889f0692152c50647c789fa12dc17d84ad00520da4294815c8257130c09545e5865a0bec2f282fb144917fe17d84c50bfe28722f2cc3d0bc917fe26784c500f60b9425e85db0bb228d42d78a390b4a031c66e89e285f3179c0bc40c7897a14ac063407b80f60dd419682f9060d0f36006890680f712dc17d84ad00520da4172807b0a66009203dc07b0a5a0f3203dc53300f50b9601482e482d7131c2ff816b146d17fe2638a1482d7131c0b5449b8bbe1774449854b11090e6e51e81b713850bfe03d84fd00490bee2ff82ff097a126c196838505f60e6c17f832d070a0bec01487c71302024c4d347c785fe0cb41c282fb187a24b425282d1028e177c2ed8989135a04bc42c8a410b5e009429487c685f712f417d884e90b30cb461e84c3146d213e225834285f712dc256802905fe0ce41dc82fb06e612941688147009e03fa422c1b719a5210e2c887a885ff12f42988341065a30f401484b7095a0bfc1b9800912a202344d6482b8a0213fc42c482983a61e3600581d68c73253404789fc8c1727d404a89748bd7325c2f589b3037223d22f5c1b7037623ea2f3c4b7094a079c1c744538bb6176425684a505b2114a290ca4718f627a2229c4531276169a286ca27069228421e7c36f064f00341b442f5879e1272172c9fd050702544c0402985ca0bd40148a1c84db09ac0d040c78bb617642864029864e0bd44f180c7099600a41968327097e13b44228347050612dc17284a5071e01b41ba81dd095a0ccc33985e30342098c2908c3d08a20414136452185ea28da193c843018f0cb406384b705060b94252838f0052079c17a89d2818f0b9417a8327018e002431c450d8b461694211826318c50c9e196828306ea0bd430589e3064e2822141c283061a0c1a17ac283061a177c2ee8cbe85e7088c0b1428385060bcc025832c85e70a0c26585dd0bb60bcc2938a290abe0f9c40842f3946a2854179884305050bce1728a1d0506278c17983750bce1884009800d002226f4483894b036a322a179c2830bbe176c17182d9060e004c64682f510510a0e14182f30a4214341ba884f060d143628682e505e6287414189e30bce19742908a09146e30f442d82ec8a1b0b941798a1d0506278c2f3865d141217742ed84c90a19179e01481dd0bbe176c318866f033a20ac199452185e62852193c2e5143a00a40ee81b3039e0674483863506961e32179c2f3068e17742ef84c109ca00a414185e702ee17641938571141d0c9e2ee85df0982139401485e702ee33640bf82e50bb617642f581b30a4213b42b882eb0cba18c43378a47144a0c9c4f445eb805207742f58c65033917ae66989b285e717742ef84c109ca00a414185e702ee33640bf85db0bb2148c0d9857113d200a40ee819d0c5a187c0b089c28517279c32589c085070b942ef85db096e12b4278828309820bcc290428385160a0c51a428b89e20b942ef85db096e12b4264828b05e7147c0e6836a850728dc2a48a0905ca2874278832d0bb6176425984ad187a17ac514885b05060fa451c8427115e22b443a859305e62182412c825141a208e4118a07078625022f5c32d187a12b425284510bd6114a29ac08b12a50a0e27682e5096e12b4252853505060dac229889784fa17f2343c6870665179e2f38028909f0b94646884e85e713c417280290bbe176c25b84b3095a068c291852105e60cbc000836a90bf0b8c168817b03d521162ef85db05c60b642918013001a0742421c4cb065313c425f4327805207742ef85db033a06840d98329064e148a2f3c2e305a207aa24cc2d905a2179c24c827e85cb0cb427782e5097d20e666989c2904f08fc0bd481f89de15e626484be8a6b00a42ef85db0bb2148c0d185a480530cb401482e5898214d20b5cc3d19b500a64138028808b0c0c271402f987a217a014c32d008a13c425f84cb103e1324260802f0af20b7c1718179033212dc25282e510f205ac1c7802882d70b7c171819902fe05ac0018845141228d4483834b10850b960bc84bf096e129401482e5071d00a60148306903f13c40e681ac902302444a547f9987a28da2bcc04509e212fc26089d2808b12dc25984ad094a0b8c16f88971156204427688b30af222c40c987f9097e13241f48045071e20e440f885b1411011644b85d90bb6)) (q (ReplayFast.packedGroup 6 0x1cba0b7c4a505a205142ed85d900d205bc07a80f70b4d05be119816f0a9607bc045894e83df0b94305802905c60b64004800f002201ec0ed890b138206ec3ae416f85ca182c01485df05c60b640b781ef0012004403d81db0ef213fc3ae41ef8c1605bc64c81ee846700a425b84ad079d07be172860b0bbe0b7c16c816f04661dac27e876682df002c0098c5100f61dd2034c12b065a01a4054cc3d148d01a609580971461014616884b305c60b7c16c805118fa000c06c405188c61294168814501be0b94095860b0052177c25b84ad05c60b64028836f00d2152c2d986c308ee045408b80a501520d343a2873509fe1cbc0b881da80d312941688145028e015c0288069005212dc256836f0c1600bc259816f03de004c0fb807b07e620cc2f0874285e7153441941ef82de12941688145028e015c0288069005e177c2ee816d011613944a5416f894a0b440a2814700ae01440348029096e12b41b7846301be0b9409582e305b2076c0b785b30d8611dc045811482df177c16f82d90a921534119816f0fc6140c41a416f89fa13fc3ef4069805212dc256836f08c6037c095860b05c60b6404f800f022a076c30984770bd21b0c2d985490a9a01a40018011011201ec382824d0fbe00cc013406985be0b64115405188c6041c25282d1028a037c0a5812b0062045c23b86c30b6615242a5854d001212941688147005212dc2568051064e01a20aec16f107d01a62ef84b3095a0b7c16c8055001a002c03483f3046620ec296883e80a30b942ef84b3095a0b7c16c8051001a002c1f98233106613f441f414b896e12b401482e5079e0bfa095c32d0c1600a42ef84b7095a12942c784d900960da4095814b02ba28f461e84510a0a28aa0a5c60b065a1364025807b005204ac004863882570cb426c804b005e177c2ee84e306420b8c16f84e50c160bcc0c9812b001601ea095c2f3096e12b4014832d09b2012c1b4858f094a052c0958451187a275a0a5c2f3096e12b4014832d09b2012c1b482ff0b8e171401785df0bba138c30585db0b9e0b8c1688425085a164444a88990a5e14e4296881b110207bc036830300ae1edc446814b027e102417a412b85fe177c17182d1111e04ac29781eb102d0bce25b84ad00520cb426c804b06d20bfc2ef858f0c16129466c82f3138626dc61e834908a226ec282c4270a090bfe17f815c85e7136466c84b7095a00a4196804b06d200bc2ef85dd09c60c34272817f0b1e129417182d90a1a0bcc0e9856308a230f44398a0f108a27a22b1c5df0bb6158c3f687fd09fa1fea179c50d09b2336425b84ad00520cb402583690c160bcc095834910e630f40a6c87b09a104ae2ef815d0256053444781a30a5e205a179c5e5005e177c2ee84d909c60c34272817f065a012c2c7860b095a129422882f3187a0d3441c8a0e8bcb143425b84ad00520cb426c804b06d206ec17985628a1b12dc2568029065a136402583690bbe182c2ed84270bca30f4268850c8bcb12dc2568029065a136402583690bbe176c439850d82ba1644294889485e712b419684d9009600bc2ef85dd09c60c34272817f0b1e12942288c3d10e6283c486800905d62544331862502c60bcc10a850d1481158e0d985df0bb622e4095450d805e07da26cc32d0ff228a426c800910211366256858f094a114401484d9146600a425b84ad06de182c2ef8907069a0574282c529111d13663058427145113460148a2b0692281a063c029018e28ca1cdc0290735126e0148a3d03722432208c4f510f10f3625b82e3191a22a21cac029096e12b4027836e8637219c0718786861f00a42868a3e85f70be4449422593be0b7c16c82e305a224e401489e50bbe176c25984ad13c20fac1e087eb032b222427f888482df13fc3f0414d8bb605744488593063504ae2ef85db044901ee17182df05b20b44095834d11fe0d24095402f80f605bc017412b8052282c1a58908805f00bc03d84d905c60b7c635402f85f6182c0a684c7032a0b94261807b02fe00bc1a4832d060e0dd418789c10256058419986710c450c3e1a484c705b20b8c01481d3096e0bec25684c506d205ac25b82fb094a0e3c2568029098a0da40ae84c705b20b8c0e9807b0bba176c2ec82d10bd60c3c29784ff0fb607ac036806b02ee1edc02a8571109a02ac3a380c3131100be0a684c705b20b8c014819503a60b9425b82fb095a13141b482df05a226d44ef81b702d600bc502419585ca053426282fb097a12dc252832d060e0e3c0ca81ad03ce274426189d5096e0bec2568029098a0da41a4815d0a520c3a0cac14d098e01ec196830705ca0b8c16f8395032a064a1cac02905b20b8c6634195865a0bec2f384c5072a12dc17d84ad00520da40ca802f805e216a1cac4b705f612b401484c506d20d240ca430f896e0bec2568029098a0da426384c30bbe176c16f82d9049a225465d849a832b05742ef852b0a5220620b5c15d0bbe14a43f7414d85f601ec01485df096e12b417182df02d6133c2688369033206541e6814d061e27944df8a0b000217ac484864b069630dc0ae87d90a5e1fba187c16b09a2133c4de8a0902d6134425b82fb095a00a42678369069217742ed830f0ac608540ae807b02fe058c310861d0a520e540d98504861f05ac26784d1079a0ef41a484b705f612b40148369061e) (q (ReplayFast.packedGroup 6 0x1ee2ee85d90ae20b4416f823d0bba00bc2ed855f0ac20b6425984ad05be01ec61e80b90452004c1f5407b805e12cc25283ff0a4e05cc50a406980a213dc01784be80a30144095898d00a2182c172807b00d20d244b6406984660cb403481a7187a02aa03dc233034e0b9417f80510c1600a42ef8637001a004c2f588ef12ca0d34059406980d2003425984ad00120fac00582e50c1600bc2ef85db02de07dc412807b0692250450689ef043a20fc27e884080f717742ed8889110e3264419406980520b8c16c807b03b6003c034407b80f60b9401780f5018e06e463d80290bd6004c0078224818f00bc63d82e50bbe1fbc17f80510c16031c4b240f580f60b9417f860b0bbe069c47d80b305a20b8c16f82d90efa00a42ef85db096612b42f58013001e23fc47583eb0782065203dc2e5065a182c1a6807b0096241a059c0c70fdd01a60288931012225e2028c2e50052177c2ee85db05c60b6402880b300d203d445e81a70a0220a440240f580d2177402885df01660b9427e81a705c60b64014850310521ffa075c00b03a5032e24082af0d05031e296852f0d0d02ce02882e50052177c2ee84b7095a02cc1b482ff0a52224a059c01300a202cc25b84ad00520c9c02882e502560cb401780290bbe17742ed82e305b2224c44c82f909fe074c0d389c5018e1394271804b02fe0c346698a10818f04ac16c82e300520b9402885df0bba224c17c89a503a502ce17280290bbe177425b84ad05c60b641b781db05f502ae095802f00520b8c16c85210156002c0eb849b02d502ae01482e305b2074c1cd816a80a302ac02880b3005e17742ed84b3095a157c2b080b907d502ce01785dd0bb60b7c16c80110026327a028c0ab00a20cb401784b70966129416f82d10196031c200823f01660c2c184804b01ea31ec1c783cd10be01ba063c0ab0196014401785dd0bb215c425f8c7b08a603ac06380ff0b4203f2075c0ab05ca182c0758349029903ae05580eb012a27fa075c4ad09660fa425b802906d2032c0178c7b0bb60b7c16c80eb045a208c179888881d700a42ed82df05b2003c00481ef045617ac3f9854d0fbd032e172812b0052177c2ed84b7096612b416f82d9148628c4065836907d2284418783bf111222142a684ff10661fac0f7822c819704ac17a832c81670b4416f823f015601443058029096e12b41b480b3012e1342059c4ad09660fa42528401145e314c3d788830196212a055c32d187a275c16882df065a30f411f860b005e00a42ed84b7095a0b8c16c817b01ea0da405980ab001e002411581db00f601a463d85eb0fe61f7c2a6828a816700bc2ee85db0ac205b462740ab865a0b4416f8c3d047e05ec07a817f005e04ac2ef85dd05b208b4075828f09c6336418180ab1406254c52189c5061e284410e83cb037d02ae25984ad07e60ee425b802906d200bc25f805102960b942ed82e305b231ec35485a103a6049c05981fb015609344d540b3896612b41f982e50c16177c1a480b3141a15342a5815c851f1fe419640f58096222a075c32d096612b418483b705ee0fca06fc7770f66038c42a40d9889a03fa055c5df0bb602ac06c882b10ad03662ef85db0fae13fc3da80e30ef102ae3f2875d01c61e52054c74f0f2e03ac3c940518bb6176425282d1028a014405480f501ee169c09585db095a0b641ca80ab018e0c3c1e7874701b6254c066800111cd031e25682d90022003406d40a980a212941688145065a00a4054804b01b2003431b8013051e08cc2ed80c70fe503660548011025614d2054c0a9096e12b4014836900a20b9409585db09660b7c06f830f14220f3c06c89530e8e029406682ef11ce197400080050c3a243c4e281bb0a0d0f3e172812b0bb6002400781ef121e27140dd87f281bf12dc256802906d2014425282d1028a182c2ed80df0012003c0f7807b0fe60a3e2f5817189ea09f40d740df89660b7c06c84b7095a00a41b48051005e177c2ee85db05c602cc3a380df001600140448715051e20dc0b8816d0fe613940198906851f00bc2ed84b3095a085405181f7129e0fcc2a7888881bf00bc2ed82e305be0b6416880df126a05bc0fb8837127e086c4a7416f85be0b6411440df8bb60b7c16c80a3045220da059c4b305be0364172860b005e176c16c834900f625040058001136e236c066842b13de08b410c873881530144172860b0052176c25b84b3095a0b7c05483690ef60d2403d800901b225040008727019a236a054c0510bbe176c3c582e5005208cc31b877b0a021d82028c2e50052177c028828f052205bc0598233015218dc3ae84fd0ebd02a6305802f0bba176c16f82d90ac2157c05c82290016117c03d875c80a31294168814502960cb401785dd0bb612cc25682df05b20144119816f016602a463d85610abe02e406c80df07d630f411f822902da05ec4eb40df805212dc171804b0c6e0034003888b002602242f5875b0dba335c39040a98a9204ac19680a901be0bd60258a3881bf037c172812b0bbe12cc256830f14221de43bb84ff08f611643ae85b30d7218a421783b103de254c1f583c10ee907be01482e305b2002464740a982560cb425684a501521142059c4a505a2051411982e50256177c2ed85d9095a0b6405580b301ea03dc06d85a7001a00040268953061e239c066874509fe) (ReplayFast.packedGroup 6 0x43e0a9815502020b7416b84b9095e0b841678331084e0dac3b1810d87ba0ee2085c10b0b2a1644389410b8e22165c38f410982b21c34073c26b132d009e0a981550202009c4aa8095132d033e0ac815300fd032e25382cf0b950206261857f09c501fe0ee806e805f0de40ef86868057172c01585950b261f12015c8430f49009e01580f3004d00ae013815302aa00ac0748750805703bc013c0e709720b840c1815701ce1cf40178865082a093c0f981550ede056438681530f4a052416b84af05c207f41cf802b063616fc2e0807f004e0a24146810b021e20bc3f38cef0ab600643e6816718f6074a03fc1570e7a056438681530f4a0554157813502620ab415580f100fe203c42384fd002e00640cb87cc804f02041cf81fd0c060b1c08681110162337c013812f019d02060fe8080805707f420a824f052200ac040c139026e04cc16380b119be1372015c29108c60e7c0fe8415049e180c24e8135026206940138109005500be0f980e702ae1cf40aa876f02b21c340a987a5005e12d40a482d7095e1384040824b0486091c3e68847105e12ec1ce886301e20e7c24081f90b8205bc18d885108c6104c06541f982ae1cf40aa876f02a61e940a485490ab2155c430831b08ba103c17c41f381ce12e417085d70307150c431408181ce14a427081f902ae1cf40aa876f02b21c340a987a5005e12d416e814905ae12bc17082c70c9a193c0588cdf01a632a430288510a4e1f3400c81f310c214842e0858d0636136c23180c50306218c0ad839f09fe02043f3803103b5149e073852909c207e40ac870d005e12ec293839f10c514a60a987a502aa0abc15580f1073a211a270c15501ce1dbc0a987a505ae12bc1448291105e138418d452782ae1cf40aa876f02b21c340a987a5096a0524163864d19be32a4069885102de1484430845d081e02943018133019d034e66f80b10826034a290c5490aaa0c6c23185b283f3056438681f903fa1f3425d88628a1b12d40a9824b048e1e443cf855902dd141636581508a07129c16785690b9914060a98155054a0aa43d1839d01e113862ab85c081bb0e7425a80dd0b4e29121cec4a7059e15ac2e640d380360e7406981090101039e07384e089fb166c2db44e182a60554076c0ed0ead00be25382cf0b1e172c01744dd804e042406744d98f0a038c3e044d781c6118c3e144d182a605540ab872b01c61c9225dc4b905c213742a3402f82a6055407884af05ae163c2df84b7005e054c3d2815501c21dba25bc15302aa165c2c9804a805f054c0aa8591005e1e9a259c1ff03b50cbe19783af0752148a256c1b502c10db6248836c894b079c0bc449b891605121f2c4f706810f8e1f183e5015512661af834289230c241d1830a891b0a6c114447789da16aa0fbc34307420d120a6c3a1029a0eec0fb83b882d705ac242834288e70c6426284e688bf062427340eb82b2055416b84b9095e0b841b480eb00a911660dd816088a705640a98070888305640a9842f870a01c2215c57f0ac110966238334827b045409e86170c1910364a2809d1279102604a893c880f0a442d94403812a23f21ffc37500e1095612a817a87d70964128817a83b30c8418341d583aa0b540ec407f849e10540688ced00fd080620384a10805065e129820102ee065a1e7c491028d0f3620e841706110f2624f84ab071d0eae0f4806f057605f21cdc38506810e5617987490a890dc6183830b08320cba0fdc20503f60bcc183436f87561fa21b6c32f06110d5e1bc8bf0865b11a42df416d82da05e2187c3a9190a0dca17fc18904ae05ea17dc4f7068231cc183830b0167120c05942f9913a16ca17bc27d02050bd613e85a881b711cc06d42f3875e1512173c18902f50b961d0838e85c70dc4255836c85bf12342e542d984be135c0cc42d1831e05e2059c419016509d613e8104824f072c13a81ae81f307342fe8055052e03e40048126856b0d7418b80aa851f13dc145c1b102f2081e0d682b104a6081a141c1b1040e06b213bc48b028d09be15a8146849b13dc0d74207840e0a5403d423387960bb2118c18909d108be0ac8153044b079c0374209850203f20fdc3a5040a15120fbc41703df121c05541c388920d0a0d3c34906650656104840c830315b436441738836162a0b7c25f09c1045e2318ca918e21a242da811704de06f20b5c35f1005057e285854282bb131c0ba414d88ce11ac1dc414b89da31e2095c18d047205ea012c0250d5503d6012868e81cb009437540c7804a110205cc02504ed02ce0128180815f009405740ab804a12ea03dc02505cd01a611882d3045d01460e181ac804b014401284f300d21262025c31b0f8500be0728770804b01440178025005313dc25f40258052009402589fc808b0114409404b804a00a41414045902a16444074025879200bc2ef85dd0bb20b8c16f82d905a20a0402585af004a01144f485710a5614a44f189c70bda0d5a022c3c9009616bc01282d905a20a042ee85d900f609ac500856f005e177c2ee85290a6627c44fd80450af901ee2d780250bbe176c294886a809700bc2ee85d9009615bc5208a01013a28bc626808f12a1012e01785dd0bb601ec520855f0ac20ef410a89e9005e177c2ee8a371432275c27284e3009633640bf830d141e270c1cd815e80f701ec4ff80951309))))) (q (q (q (ReplayFast.packedGroup 6 0x42e1f884a907dd042613580f2820309ac0cf40f3836e317421840f1812e2a5a077c363015502ce059834481db0ac411f40e9862a0ad2073c28b02f9038e1af816a81bf0a3c0be40dd88c6101a069c4ef093103460ff815e819f13d409340cb89e6070a062c1b9033902d62638230816313dc1a140a98576126a03ec2c3079d012e20d8180805711bc05a402788ea064200dc01b004e03cc013801b01d2006c013815302aa03bc3a8402782aa009c3b7801b02a603b2013c01b004e13ec0a9810909a2038c06580dd00560b141338501019e105403e804b09ae031435f86090152024c06840a980360424071815302b21bcc26880cb01ba00ac162802709f6099c03e84d70096031436180d30f561b0466582a70f3a0a943d1801700321e440cb84df0c1e039a03ec01b0212134407180cb01ba00ac28080cf082a054c0aa82a901e209940ac86f3050e009c27d84a7029212e406f80e7073e0404054851d0f6600d4230810b0d3a02c433c863b00fa0d541bb805706620e3c3dc410b82b2054c379839f0a7504061cf8033037a1a2434a853a81bf054c0ac86f3094e055416785130a1e14543d980550b9600d463d88f881bb05640a9801b0212038c379802702aa175c2e980e70f86144c28a87b300aa00d446340cb82b2054c00d810901c61bcc0fe80e7004e05540fa80a90a22142c25f402b82a6006c08480e3050e13440a4815505ae12bc01584950816103c20a84130f7a1eec06787ab0a06143407886010a0a163c25b85550b7900ae0a9801b0212038c268802709f605540158243049e091c3d180cf0f3e0e7407880cb0096135c25b80c50d721b1c0a8847f0f7a15b406e40cb804e0b5c257855708ee16f2015c15902a6006c08480e30de60a1c268802709f605240aa86110c9a0b1c32180d3022200ac065860309ae118406f85130202039a065c01b0212038c0a987ab0926015c0a9801b0212038c0ac86f3004e13ec253815509720b3c1bd87b9071e0e4419884ef06061ef423f80f10b9616a406587b3006a0d52015c14902120a1c32681110c021b1430885e902b2054c00d80e30de6009c27d84a702aa0b3c085807d092600cc01a80a901be147402585b50b1e00aa088c15902a6006c08480e30de60a1c01384fb02aa0e641cf80df01ce144c28b804b015200cc08b410b8c22180c2f4811100f9042600d815301c21e92080c1fd073e0922073c15302aa1e0c07187be819f006c06788648097006c0a981550095033e0a9815509b1006e00d802702a60554080814b1345032e2768519097d006e013815302aa040400d899309e206bc065899d0686146c19480268197054c0aa81010036264c01384f1094e0b3c2e580cb01ce12e419880cf071d039e0a981550202009c00d89930bfa23c44d7815918e62674073837900e2245a073c02702b2055438c88a310ba1dfc2c98033006a22843fb851d10f9032e0a981550202032c48b815302aa040400d8993004e13c4067c0851321032e0a98155020226bc25382cf0b96009c00d89930bfa23c427882dd02b20b5c2578579132e16f44d4810b00f22364002898f0456086c065899d049a0d0c28d84be8197015c25384b906620de41c7883d0b2e20b205bc4f1036101160ac81530f721c6402c88208037006c0a98155020226bc25382d7095e0b3c2e581090b7a054c0aa8101132e09ac02281df019e245a00dc15302aa04044d7899704d6032c08489a905ae12bc2de80b703ba066c17082cf02ae07b40f5805701ce006c23d85910b8e1dc439f87a7027e116c0d086190c3618cc638862b0c82044c10980a1042e0452089c0c3048608da00dc9a9119612d40a9814902aa0b840ab87a90ee61d04438847d08b616c4089800511b2006400d87cf10a605dc0c482f302de2124436886f055604c2089c99713520b7416b8831131d039e065886902a6055408089af05ae12bc2e181090b7a039c0a98155020226a416e82d702ae1e943b7873d10ce0abc24084630b6204fc30c8c71022a027c051822d105d04260898027099202dc0a98155020204d409984bf0a12142c08487e6826b054c0aa8101135e054c0aa810101cd04ce013815302aa04044348863097e13bc4ce852f0a5a318a089c15302aa04040898996826307f41cf84150d09044e0a98155020226bc01382dd05ae0b84167881f022504be27783650685044e4ce84270ec600b4087c08f126504260d9815902aa0154478803700661db205bc15302aa04044d78109016e265c0ac815302aa055c13586ef0da61b8c389870308fa116c15780a3051202f409e40b785ae12bc0a98155020226bc0ac8109021616f405b819b1196009c0a482e102ae04ec4cb826b0dde1bdc36986e30e1611f428e851508b6103c052812f0e1e24cc1cb82270c2a07446388031022504260a98155020204244d740b78366054c0aa8101135e009c16e815905ae12bc17082cf021616f405b898f036a23c402a8365133a109c3b1802d1266265c114826b04321c0a05bc2d7095e054c0aa8101135e056408585bd0366002c478810f025e00e405b85970dc504be38485970e2d043e0a981550202009c087899d06be054c0aa81011336003c49981590216055c097855d132e09ac36986e301461c0a097c15302aa040416e815905ae0b8416783b90ec60f0438585970e35) (ReplayFast.packedGroup 6 0x5540ab87370412030c02a800b00020d1c4ac88d5003206fa23ac15902a608944af4467889603aa22ec96700221172052c15902aa055c36880a50dc102863b480a10e6d116e047896688a7112c07f442982b205540ab87070dce028c36b42fd92ce02744bb427f812e024c4cf4241812a27b2104c15902a6089421441cf88b6259a02ec05900ba1eb202dc423066a0cdc1ba805a82d30b5c16784490036082413f40eb82a6055407f405f85fa0ee202dc15902a603ac02d816900721bb402f86f482d305640a981550dbe017c36d405b82a6055401b805b006a1d3a075c0eb006a073a075c15902aa1bec01c86e4818703d406180eb094e12e41c5845305c20b3c0f6816902f103ae23380eb07f60c2423a8241088911d623380eb07f603d400284b508ea0db2075c0f505ae0b84075828488eb004c07a4467818603d416e82cf047e05a40bd4415882a25ca230c09713ed1176047892e88b702644aa444583ae08241424311812a27ca0f5c15302aa03f20e7c15302aa1d9402c875481870b7416b82e1059e271c07a845d039e129c25c80c30716114c0d98a1308b6111448d82e1059e07ac0ac815506221d9437f803511ed117617080f505ae1e3222dc02f1245075e25382d7095e0b3c0eb4457811624f222ac455013a025c4b3445592ee02544fb4285894e0b5c25782cf0502114400d40c381860b8416781eb02b2054c03781508413054c0aa82d7059e036410441d7850a115c00d40c3894e030c16e82d7095e0b3c11e81d70b960a042ba801b07f611420ebc0f505ae0b84075c0eb09da1e32075c0f505ae0b8440384bf03ae134c075424185ae0b840a5831901d6075a061c2cf094e0c4425c8057071e0b840f582dd02a6055c12084550e661e6c40680c3130d0c4616e82d705c20b3c188445586f2288a188c1df138d01160ac815306220112222c3791245074e3ee819c81eb0b8416b81d1088a054c0aa82cf03a6082407a41d385c20b5c0a581d2888b0b8416b81d10012252416e82d705c20b3c04587c881eb129c257845701e910e6253815302aa12bc07f80fd04fa1142218c0930132259a215c093132d10a64e6809512bd1096045808d12a903d600d84b5094e054c16b84b9059e03d2087c4250132043a212c93d011a265a206c40d084a02444bb4425812e022c4a2441592c600bc48940f581ea0a12209c4c509d1103e2438400880f112c1dc432d8b760cb41ec85be87e3083404443ef82f208f214fc29f035507160e281aa87d711bc1f64167874a021427884a50a86062c2a04127824e059a19cc3a50fd1080e233833908ad080610180fc83b708042008419060d02de05b81da81a30624263817501a21c720b3c41702cd0f3e2328417090602aa1d1c34b06690e7e243838e873b0c743a484e286cb2ef404a8b22858b0e8c162411789e6045a1a1c4c30855093e261834281c713bc07140f986ca03e409740ef81de111c12740ef849e10ec077422f89da15e2042c22f01090a0e0f3822f03e60a0a1cdc32109d10e661d7874c834b1294117835b031a06920f7c22f03dd0e5e1cb84c3027213041cbc1d902220c840c784870d3213a21c4c4f30b6d0dee0c7817a850712940f3835b05050dde1c2830a86c316e4641427b89e609ea0fec4f303f90d6e11d81e902f90d56274820f0a850d0e2bf855e839713c40e58273035d0c6e277831a81af13c42bc4017813e005c06680d686370df41c180ab06c210ec1a142f9869606d421242df869629ba163c31f0b06138a124c21b021106860d0857f060609242b741a18afe0204274820f0d3504960d08125024e02ea162c4ab09460ea422a833e858715fc2b242c1863a150a15bc273039206aa12dc2b70b9905ce2b3855f04b605ca132c4f304c90af627984be843b08745da41ff83fe13042638b1e856b2cc42618b2c855f04e426a42ad806a1da2155c2a503f10aa638081a6854b0d24144422983420fac1144295836600cc0d681dd00c10a3e1c4838101550a361fe838906150a2e3118289994219c42e482ea850f113c097427b889e0d0a133c2a10b4909961278445087203ba09cc1390221093e1a281bd068502ce22080b284970e1422082fa849315cc15e82de848f0c7c121c3f7061102ce1cd8385060e02cc1854237980613046004227844e13242608b80844f089c5bf423196121304585422789862e1a10bc09716e1081e5bc84c316e9080e14f81ae83ff2dfc2668b1c83fb113c1a241f9836e17520fbc17d04a605e20facb5b098a2e020f9c23902f907be25e808583ce17bc2528207010906660bc817d04a606620e1c4850fe904e60ec818f02f205ec025813881df03bc055837d068106f61c180ee8363025454c41a5831601ea0d0c29b052609320cbc5af0b3106460b285070c3a18820c1c2cd05b6062c4134181858215c2077c35b01dd05de0be827b02f1057e158815e82df0b2416a82d3047e06640bd416b87ea0f341db4167868a07dc0f7415f856605f206bc0d70e6d051e15f814682730c0c09c815e810f080c043415f86061a6c27541519226025448f414d87ea0c7c184413f852a015209ec66305dd04ee04a808f152504e610284ea826b14c4225884f07420eec24383908267025454d413188520cd2093c46508d60d0a08bc449019605341a2411388ca02aa088c3210611)) (q (ReplayFast.packedGroup 6 0x2e00583b882ab12c420d83090721054e242838e82a3131462a847304be19d433b4149883200d209fc4b30822075209bc3e1076d049e2c180348233098421086b4822f11ac1d48034822b0a5c09f411385260acc019410f89ee113c17a40f5874e0fc2077cb4d1642086c5c540eb811e2b32074c4970229039e0cf862d0c3e19a2072c2d505b608b2071c4850615037e0da8164819303fc14b8280818f09cc10040c3838207840d540c1876e070c1dd40bf89e602ca005c00b024d02f600583ce8173002c07740b180160c6a057c00b051d02b600582648157002c08b40a5801606f2050c00b07c501fe00580e880f7002c17d405d8016037a02dc00b01cd0096005802480b3002c07240458016031a01cc00b017100de00580ae806b002c0554033801601ea00fc00b0616121424883b702d6044a00dc35906810066005835f09960c0418c8317062a038c06980ab08d2147c292820b05e5004e0a187d480170114009800b00221022009c00b012a004c00c846708c2002a009c0130036115c005401b895e12e400d800906d5006e00f8037003600cc0b4801b006609ec01a4037803600cc13d80b1089200d613f800a806710c4019803500b223c201ac0330036002c0ac8155006a030c02a8402806b054c0aa80348067006c0a981550066006401ac0d9087100ce00580c3006a00dc05e8032806f002c1a58310806b00dc01a403382aa055c391815902ae1cbc01986d4806f05640a98155006e1d4c01986f0806f05640a98155007200dc36d40598012043a01ac15902a605543ca874f006a1bb2022c08b0015006e00c800b0036115423383108037006c005808b012a24f400488fc8037006400d81eb003e0b740ac815302aa0b3c0ab834b00b6011411f805d0e461ca436a80330e5e068c03f80590e61017600580bd02b2054c1a5805b044a0cc40f5800b094e055425c86f10ea600cc3ca81a30f3201fc02e838d018210e41fd87b080ff05640a9822502a1011600f834b0089016e16e82cf047a0116005815302ae01143d080bd0e750116005815302ae032405f8728803f0904005401b85ae0b3c140815302aa03f400cc00b0856004e04a800b85ba002c03f89130036004c0088959001a001c49788ed11aa01e400c8967091a08640524019801601fc4898019001a23b400388d500f20044497801300360b7424684288033002c00c898307ba028200dc01f12e6006c0ac8155068e0154476834d12fe00644c1800b099e0ca4005801f00360d1c0ac815512c6030c02a88ed008a06d40098958808b007c00c898300360d1c00584cf018625cc0ac815500aa23b41a6897f06c2075c4c5807f1226258c0a982e1059e011407f86350ce207b402d400b803e25cc00d834702b20554005896a80ff007c23a80191306133c4b9801b068e129c0ac815302aa12e4061805511da0d344bf8361050a0f7434f830100e20c0c1c5401b8036007c4b9404582a605540cf811904c602b200fc01f039d006e00c898302b2055425c84af0662011406180f50036015403f84ed064d01fe25c84af097e04a426483688037006c0758331008a105200dc0eb008a258c0ac8153026e006c21183350ce6178c03f819c826f05640a9826307fe31d2075c8ed008a258c0da8959001e03aa07ac04506621112075c45b125d0116022896e815b03f44aa4045808a108c056801b131609f40e7404588ea03ac63d804481d700644c182dd05ae0b8416784c30f9101164898331094e12e41c78987094e12bc25f830b07f6114400d81a90089032e26181a0815b108c21680eb12a9028e1bc833281430f9c20640198142256400c854905ba0b5c007822c814300642a482dd05ae056c115409f89820ca200fc46705f900662a4845d08ee006448980a111da007c25a84af001e001449783f311aa01e4214401f88ba028c07a896b014223b41a9897f09de0d1c2a484b505ba055416b84af05c20b3c0ab8959039a02ec1f4801f019616f429284c10f91007e22e80a301ea0d1c4b580a111da0d4c4bf84ef096a12bc2a4815702aa25640e680bb07d2213c4aa809f069e0d4400c891308ee23240ac814905ae0b840d981d101620f941ba83b30006235403c801f026e038437086cd0dd2087c205881d0159007e03c815902a6055c03186cf0bf2187c32c8161003e0bb20e6c0a111da028c23b845d0a9212d40aa84af125e0fcc11182ad0851028622e84770a9212d40aa84af02ae002449783f3014103d61a3896b02b205544b9800b86960d24476897f00aa002c0e680f4814711dc22e8549096a055425c84af02ae082414a892f07e6028c1b580a18016256411180a0852b0064104891308ba056425c84af001223b41b58003001e23544ac80790e0a086c4b342098032244c23b845d12d6152425a8155095e055c10480bb00120fa447682ef0006003c32d865d11aa256463085f300f2195401e81b3036a258c27b81ad052a0774070806512aa0dd429842098a9212d4257845d07e624bc21284070819028e0aa815710661dd405187428033117423b801912d605640a9807106ea11041a5820912e51106177865d0cde25bc220833312e511de22e896b02aa055c1de83cb017624ba00cc8ed001224bc005895904460064104c44112dd00662a4845d001224bc25a84af07e625ac1e5842902b2) (q (ReplayFast.packedGroup 6 0x13d406381d0856312441588308862f027434b431181262d120cbc197172103161a980c4837706ec0db8a7c86071a9c59542fd877209c621f82708403080456942fb81222ba2062cc6501890bde04a8b2a85eb2d14166c09317210b2604b8a4885630c7c01a40b785720ac416682c9016e06aa179c1b50c4a1912178c17f094907060da834b0382007631a862d0bea328430f803f05d600740b0414580720512176c109150e130454242e1851205fc31a817903ba0702145c34b051612b216fc6630d6108f6235860705e208f41a242a18542147425942dd86f2077c63142d797460b5604a8b1a85870e1c01a412989e604a212ec31707ea0c2206ac25501a9090e18b824284ab097412a42a782fa07dc0cc82cd047d0a4626084c3027109c62198034843b152410e4155883e0552104c2510411004e251801281bb0a4406e401989de0062101c4850405045e20e8116848b15fc261855f053a0b0a110c573091215c2028c1e100a107ee0fd817883e306dc311863502c205940cf819d048a07c410d8221054e09c2167c3ad0fa10b1e0498b2485830d5427142bf874a0e3a15ac3f70069087612f83c307962f9a053c21d17f2029c5d040e9812a2c3a06ec0dd08c603a212dc09d1669087610e821904362bca10ec21d15ad011602283ba840f122412d415b82b6025404982071721056e100815b15fd049e0938544856708c42218034847708ec11c8032855b166c33342a3965602745924295829e0d3403c866b0be21bf2149c2d3039205a2147c44b067e0e0c1be83b9077607d420b846f00690a1618c84c509c60b1c2c0815084ff107c1954277812e2992137c1bb0cad09960db819c82eb0afc13b40e582ea003c072426196da02545ff425f95ca2bac1df8ade83270d6401a40818afe12f404084e9041e064a120c43f0946127c298833f047b13bc1b9401b86fa006a118c3bb077208b61fc83d7006908ae1ae8359070601fc1218034844f12f42b242258612103c1834147891e01b40a3405f899e0f7402f8300843f122c137406b874e01aa105c349005d082611f82c90459081e04b80911569080604d808d01262b120ffc30b0922121423283cd00690146278805083df107c2c441eb89d20b0427241cf86320fec18440db898e12fa043c10501fe0a5c06d406b80d6021a0e0c1b5033906fe1bc834b066506f6278808483430d2c3244197812a2c1a0c8c0950132056e04e8b06826f0ce427541098212023c04c8095156a04dc0088b00826f025404c81090462025404c810903222c1409b8b0d011e2ad404e8b070342188c58484c715f6086c0b281bb02b5064604a80990212065c0c88b00832f025404c8109011e004455a4191826e025404c8109161a023c55a809d160e2c2411884c715f6086c0558b110b5e06440adc00914c504260ad80950212002c5b081bd003d06461a981bb0321056e04a815b03fe073c0cb82e9026e06fc27d81c0837f056c0848095098e068e58c81cd1641056e0cb8109039e04dc04a815b044e0d240d086230c6a002453881bb02ca08440cf8b3b044e06ec0018a4f056a07bc54e83790caa1e240a7415b832e04240e78137012a086c0d1815b00122d942608095026e073c08481970436068c0ad83b9077a080417786630c4a05940f58a6882b70ee41ea83bd07b60eec1fc83fb006a00240ad84c1063a080417781bf0cbe05fc31385510aee1d24275420186920b7a0fac0ff04de040a0adc15b05d2080426a41a3832e073c04a842303ea3114621834b040e13040d14207801229b20fac109032e0ef400483b70846086c0e7809503ea0fec1008a7306960cd4335861f02ca06ec5c4420189822e0a0fac09516ca130404a81cf043629a41a583350cd6187c0b281eb83762d9a0cbc109039e04dc0478095159607ac55b821b032e2b242608ac6832f002c56181eb156e12f40d086230d461adc0b281b3036e2aec0b881af159e098c2d781970d7a154a0f5c4c7158d04060da8100834332840d041ad8d5211340b8827d0056040a0b4c1af035a09e413981d082b3113c17b4109826e023c04e809516f22b14084821b02b1042604e809502122dd20acc00f163504260f58137013a02545bc808f158a073c25e84c1098e2ddc58d8159167204240798b7d04c6113c13d85a902060a8c2384159898e2c6c2608b7703ea05640b4819082b3131c58d84c116ee06ec0ac41f58b5a16bc0878b7c83d704dc04e809516f2023c56281cf16ea131c58d821b16da2dd42608b770692131c58d800914d606ec0b2828b16c5073e047809d012a073c5aa80111589075e04a8b6c839f02540e7800b16a613145b7400b8896002c1dd41d183c200ca0e7c08f012a073c2628011158d073e04a8b5d012a04dc0fa808f157e02745aa8b5709822d642638b170436073c1fd8b50839f1e041dd83b716be108c1de85af0aa61a8c3388335069a002453341cd87f6007e00f83ba83870f7c35441c1801e13520decb7307f62d820d4c3e10d51068633886b0826f068409b84c3012a06a41fd8b828353130c04a8b6483470024537400b897a112c00541a18a92027404a8206826f152404e8095026e081a0b4c35302b300245354157812a2b1209bc1370992023c04c809515920eec09b84cf02ae112c55f83b7077a0eec2118137188a2b0a0abc1371569) (ReplayFast.packedGroup 6 0x2cd210ac083035207340a5813906620114045809301d22fb45d381ad05560b7c56e8aa314a617dc06c826f14f1020e0d481cd029604e41988045043a2d24045809301d208540c18beb14b22ba406c808305c506a600f83f9039a052c1988045012a042404c808f18f603a40d48abb156e2afc1558ac88353052c09c814d03520f9c0d0839c843b052c5d24215835a2f420d3c02702960cc40228215058e08542c783b101d206b41b28b9d02422efc4e58bc5139e069c0d48bc6842b163c1d8809502120264090895d164e25845978b1318f62bf40d48365034e2cc20f8c2e9043906e60cd81b8839f0ea411e41a187fe161a040c0a10101062e1e8822c82ab12840aa40e38906038a0b5c09b0315058e263845e82a30f6400f812387ea07c201bc027039a0f2460840278342009c01b801102430fa41ed4119857e19fa02ac15103261a6c16d8588806f0684013803707f60eec1db8423077a0d9404f8055012a2c9c6228b2e80ab2efc6228bc4806f0fb45e440278662009c0e78036804f009c07481cd005702640498b4c804f009c0e68b21012a2e9a013c16b039a060c0a68331003e027c1fc813902460c74144830707fe04641ba83a505ca0e9c261858509ce05fc015842307660cdc335861f02c6058410a81b30ace009c05d8055002900ae1dc802d03ea005401581210066057c0f281aa82470f9c01a812300290a2618e839d060e12f41d2805b09d607940ba818d018e00ca0b5c1cd167a02545e9405f80be199c0a8816b09f108c61598437046106861ef83d707be06840e68095164106861ef833107e207340d0800d006e0a220d0c1cd03420f2604a8b828343066c0e683c9012a06845af8a9f14a2077c0e0808f14ea002456741a1829a07340cd83310212023c0d085b707b213e400f83f9006a0c7429e84e702fe2d741458acd001229ca0d0c109029a07341f9800907fe0e741f383f906160c241ba830d16ba068453943e7801200d421b83e687ff1624364818d02f50a261448095170a29b45c080e784d606d407343f3811e2b2c10d821287e30f7c00f83fb07db025459943e9812a023c55c43e78cc207d21ecc43707b10f7e1ef81cd174d0f7e0e6819b17920f7c1e48c1087bf0f9c5a6801107bd0f9e52d83e717da2abc0ef81c115150f9e00483e287cb2a5c0458a9487c72d341efc08b15d90f260c1837b0db20b4201bc6770cfe0fe41e482e5071e0e9401b815085c7066c19882e303aa2a1c37c8aac87b72c940458ad88247127c091843703e90e061c0868087af026407443d58012022c57043cf95060f36004808b15c90f2e0048a6484bf02740478af0843b097c10e83c118150f1e3468bf283e30fe40f843c5811e025456043c395c20ed60458b40875b02540478aba874302545aa439b867202741c9c2a117990e4618d8157071b0c6c1c5cae501162d121a8c09716a500961a88025015d081e2d182070b510e1e04a808f00222b0210fc09516f5046e04e86b281b3046c226878101b2087c2bd437f97aa06b460c436b812e2d1a105c1b704150da604b8b4886c303c4554435f98820cca132cc5f04c9016604b8b42808b052c26281cf063201641ee83d102a2011429f869b0cfd04f61a5813c86bb1314180435981322ffa1aac35319a50d0e04a8a4c82af023c0ab4339812a2ce20acc0090635014e13d815900a605c219acba10657025458c432180220c6e04e8091062b025c55e425b812e096a087c27b0822043c0b842a1812e2cd2087c2a1021d0bae0488adc8597024c5b1426d81262d02110c56d0c950766045801115a1017e02f8288832f19cc1d1418f83c61a4a09cc18f05a204e419081d909860ce427340e98316065c07481cd044108d608484be842709ac1658235042618f431f861f0c62058c2e8826c859705ec0be817f03ba058c62d826c855b063c1cd41f1806a0c740574081800e0c6404041a7869207c4650867118760bac0d38335078a0f1c1c984790e95093e27483af0a85080e26184bf07c200b42cf824e82d7199c18c84c50a1214f40b580450601017e18c84c507ba017c33f82030601016618d805885130cac34f42598996276a129c34b051108865c780951605081631282de815f02bc184418b813a0c52074c0e91729060604a8b94814315fc2628677024e0e7409583fd031606040508244824f19fc33b84870632133c0bc847309d2081419c83a5024e02841b38300830308ec019818102f902062bf85b70102104c165825304b208842b88343055a172a195c3fb07f20fd426783dd06560c6c01a40af815e0c1a1a8c43507b1052624181488193032408240af87ea02ba1a7cbc1012a2ca2191c1b7036a2a1a18ac09715fd0c1618a837d060d00de26783dd0d3e00dc18042fd86460c02161c37f05850a3e225828f067d030621986a0808b0f5c116804505660304182404785fa0edc1848315069e0eea010c20d075a011c0108088869f0f44138434187ba0ed217ec34107ea0df411682fc86831a041fc83f5017a09c419f41b983722a3c0da8bba837306e40dd8a76851f0e14147432b899e05cc234810c864f12ac25883ed06370c5418083a10d010a6614c82070d490ad61fe82b483270c6426282c080bf0c6402f40bd86ba064a058c4ef01620d0200dc4ef0032006c05e80d285bf19cc16f41d18822)))) (q (q (ReplayFast.packedGroup 6 0x240f3805f049605440d2824708a203ec07b81c708ca06ac14d80ba81ff0e4400880090226027407f869682270e443458003001202cc091838506ee004c25e830707ee071c010843b056a0c74033c09d06d500863c78011067e073c187802106de063c09580670176044c08140ff8cf603d604b8b4f14ca2d0c07a8427032d03d659a82f314c9030e0be81770576017a03ac17d03ee0532037cc23151a2f6c0e08a5c80cf047c08e837300660ea40c684e680bf01d403780f502f1010e0f381f702fa0114011c23f04f2030a009c377070a0c1c20c805f0f1e008c00981770802010c033844701fd057e0d384e680db057c0fa8344809f025c5a74001800205bc15381e90502040c082804f00da0cfa0f9c31b016e0e2a0ccc35b03e605f41f78199041a01ca0fac14100da05da0f7c08b012a2b92010c073004205e20afc10501fe0a5c0af828083db01d403882cf067d07ae56b808b163107662628381063219dc160841b0449004e185801303b5072e0fd820f0729021e1438383071213cc0568363048e0a64158407f83fa113c13d800d00fe08ac0438175054d030e0f382b71136030c0a081f7006506f601c8bb883030c1c162837081a7006418283190cee19fc0c9838302aa100401a80bd014210ec1ae83eb03e9006600d80d303fe00620b3c4f7026900de008803682af13dc042415183ce0694139829f020504660298190821f0034022405380a6043a077c423089a0b7413480e8806f00dc07740ed88960ee41dd8417080a121c12040af8cf60b5a025c4cf09620c942c182c08093027401cc01f05aa00e400f80af01da062c33b867f06320194198801f009206f42f7838102ce064c142804b0afe0892024c6770cfe121c00884c5003e04641c78049064e15fc55940dd898a31ea057c057031600e426283190662007c0088677060e121c08c838f00920c9c2bf805b811e2be201cc01f05ee016c0328151003e02541eb80af007206f454d405b803e0bdc06e806502a20f5c02d80ae809b01340ba80fc824313d4042405b80b600e2076c08f00222b6a032c18100ca03b206ec15101b90196032801f0022055a02ac05503f10196088801f02420254057804714d500e603281210072007c1528623012a29ac54d82f108b100e600f8ab1094a079c0bf80390c4605846198c350366069413981aa82430024090406581ba023c02d81d9012a01940048349003e028c33585f104de29aa032c01f1589016e047801f09e2016c0ee81cb012a0de45358079037e17ec03241cb83960144278805b03ca00cc00f800915f204ac05b41d9803e02545bb40dd803e0d0a013c1b505e607e41a986630d2217d4283804105de0f0406e4025804a009a0e6c09115dd011e1a58046805f0d2c01741c5869607120d0c1a100060c6a0d0c151003e06845e141c5836a00ba0d0c01f02a230340128c06833f02740cac01f03ad062e00f80b68303007c16a4151813a000c090c01f02ad044600f833881db007c17b40eb836a067a05bc09516e90096088837b0ada0092057c01f0741017e00f830b00e2050c0ed40558ce2053a023c2e1051500e600f8253151d009e1cb801f839a00e40f580391792009c00f81bd008d00e6013801f0072007c01380951666011400480ea8073003c01c8120808f079c2f7804503ee03b40f385ef03ee06ac11f81c9032a0eaa022c1e70bde07dc05b823e8073079c25285ef000a07dc11f815f0576071403a80f500dd007e01c801f179100e604a801f166500ae21183a2804b0a44156401f804e009400f804704ba0e0401583190cee19fc02f80af031605441ae836700a900ae01c8b4d0072007c013838104ba00ac11881d88073007c013838104ba00ac04a82311611007e00f8b4d003e009401c802b01d20544022800f01d501160228b8c829b03b411f8141020900e65c1801f8302025401c814d02a206845e98bed003e003c0c482e70e3a02d410481dd061a05740d9819d0c6a328460b823315d9007e0c0801f012a00e40a8814d03422f4c5f68c05174e0aac60a84c1055a296c0458aed00122a2c1a582f3038219cc29b833283d7003c1f1415182a2009a091c4ef01650096091802b004a2e0a091c02b004a00e604a8c10804b009c0a5814d030603a43c0844d0d52009409181a108de11b40818207007212f40c681ea8303024c0c041c784aa1ad2041c083061501fe184830b070601fa0e1c4ef18f1045e1be831d060d02360048a80804f009c08b81cd1699009e01381170119002e0058028811b007c0e6808c804f045c0e680271809045e08b8095039a026400f8b0e822f02540e6802716e5007e005828f0896007c25f83b907f20cec08b8306834f07bc27240838922020c1b640ef962a022c56a4037812a023c55b4027804e00dc07781a683532a1c17689da834f2d1c555808b01262b9c5c981c30d5200245f483bd150a04e61a5837906bd03be0e683c8811b024c5ca4037811a009c01b8b470116003c573408d811e02540138037001e2b1a041c4a1071d01165908b3d01de084a013c027008a003c0904045839a0b9c0c481790572131c0c1823f04a2095c0ae81eb038e07b2013c027034e06a410a804501062c52022c331008a2cfa041c215010606a40a5813905be0aac2fb821d01d2023454b8a49157a09bc1e5421d835a) (ReplayFast.packedGroup 6 0x10e00f802f0042010c5548bff168a012c5f3809303de2e44004827b15060d1c001806514ad012e00f800700e60b32021c02f01e200bc0218059005e070c1b54043805e0164017802100860af402584d5055e091c0568697012e29245a48a6506a60192025c00700e605aa021c02f0042163c608806f17da010c650809b02d609ec028834705de0efc54480271825010e0fc8c14805f012c017804302962ec2021c02f009602745d780211542010c5d68bb303d60de407783b918da0ef41548ba8805f012c0d8802f0096027404c80e9012a2d8c06c83c4805f012c01b804b00d202740108043013202540748b61036a00bc35483bd02722d42017c02f183101a61c3804b8042010c04e804a80cf007c0574065836a0074189405184f607f422780868097066c0328194807f007c00884c50cee19fc193839e804300fc0108bcb00a22fcc136804a80a300fc3468021807e01a4010805080a7002456e4051803e0e4a010c021009b007c1b0402180a6068400f804d00a200845ff801f14ae2f9c0a58b451812022c1a48ae5014600243358a830be209ba028c4f5009a0144095809b01d210440b8827d03ca07840e8803300fa099a028c053013603a413e841100da0c2c248814702a609d2026c01f180e014c0d080510106026c074841102e209f4026806680a3014c0d0807518f6020c26a84fb013603a4208817104fa225c0288175036603f433d81a9020e01dc31185f50076025c03c8a4880ef020c1fe83f7039631ec27a80cf047605ec0bf82d902c215c40d981af0b3a148c19782e5060d01d602981a1013603a4208827d010601b600f8175020a038c0ed84010962054a029c053003e05ac17a4069807e01b400f8069179901ce037801100fd01b6190801f01ba301a01fc06d007e0eb2037c4f30ccd01b6036801f023200fc0368039803e023c04e803915ed01b601f825f0132012a033c171082213d411785b7027e020c0ba80c6807f00fc1cd810918f500fe01f8099003e012c0558bd8809706b4074403f803e0ec401f809901d2004435481ad06fe0ef409c8aa4807f0f5c00f80d9035a29ea015c08905e60ef4339802b0771008e10284588003000403380128003004c00f8c250002079c168802307ad00de04a8a688003004c01f803700020cc4009801f1836023c57a80090006030c0ee806e807f007c008808f15e900de009801f06550006000803f002602ac009801f17f6004c0ab804b09de112c0364001800200fc009801f17f6004c0ab801f176e309c00f8bdb0436007c0db809901e605945cd82630c42112c0828631028219440bb40018002004c00f8c288003000401b803f8026007c61140378156004a000c03f186200fc01b8c1100260ba40ab804b0026007c225800101d900fe26184bf007e13e40f382d10026007c01180e901322fc2011c1e703ee17bc01180c2807f004c0ab803f00cf007c5fd403f807e012e00f8099173500fe00f844b00ea0ee41dd81e907a603240a18404806f00dc6188037098612fc27c810f183d00de00980371842133c25f84cf07ba043434f833d02e60c04196829d08320b4c2c58226806f004c00f8c1b098612fc1ee804b001a001c06082c3006e0cfc0f68341091602f201bc33d05fa09c2009c03f00e6004c01b8121017e019c010825900be052c615803900e3011c1e78b44807f004c01b807309f6048405f80af007e276c0a5807100922f3c05f84fb13b601c40238159035101c604e8236807f004c0398037007e0964024869680d30044175404580121d6201fc01300e602fc01b825906a100de022801300e602fc01f8073002602fc01b804500be008409080670556098202fcc1d00722f9a022c05f002601cc05f8121008a2f440248bde808b01140398013017e017c0578217008e0c6c0048049150d017e057807300260484022805f0556096a02fc0bf013a0162022c037062d00fe6168049181100de0398037007e00e4020cb45002207ba01fc037002601cc05f8bff016e00dc0098073017e00fc02081a114be2ffc0908bdd185a06dc00880a115ee0354006806916da086406681d50e59010605f8c2e807f00dc0098073017e008201bc01300e6048401b8381001a027405d828d048600d40628bcf002601cc05f80590646017c1b4827700e607e42fa8239002606841ad828d008a0d3402a80e9007e01041ba843d00ee041c0cc80710206078c0a240c580e60e0405d809d002600340908037002219dc0c9856d00be0baa05dc09d00e6076460840a9836e141a039c68b00e50226179813c80e7046c5f94045869a01140fc405f8646192a022c6710261010e27982348027004c021804500be03a41ac80390621019e5e6803917b9017e02283910012010c009824b02460e141bb801100060c1c0c0830d058a063c044842f00e602a40ee817b018a05fc0338a7d17c22f5c0dd8354808b010c00982cb172d010e0b580138722010c00981e7001202ec02e804500be301c01c8c2a8027010c1c8801101760024009802101662f345ff8be701ef011c54140b38072075a010c1bd1745004e1c880bb0006002402180b302460e141bb8013097a0c1c1fb81c7004210ec0a4831d016e301a062cb9f175629dc0628bba8177010c5f980430d65019e0dc864a80870e4434580ff0086019c02fc28d0006)) (q (ReplayFast.packedGroup 6 0x178c06f821101d5005600f8015005629fa00bc00f006d005600f8bc0800f001c01b4003800600540478095013a2b1400f8003006d005600180390719000e0078015002e00240014017805200e400940158052004c00f8025002d000e01480030026004401784a502fe007c278801b0762007c00a8035012a2d9c0118b50806b007c5f1802317ed00ce01984c70312057c1cc80350e9900f625885888067131c01e82ff073202d2014c34f006200a41814031803e0d3a012c025003e00c427b84bf02122f02012c02500622f0c01282f7006313dc017804509ee00bc0218031010a00ca018c4f7005e015c0248030808713dc021802e804b009433e403d830e00f2012c3b1004a004a024c01f0269011e5a2801f168100c627b8031097d011627b80da8063131c018801f0d762e62021c00f03e501060c280e4807f058c13f84e4807b0bfc272403b802200e600f8037878a0f0a014c097005100d62588589016900ce007813b07c900c6007815a805f000c14180008053007c151400787c2130c1018006804f003c1e2402581220274007831480430ebc272401d86961abc1d1401b806e29fa00bc02517e1000600080028027004c001401597420254006c1a31635002e00f8b36800f15fc2af82450659000e00380030669001e00f80af0007009c0048007001a002c5e58a7f036a009c00b8aa700062fc400a81c50041000e003800d00162f2c53f81b5154e0c4c31a85f50c5e31840ef8027002e006c03c800314a9006e01d8061020e04b40708453171d002e0068007154e002c1da8ae1001229fc0018a5517e20d5c00d801d17ed002e00b8007001a002c0254027800e00341e14021884631b45f1401d813e2fd200bc00d000e0f1a00acbf106ae077c0e94007801a06c4003800d00060f12003c00d002a001c00e8017012a0f140128b6b166e0084004802d08460044135809516a20be45344021800e003400e8095078a2dac59b80950012009c10d802114d1009e04a8b68804b02545b04021820206d462e401d802a042404a800d16c20f140048a4b003a0ca45b3401d86f229a400dc14f0f1209ba00bc00d02350056006801b002e003400380150132025408d8b030896059c0978b6916ce092459b4017801a005c00dc11b012a02641e2802d08962c0a00bc095001a29a40068017000e02545b58095166e00660738b68802f04240144015812a2daa006c021009a008400f800d00d20564006c00d002a008400f80070032005c07b8bfe803300840068015000e010c00f80190082017a00cc019012e024459f80110cfe2b8c5308375084e06d43238336803300cc5f7400d80860054010801f004a003452b8069003e077c5418019036a01e40ce8be70c5e18d400e8c610bea0d1c1a98c0d00c200ec604824701c202c45c8400d802a00840218025001a05641648097169a091c532816b00ca0d1c1a980b11691003600d800d0089006e34b8019822e19dc00c801b03260c8c1104017833603d200ac0150042013200ac021003e0e4c00a80430042007c00b80690342007c0108a571506009c02f8bff069601e41bc81bf0cda19ac6068c610be204ac031826f0caa00f40708c09036600c40744027803e00fc0408c0c802f00540218027002e05640038021012e2d345a18a65084e04e462583bf061a2d2c18380d70195005e00a804300421a5c0108011007e02040488aec802b010c010801f004a00545e68a5709ee011c5f38c0d048e00d42db8b4515ca08a460581f10216088c00b40158086008400a8039004a017403d806b005e05aa00ac043004a00841508047002a00d404b8b4c808f13dc33340438042007c603802106d500e60488052804f00840038026806700440e64027803e013c60740218042027400f81328043008400f809d01650086013801f00420094019808f013a00e41238095149a2b14004819114d601941a3835301622dda01cc01f043d00ce010801f011e02741d0801f0022034c1004019822e007c18c8019030608942a18284804f0124013819e806313c40b44027804e008404e8111004a017403d81e103ca01ac01880430012011c123812b014a00e40194047803e016a021c01f002a00d45484031803e00c400a809516f600d603d838300ba07840f284f7022e091c09581c7006a0494019403983920454126402f80ba07840f2807b09ee0a4c05c803309520c7c0aa818d01f204da013c027002200e2013c01f004200440698190804302740c54007800e00bc0338ba0800f00bc0108007154e011c5f18043004e2fc40a5820b17ed009e3468026809709b45c74047805e001c55380210086011c025814b17ed012e5f881b70d1a2fcc008835703be074c1328423021a029a023c06f0087001c0178bf4804f02ac5f94007805e0134021822f0a92007c0178021000e012c1c4802718122f9c1558bfe804f163c0238c0317ca026c0488027011a2b8a003c043045e007c0178021000e04a4028804b010219fc006837500aa295c60482951505015633f8375001a004417d80551515012e00f802f0096301a028cc03036e0c4c3168c010c3e194c093404380860cc4010801f005e014402c807100bd01a61e68b4480b30cc400f803f180d0146021802f00420144023c09706362cfc00482ab008e06a2028c043066200fc025c02f06d5) (q (ReplayFast.packedGroup 3 0x2fdc53f801505e60d4c5f88691015202ac2d78bfc800b00ec018800d001200442db8001003e005c00287e902da0342002c189000a131c01f4017801a00c4000801904ae005a00cc189098e008405a40178062003400087cb0e3900460008189098e00cc020815d04a2057c008803d0a850046127815e801b002c00f8bf48007002c00f80031795002601d8003003e00340058be317422f2c5fa84c1097e13bc5f88015001200da006c01f002d002e00f8027012a026400f8b03003e0f1404a83b1001a00440058009012a042400f8a6916a2006c3398663003a2d8422582bd005a00645b5400b812a000c005401b8c4a) (ReplayFast.packedGroup 2 0xa400180010025000e0078391000300140018031001a0b9c000400380620034001800705ce002c1d88047003e004401d8be2800f007c0048006800b000c00680310012007c1d880050016011c01d8be3000e007c008808b001e2b82008c01f17f22e841ea8009003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20713 : (runProg 6 (evenMask 217) (s20713,get4 s20713 0) p20713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h75 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have good : Claims4 f s20713 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5504,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1232 96),(R (R Z6528 u59 59) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2238 u75 75),(R (R Z7706 u52 52) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3395⟩,⟨⟨Z379,Z5794,Z379,Z379⟩,⟨(R Z1514 u89 89),(R Z6984 u89 89),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u48 Z2411 48),Z3756⟩,⟨⟨(R Z667 u73 73),Z6064,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1759 u97 97),(R Z7297 u75 75),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2750,Z4821⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R Z6276 u75 75),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z2010,(R (R Z7385 u52 52) u75 75),Z2010,Z2010⟩,Z3086,Z5177⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5561,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1325,Z6620,Z1325,Z1325⟩,⟨(R u112 Z2287 112),(R (R Z7757 u52 52) u59 59),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3491⟩,⟨⟨(R u9 Z460 9),Z5830,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1560 96),(R Z7086 u35 35),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2473 112),Z3847⟩,⟨⟨Z705,Z6132,Z705,Z705⟩,⟨Z1854,(R (R Z7318 u59 59) u75 75),Z1854,Z1854⟩,Z2782,Z4906⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6324,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2058 112),(R (R Z7513 u35 35) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3151,Z5249⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5636,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1411 u75 75),(R Z6704 u59 59),(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2333,Z3559⟩,⟨⟨(R u9 Z516 9),Z5871,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1607 96),(R (R Z7179 u35 35) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2549 113),Z3877⟩,⟨⟨Z764,Z6196,Z764,Z764⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7344 u35 35) u75 75) u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z2887 u119 119),Z5011⟩,⟨⟨Z1124,Z6392,Z1124,Z1124⟩,⟨Z2145,(R (R (R Z7579 u19 19) u35 35) u89 89),Z2145,Z2145⟩,Z3210,Z5304⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5733,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),(R Z6906 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2363 48),Z3639⟩,⟨⟨(R u9 Z619 9),Z6012,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1655 96),(R (R Z7239 u35 35) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2674,Z4755⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6243 u19 19) u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1958,(R (R Z7362 u35 35) u75 75),Z1958,Z1958⟩,(R Z2994 u121 121),Z5100⟩,⟨⟨Z1175,Z6468,Z1175,Z1175⟩,⟨Z2172,Z7668,Z2172,Z2172⟩,Z3326,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5517,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u96 Z1241 96),(R Z6548 u52 52),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R Z7713 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3434⟩,⟨⟨Z405,Z5800,Z405,Z405⟩,⟨(R u32 Z1531 32),(R Z6989 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2433 112),Z3762⟩,⟨⟨Z676,Z6084,Z676,Z676⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7301 u52 52) u75 75),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2763,Z4850⟩,⟨⟨Z1019,(R (R Z6288 u59 59) u75 75),Z1019,Z1019⟩,⟨Z2021,(R (R Z7390 u59 59) u75 75),Z2021,Z2021⟩,Z3101,Z5186⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5583,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R Z1354 u89 89),(R Z6632 u52 52),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2313,(R (R Z7794 u35 35) u59 59),Z2313,Z2313⟩,Z3514⟩,⟨⟨Z478,Z5834,Z478,Z478⟩,⟨(R u32 Z1576 32),(R Z7121 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2477 112),Z3860⟩,⟨⟨Z721,Z6152,Z721,Z721⟩,⟨Z1865,(R (R (R Z7323 u19 19) u35 35) u75 75),Z1865,Z1865⟩,(R u55 (R u51 Z2792 51) 55),Z4928⟩,⟨⟨Z1083,Z6338,Z1083,Z1083⟩,⟨(R u112 Z2067 112),(R Z7522 u35 35),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3156 u121 121),Z5267⟩⟩,⟨⟨⟨Z288,Z5662,Z288,Z288⟩,⟨(R u32 Z1426 32),(R (R Z6768 u75 75) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2338,Z3613⟩,⟨⟨(R u9 Z524 9),(R Z5891 u75 75),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1643 96),(R Z7183 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2553 113),Z3881⟩,⟨⟨Z777,(R Z6210 u52 52),Z777,Z777⟩,⟨Z1930,(R (R Z7348 u75 75) u89 89),Z1930,Z1930⟩,Z2946,Z5028⟩,⟨⟨Z1129,(R Z6404 u19 19),Z1129,Z1129⟩,⟨Z2155,(R (R (R Z7586 u19 19) u59 59) u89 89),Z2155,Z2155⟩,(R Z3234 u59 59),Z5309⟩⟩,⟨⟨⟨Z335,Z5746,Z335,Z335⟩,⟨Z1483,(R (R Z6923 u35 35) u75 75),Z1483,Z1483⟩,(R u112 Z2377 112),Z3660⟩,⟨⟨(R u9 Z625 9),Z6032,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1712,(R Z7243 u89 89),Z1712,Z1712⟩,(R Z2678 u115 115),Z4762⟩,⟨⟨(R u66 Z921 66),(R (R Z6252 u75 75) u89 89),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1971,(R (R Z7367 u35 35) u75 75),Z1971,Z1971⟩,Z3031,Z5120⟩,⟨⟨Z1191,(R Z6488 u59 59),Z1191,Z1191⟩,⟨Z2183,(R (R Z7691 u52 52) u89 89),Z2183,Z2183⟩,Z3335,Z5473⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5538,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u9 Z1260 9),Z6568,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2259 48),(R (R (R Z7721 u52 52) u59 59) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3454⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5809,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1535 32),(R Z7020 u59 59),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2437 112),Z3817⟩,⟨⟨Z680,Z6104,Z680,Z680⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z7306 u75 75),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,Z2773,Z4857⟩,⟨⟨Z1031,(R Z6298 u19 19),Z1031,Z1031⟩,⟨(R Z2028 u119 119),(R Z7437 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3108,Z5203⟩⟩,⟨⟨⟨Z247,Z5607,Z247,Z247⟩,⟨(R Z1358 u89 89),Z6652,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2320,(R (R Z7806 u52 52) u59 59),Z2320,Z2320⟩,Z3521⟩,⟨⟨Z501,Z5849,Z501,Z501⟩,⟨(R u96 Z1599 96),Z7153,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2481 112),Z3864⟩,⟨⟨Z736,(R Z6172 u75 75),Z736,Z736⟩,⟨Z1871,(R (R Z7329 u19 19) u75 75),Z1871,Z1871⟩,(R u55 Z2797 55),Z4970⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6348,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2083,(R (R Z7533 u35 35) u52 52),Z2083,Z2083⟩,Z3165,Z5279⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5712,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u96 Z1440 96),(R Z6778 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2342,Z3617⟩,⟨⟨Z590,Z5960,Z590,Z590⟩,⟨(R u96 Z1647 96),(R Z7191 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2557 113),Z4738⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6228 u59 59),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1942,(R (R Z7353 u35 35) u75 75),Z1942,Z1942⟩,(R (R Z2970 u50 50) u57 57),Z5062⟩,⟨⟨Z1142,(R Z6412 u19 19),Z1142,Z1142⟩,⟨Z2164,(R Z7638 u89 89),Z2164,Z2164⟩,(R u48 (R u32 Z3274 32) 48),Z5389⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5752,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1489,(R Z6929 u75 75),Z1489,Z1489⟩,(R u112 Z2388 112),Z3668⟩,⟨⟨Z634,Z6042,Z634,Z634⟩,⟨Z1749,(R Z7258 u35 35),Z1749,Z1749⟩,(R u113 Z2714 113),Z4775⟩,⟨⟨(R u66 Z926 66),(R (R Z6260 u35 35) u75 75),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1975,(R Z7372 u75 75),Z1975,Z1975⟩,(R (R Z3047 u115 115) u121 121),Z5146⟩,⟨⟨(R u32 Z1206 32),(R (R Z6500 u35 35) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2187,(R (R Z7697 u35 35) u89 89),Z2187,Z2187⟩,Z3372,Z5478⟩⟩⟩,⟨⟨⟨⟨Z158,Z5555,Z158,Z158⟩,⟨Z1315,(R (R Z6596 u35 35) u59 59),Z1315,Z1315⟩,⟨(R u112 Z2273 112),(R Z7734 u35 35),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3462⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5814,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1549 96),(R (R Z7059 u35 35) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2462 48),Z3829⟩,⟨⟨Z697,Z6116,Z697,Z697⟩,⟨Z1847,(R (R Z7311 u35 35) u75 75),Z1847,Z1847⟩,Z2777,Z4878⟩,⟨⟨Z1041,(R Z6308 u89 89),Z1041,Z1041⟩,⟨(R u48 Z2045 48),(R (R Z7455 u35 35) u52 52),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3130 u53 53) u57 57),Z5226⟩⟩,⟨⟨⟨Z267,Z5624,Z267,Z267⟩,⟨Z1395,(R Z6672 u52 52),Z1395,Z1395⟩,Z2329,Z3528⟩,⟨⟨(R u66 Z505 66),Z5864,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u96 Z1603 96),(R (R Z7175 u19 19) u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2485 112),Z3873⟩,⟨⟨Z740,Z6186,Z740,Z740⟩,⟨Z1899,(R Z7336 u75 75),Z1899,Z1899⟩,(R u55 Z2843 55),Z4989⟩,⟨⟨Z1105,Z6372,Z1105,Z1105⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7539,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3189,Z5287⟩⟩,⟨⟨⟨Z308,Z5723,Z308,Z308⟩,⟨(R u96 Z1450 96),(R Z6834 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2351 48),Z3632⟩,⟨⟨(R Z614 u75 75),Z5970,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1651 96),(R (R Z7216 u19 19) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2670,Z4750⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6238 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1951,(R Z7357 u75 75),Z1951,Z1951⟩,Z2988,Z5072⟩,⟨⟨Z1146,(R Z6448 u19 19),Z1146,Z1146⟩,⟨Z2168,(R Z7652 u35 35),Z2168,Z2168⟩,(R u112 (R u96 Z3300 96) 112),Z5422⟩⟩,⟨⟨⟨Z354,Z5785,Z354,Z354⟩,⟨Z1506,(R Z6971 u89 89),Z1506,Z1506⟩,(R u48 Z2403 48),Z3677⟩,⟨⟨Z654,Z6054,Z654,Z654⟩,⟨(R u66 Z1754 66),(R Z7276 u59 59),(R u66 Z1754 66),(R u66 Z1754 66)⟩,(R Z2731 u119 119),Z4804⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6268 u75 75),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u55 Z1993 55),(R Z7380 u75 75),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R Z3075 u59 59),Z5161⟩,⟨⟨(R u32 Z1218 32),(R Z6508 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2226,(R (R Z7702 u35 35) u89 89),Z2226,Z2226⟩,Z3382,Z5493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5505,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u96 Z1235 96),(R Z6532 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2239 u75 75),(R Z7707 u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3397⟩,⟨⟨Z400,Z5796,Z400,Z400⟩,⟨(R Z1515 u89 89),(R Z6985 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2428 112),Z3758⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6074,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1796,(R (R Z7298 u35 35) u75 75),Z1796,Z1796⟩,Z2754,Z4827⟩,⟨⟨(R Z1015 u52 52),(R Z6282 u75 75),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2014,(R (R (R Z7386 u52 52) u59 59) u75 75),Z2014,Z2014⟩,Z3092,Z5183⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5568,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1327,(R Z6622 u59 59),Z1327,Z1327⟩,⟨Z2295,(R (R Z7774 u35 35) u59 59),Z2295,Z2295⟩,Z3495⟩,⟨⟨Z471,Z5831,Z471,Z471⟩,⟨(R u96 Z1561 96),(R Z7107 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2474 112),Z3848⟩,⟨⟨Z706,(R Z6134 u35 35),Z706,Z706⟩,⟨Z1856,(R (R Z7320 u19 19) u75 75),Z1856,Z1856⟩,Z2784,Z4912⟩,⟨⟨Z1070,(R Z6326 u52 52),Z1070,Z1070⟩,⟨(R u112 Z2061 112),(R Z7515 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3152 u121 121),Z5253⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5649,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u32 Z1419 32),Z6708,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2334,Z3566⟩,⟨⟨Z518,Z5872,Z518,Z518⟩,⟨(R u96 Z1608 96),(R Z7180 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2550 113),Z3878⟩,⟨⟨Z765,Z6204,Z765,Z765⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7345 u75 75) u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2890 u119 119),Z5022⟩,⟨⟨Z1125,(R Z6396 u59 59),Z1125,Z1125⟩,⟨Z2146,(R (R Z7581 u19 19) u89 89),Z2146,Z2146⟩,Z3211,Z5305⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5743,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1466,(R Z6917 u75 75),Z1466,Z1466⟩,(R u48 Z2364 48),Z3641⟩,⟨⟨Z621,Z6020,Z621,Z621⟩,⟨(R u96 Z1656 96),(R Z7240 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2675 u115 115),Z4757⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6246 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1959,(R (R Z7363 u35 35) u75 75),Z1959,Z1959⟩,(R Z2995 u121 121),Z5101⟩,⟨⟨Z1180,(R Z6472 u52 52),Z1180,Z1180⟩,⟨Z2176,(R (R Z7688 u35 35) u89 89),Z2176,Z2176⟩,Z3328,Z5439⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5520,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1242 96),Z6552,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2249 48),(R Z7715 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3437⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5801,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1532 32),(R (R Z6990 u59 59) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2434 112),Z3763⟩,⟨⟨Z677,Z6092,Z677,Z677⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7302 u75 75),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2764,Z4852⟩,⟨⟨Z1022,(R Z6290 u75 75),Z1022,Z1022⟩,⟨(R Z2024 u119 119),(R (R Z7395 u59 59) u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3103,Z5188⟩⟩,⟨⟨⟨Z185,Z5586,Z185,Z185⟩,⟨(R Z1355 u89 89),Z6636,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2314,(R Z7797 u52 52),Z2314,Z2314⟩,Z3515⟩,⟨⟨(R u66 Z496 66),Z5837,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R u32 Z1578 32),(R (R Z7122 u52 52) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2478 112),Z3861⟩,⟨⟨Z723,Z6160,Z723,Z723⟩,⟨Z1866,(R (R Z7325 u19 19) u75 75),Z1866,Z1866⟩,(R u55 (R u51 Z2794 51) 55),Z4932⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6340,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u112 Z2070 112),Z7524,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3157 u121 121),Z5272⟩⟩,⟨⟨⟨Z289,Z5673,Z289,Z289⟩,⟨(R u32 Z1430 32),(R (R Z6770 u35 35) u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2339,Z3614⟩,⟨⟨Z531,Z5895,Z531,Z531⟩,⟨(R u96 Z1644 96),(R Z7185 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2554 113),Z3886⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6212 u52 52),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1931,(R (R Z7350 u75 75) u89 89),Z1931,Z1931⟩,Z2958,Z5053⟩,⟨⟨Z1130,(R (R Z6405 u19 19) u89 89),Z1130,Z1130⟩,⟨Z2156,(R (R Z7634 u35 35) u89 89),Z2156,Z2156⟩,(R Z3261 u119 119),Z5312⟩⟩,⟨⟨⟨Z336,Z5748,Z336,Z336⟩,⟨Z1484,(R Z6925 u75 75),Z1484,Z1484⟩,(R u112 Z2385 112),Z3661⟩,⟨⟨Z628,Z6036,Z628,Z628⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7245 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2679 u115 115),Z4767⟩,⟨⟨Z922,(R Z6254 u75 75),Z922,Z922⟩,⟨Z1972,(R (R Z7369 u35 35) u75 75),Z1972,Z1972⟩,Z3032,Z5123⟩,⟨⟨(R Z1196 u119 119),Z6492,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2184,(R Z7692 u89 89),Z2184,Z2184⟩,Z3337,Z5474⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5540,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6570 u35 35),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2260 48),(R Z7724 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3455⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5811,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1546 96),(R Z7037 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2456 48),Z3823⟩,⟨⟨Z693,(R Z6106 u75 75),Z693,Z693⟩,⟨(R Z1844 u52 52),(R (R Z7307 u19 19) u75 75),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2774,Z4858⟩,⟨⟨Z1036,Z6302,Z1036,Z1036⟩,⟨(R u48 Z2035 48),(R (R Z7438 u52 52) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3109,Z5211⟩⟩,⟨⟨⟨Z261,Z5618,Z261,Z261⟩,⟨Z1359,(R Z6656 u52 52),Z1359,Z1359⟩,⟨Z2326,(R Z7818 u52 52),Z2326,Z2326⟩,Z3522⟩,⟨⟨(R u66 Z502 66),Z5852,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u96 Z1600 96),(R Z7156 u59 59),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2482 112),Z3866⟩,⟨⟨Z737,Z6174,Z737,Z737⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7330 u19 19) u59 59) u75 75),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u55 (R u51 Z2804 51) 55),Z4971⟩,⟨⟨Z1095,Z6356,Z1095,Z1095⟩,⟨Z2110,(R Z7534 u35 35),Z2110,Z2110⟩,Z3181,Z5280⟩⟩,⟨⟨⟨Z293,Z5716,Z293,Z293⟩,⟨(R u96 Z1444 96),(R Z6818 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2343,Z3618⟩,⟨⟨Z591,Z5964,Z591,Z591⟩,⟨(R u96 Z1648 96),Z7195,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2558 113),Z4740⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6232,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1943,(R Z7354 u75 75),Z1943,Z1943⟩,(R (R Z2971 u50 50) u57 57),Z5064⟩,⟨⟨Z1143,(R (R Z6428 u19 19) u52 52),Z1143,Z1143⟩,⟨Z2165,(R (R Z7641 u59 59) u89 89),Z2165,Z2165⟩,(R u48 (R u32 Z3280 32) 48),Z5413⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5760,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1500,(R (R Z6930 u59 59) u75 75),Z1500,Z1500⟩,(R u112 Z2389 112),Z3670⟩,⟨⟨(R u9 Z637 9),Z6046,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1750,(R Z7262 u35 35),Z1750,Z1750⟩,(R u113 Z2724 113),Z4779⟩,⟨⟨Z927,(R Z6262 u75 75),Z927,Z927⟩,⟨Z1976,(R (R Z7375 u59 59) u75 75),Z1976,Z1976⟩,(R (R Z3049 u115 115) u121 121),Z5147⟩,⟨⟨(R u32 Z1209 32),(R Z6502 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2188,(R (R Z7698 u35 35) u89 89),Z2188,Z2188⟩,Z3375,Z5479⟩⟩⟩,⟨⟨⟨⟨Z159,Z5557,Z159,Z159⟩,⟨Z1316,Z6604,Z1316,Z1316⟩,⟨(R u112 Z2274 112),(R (R Z7739 u35 35) u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3463⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5815,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1556 96),(R Z7061 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2465 48),Z3830⟩,⟨⟨Z702,(R Z6118 u19 19),Z702,Z702⟩,⟨Z1848,(R Z7313 u75 75),Z1848,Z1848⟩,Z2779,Z4888⟩,⟨⟨Z1042,Z6310,Z1042,Z1042⟩,⟨(R u48 Z2047 48),(R (R Z7459 u35 35) u59 59),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3133,Z5227⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5625,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1404,Z6680,Z1404,Z1404⟩,Z2330,Z3533⟩,⟨⟨(R Z508 u73 73),Z5865,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1604 96),(R Z7176 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2487 112),Z3874⟩,⟨⟨Z742,Z6188,Z742,Z742⟩,⟨Z1900,(R Z7340 u75 75),Z1900,Z1900⟩,(R Z2866 u52 52),Z4993⟩,⟨⟨Z1114,Z6376,Z1114,Z1114⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7547,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3206,Z5293⟩⟩,⟨⟨⟨Z309,Z5724,Z309,Z309⟩,⟨(R u96 Z1452 96),(R (R Z6837 u59 59) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2352 48),Z3633⟩,⟨⟨(R Z616 u75 75),Z5992,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1652 96),(R Z7220 u19 19),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2671,Z4751⟩,⟨⟨Z883,(R Z6240 u75 75),Z883,Z883⟩,⟨Z1954,(R Z7359 u75 75),Z1954,Z1954⟩,Z2990,Z5073⟩,⟨⟨Z1147,(R Z6450 u89 89),Z1147,Z1147⟩,⟨Z2169,(R (R Z7658 u35 35) u59 59),Z2169,Z2169⟩,(R u112 (R u96 Z3306 96) 112),Z5427⟩⟩,⟨⟨⟨Z366,Z5788,Z366,Z366⟩,⟨Z1508,(R Z6973 u35 35),Z1508,Z1508⟩,(R u48 Z2404 48),Z3708⟩,⟨⟨Z660,Z6056,Z660,Z660⟩,⟨Z1755,(R Z7293 u75 75),Z1755,Z1755⟩,Z2734,Z4805⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6270 u52 52) u75 75),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u55 Z1997 55),(R (R Z7381 u59 59) u75 75),(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R (R Z3077 u52 52) u59 59),Z5163⟩,⟨⟨(R u32 Z1219 32),(R (R Z6512 u52 52) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2229,(R (R (R Z7703 u35 35) u59 59) u89 89),Z2229,Z2229⟩,Z3384,Z5499⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5506,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1236 96),(R Z6536 u35 35),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2240 u75 75),(R (R Z7710 u59 59) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3399⟩,⟨⟨Z403,Z5798,Z403,Z403⟩,⟨Z1516,(R (R Z6986 u52 52) u89 89),Z1516,Z1516⟩,(R u112 Z2429 112),Z3759⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6076,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7299 u75 75),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z2757 u50 50) u53 53),Z4829⟩,⟨⟨Z1016,(R Z6284 u75 75),Z1016,Z1016⟩,⟨Z2016,(R (R Z7387 u52 52) u75 75),Z2016,Z2016⟩,Z3093,Z5184⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5571,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1333,(R Z6624 u59 59),Z1333,Z1333⟩,⟨Z2303,(R (R (R Z7785 u35 35) u52 52) u59 59),Z2303,Z2303⟩,Z3496⟩,⟨⟨Z472,Z5832,Z472,Z472⟩,⟨(R u32 Z1573 32),(R Z7109 u35 35),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2475 112),Z3854⟩,⟨⟨Z716,Z6144,Z716,Z716⟩,⟨Z1858,(R (R (R Z7321 u19 19) u75 75) u89 89),Z1858,Z1858⟩,Z2785,Z4916⟩,⟨⟨Z1072,(R Z6328 u52 52),Z1072,Z1072⟩,⟨(R u112 Z2064 112),(R Z7517 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3153 u121 121),Z5263⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5652,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u32 Z1424 32),(R Z6710 u59 59),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2335,Z3575⟩,⟨⟨Z519,Z5874,Z519,Z519⟩,⟨(R u32 Z1628 32),(R Z7181 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2551 113),Z3879⟩,⟨⟨(R Z773 u75 75),Z6206,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7346 u75 75) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2891 u119 119),Z5025⟩,⟨⟨Z1127,Z6400,Z1127,Z1127⟩,⟨Z2150,(R (R Z7583 u19 19) u89 89),Z2150,Z2150⟩,(R u55 Z3225 55),Z5306⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5744,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1480,(R (R Z6921 u75 75) u89 89),Z1480,Z1480⟩,(R u112 Z2375 112),Z3656⟩,⟨⟨Z622,(R Z6024 u59 59),Z622,Z622⟩,⟨(R u96 Z1657 96),(R Z7241 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2676 u115 115),Z4760⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6248 u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1960,(R (R (R Z7364 u35 35) u52 52) u75 75),Z1960,Z1960⟩,(R Z2996 u121 121),Z5107⟩,⟨⟨Z1185,Z6476,Z1185,Z1185⟩,⟨Z2179,(R Z7689 u89 89),Z2179,Z2179⟩,Z3331,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5524,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1244 96),Z6560,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2254 48),(R (R Z7716 u59 59) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3451⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5805,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1533 32),(R (R Z7007 u35 35) u59 59),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2435 112),Z3764⟩,⟨⟨Z678,(R Z6096 u59 59),Z678,Z678⟩,⟨Z1818,(R Z7304 u75 75),Z1818,Z1818⟩,Z2770,Z4854⟩,⟨⟨Z1024,(R Z6292 u75 75),Z1024,Z1024⟩,⟨Z2025,(R (R Z7397 u59 59) u75 75),Z2025,Z2025⟩,Z3104,Z5189⟩⟩,⟨⟨⟨Z186,Z5600,Z186,Z186⟩,⟨(R Z1356 u89 89),Z6644,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2315,Z7798,Z2315,Z2315⟩,Z3517⟩,⟨⟨(R u66 Z499 66),Z5845,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u32 Z1580 32),(R Z7123 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2479 112),Z3862⟩,⟨⟨Z724,(R Z6164 u59 59),Z724,Z724⟩,⟨Z1869,(R (R (R Z7326 u19 19) u52 52) u75 75),Z1869,Z1869⟩,(R u55 Z2795 55),Z4953⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6344 u59 59),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u112 Z2071 112),(R Z7531 u35 35),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3158,Z5277⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5678,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u32 Z1431 32),(R Z6772 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2340,Z3615⟩,⟨⟨Z567,(R Z5930 u52 52),Z567,Z567⟩,⟨(R u96 Z1645 96),(R (R Z7186 u59 59) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2555 113),Z4733⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6216,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1934,(R (R (R Z7351 u59 59) u75 75) u89 89),Z1934,Z1934⟩,Z2959,Z5056⟩,⟨⟨Z1131,(R (R Z6406 u19 19) u89 89),Z1131,Z1131⟩,⟨Z2159,(R Z7636 u89 89),Z2159,Z2159⟩,(R Z3262 u119 119),Z5368⟩⟩,⟨⟨⟨Z346,Z5749,Z346,Z346⟩,⟨Z1485,(R (R Z6926 u52 52) u75 75),Z1485,Z1485⟩,(R u112 Z2386 112),Z3663⟩,⟨⟨(R u9 Z630 9),(R Z6038 u75 75),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7246 u59 59) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2712 113),Z4769⟩,⟨⟨(R u66 Z923 66),(R Z6256 u75 75),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1973,(R Z7370 u75 75),Z1973,Z1973⟩,Z3035,Z5139⟩,⟨⟨(R Z1198 u119 119),(R Z6494 u89 89),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2185,(R (R Z7695 u59 59) u89 89),Z2185,Z2185⟩,Z3339,Z5476⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5541,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1307,(R (R Z6580 u35 35) u52 52),Z1307,Z1307⟩,⟨(R u48 Z2261 48),(R (R Z7725 u59 59) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3456⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5812,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1547 96),(R Z7042 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2457 48),Z3827⟩,⟨⟨Z694,(R Z6108 u75 75),Z694,Z694⟩,⟨Z1845,(R (R Z7309 u75 75) u89 89),Z1845,Z1845⟩,Z2775,Z4874⟩,⟨⟨Z1037,Z6304,Z1037,Z1037⟩,⟨(R u48 Z2041 48),(R (R Z7442 u59 59) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3115,Z5213⟩⟩,⟨⟨⟨Z262,Z5621,Z262,Z262⟩,⟨Z1360,(R Z6664 u52 52),Z1360,Z1360⟩,⟨Z2327,(R Z7825 u59 59),Z2327,Z2327⟩,Z3524⟩,⟨⟨(R u66 Z503 66),Z5859,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u96 Z1601 96),(R Z7173 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2483 112),Z3868⟩,⟨⟨Z738,Z6178,Z738,Z738⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7332 u75 75) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u55 (R u51 Z2805 51) 55),Z4982⟩,⟨⟨Z1101,Z6362,Z1101,Z1101⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7536 u35 35),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3182,Z5281⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5720,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1445 96),(R (R Z6830 u35 35) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2344,Z3619⟩,⟨⟨(R Z612 u75 75),(R Z5966 u75 75),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1649 96),(R Z7204 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2574,Z4742⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6234 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1948,(R Z7355 u75 75),Z1948,Z1948⟩,Z2984,Z5065⟩,⟨⟨Z1144,(R Z6440 u19 19),Z1144,Z1144⟩,⟨Z2166,(R Z7643 u35 35),Z2166,Z2166⟩,(R u48 (R u32 Z3283 32) 48),Z5414⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5769,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1501,(R Z6931 u75 75),Z1501,Z1501⟩,(R u112 Z2390 112),Z3672⟩,⟨⟨Z647,Z6048,Z647,Z647⟩,⟨(R u66 Z1751 66),(R (R Z7263 u35 35) u59 59),(R u66 Z1751 66),(R u66 Z1751 66)⟩,(R u113 Z2725 113),Z4799⟩,⟨⟨(R Z931 u81 81),(R Z6264 u75 75),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1977,(R (R Z7377 u52 52) u75 75),Z1977,Z1977⟩,(R (R Z3051 u115 115) u121 121),Z5158⟩,⟨⟨(R u32 Z1215 32),(R Z6504 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2217,(R (R (R Z7699 u35 35) u52 52) u89 89),Z2217,Z2217⟩,Z3378,Z5480⟩⟩⟩,⟨⟨⟨⟨Z160,Z5558,Z160,Z160⟩,⟨Z1317,(R Z6608 u52 52),Z1317,Z1317⟩,⟨(R u112 Z2279 112),Z7741,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3467⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5816,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1558 96),(R Z7065 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2471 48),Z3831⟩,⟨⟨Z703,(R Z6120 u19 19),Z703,Z703⟩,⟨Z1850,(R (R Z7314 u52 52) u75 75),Z1850,Z1850⟩,Z2780,Z4900⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6318,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2048 48),(R (R Z7490 u19 19) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3135,Z5230⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5631,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z6684 u59 59),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,Z2331,Z3553⟩,⟨⟨(R u9 Z513 9),Z5869,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1605 96),(R (R Z7177 u75 75) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2507 113),Z3875⟩,⟨⟨Z747,(R Z6190 u89 89),Z747,Z747⟩,⟨Z1905,(R (R Z7341 u59 59) u75 75),Z1905,Z1905⟩,Z2878,Z5007⟩,⟨⟨Z1119,(R Z6380 u52 52),Z1119,Z1119⟩,⟨Z2136,(R (R Z7567 u19 19) u89 89),Z2136,Z2136⟩,Z3207,Z5298⟩⟩,⟨⟨⟨Z310,Z5727,Z310,Z310⟩,⟨(R u96 Z1456 96),(R (R Z6854 u35 35) u59 59),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2361 48),Z3635⟩,⟨⟨Z617,Z6004,Z617,Z617⟩,⟨(R u96 Z1653 96),(R Z7227 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2672,Z4753⟩,⟨⟨Z894,(R (R Z6241 u19 19) u75 75),Z894,Z894⟩,⟨Z1955,(R (R Z7360 u59 59) u75 75),Z1955,Z1955⟩,Z2991,Z5093⟩,⟨⟨Z1148,(R Z6452 u89 89),Z1148,Z1148⟩,⟨Z2170,Z7660,Z2170,Z2170⟩,(R u112 (R u96 Z3309 96) 112),Z5429⟩⟩,⟨⟨⟨Z377,Z5791,Z377,Z377⟩,⟨Z1512,Z6975,Z1512,Z1512⟩,(R u48 Z2405 48),Z3710⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6058 u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u66 Z1756 66),(R (R Z7294 u19 19) u75 75),(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2748,Z4812⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6272 u52 52) u75 75),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2004,(R Z7382 u75 75),Z2004,Z2004⟩,(R Z3078 u52 52),Z5164⟩,⟨⟨(R u32 Z1221 32),(R Z6516 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2232,(R (R Z7704 u35 35) u89 89),Z2232,Z2232⟩,Z3392,Z5501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5508,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1238 96),Z6544,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2241 u75 75),(R (R Z7712 u52 52) u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3433⟩,⟨⟨Z404,Z5799,Z404,Z404⟩,⟨(R u32 Z1522 32),(R Z6987 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2432 112),Z3760⟩,⟨⟨Z671,(R Z6080 u52 52),Z671,Z671⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7300 u75 75),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z2759 u50 50) u53 53),Z4831⟩,⟨⟨Z1017,(R (R Z6286 u59 59) u75 75),Z1017,Z1017⟩,⟨Z2018,(R Z7389 u75 75),Z2018,Z2018⟩,Z3099,Z5185⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5582,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1353,Z6628,Z1353,Z1353⟩,⟨Z2312,(R (R Z7789 u35 35) u59 59),Z2312,Z2312⟩,Z3510⟩,⟨⟨Z475,Z5833,Z475,Z475⟩,⟨(R u32 Z1574 32),(R (R Z7119 u35 35) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2476 112),Z3859⟩,⟨⟨Z720,(R Z6148 u52 52),Z720,Z720⟩,⟨Z1860,(R (R Z7322 u19 19) u75 75),Z1860,Z1860⟩,Z2786,Z4919⟩,⟨⟨Z1077,Z6332,Z1077,Z1077⟩,⟨(R u112 Z2065 112),(R (R Z7520 u59 59) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3154 u121 121),Z5266⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5658,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 Z1425 32),(R Z6712 u59 59),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2336,Z3589⟩,⟨⟨Z522,Z5879,Z522,Z522⟩,⟨(R u32 Z1642 32),(R (R Z7182 u52 52) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2552 113),Z3880⟩,⟨⟨(R Z775 u75 75),Z6208,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1924,(R (R (R Z7347 u52 52) u75 75) u89 89),Z1924,Z1924⟩,Z2892,Z5027⟩,⟨⟨Z1128,(R Z6402 u19 19),Z1128,Z1128⟩,⟨Z2153,(R (R Z7585 u19 19) u89 89),Z2153,Z2153⟩,(R u55 Z3226 55),Z5308⟩⟩,⟨⟨⟨Z334,Z5745,Z334,Z334⟩,⟨Z1482,(R Z6922 u75 75),Z1482,Z1482⟩,(R u112 Z2376 112),Z3658⟩,⟨⟨(R u9 Z624 9),Z6028,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1658 96),(R (R Z7242 u52 52) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2677 u115 115),Z4761⟩,⟨⟨Z920,(R (R Z6250 u75 75) u89 89),Z920,Z920⟩,⟨Z1967,(R (R Z7365 u35 35) u75 75),Z1967,Z1967⟩,(R Z2997 u121 121),Z5118⟩,⟨⟨Z1186,Z6484,Z1186,Z1186⟩,⟨Z2182,(R Z7690 u89 89),Z2182,Z2182⟩,Z3333,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5537,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u96 Z1245 96),(R Z6564 u59 59),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2255 48),(R Z7717 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3452⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5807,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1534 32),Z7017,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2436 112),Z3813⟩,⟨⟨Z679,Z6100,Z679,Z679⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z7305 u59 59) u75 75),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,Z2771,Z4855⟩,⟨⟨Z1025,Z6294,Z1025,Z1025⟩,⟨(R Z2027 u119 119),(R (R Z7435 u35 35) u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3105,Z5192⟩⟩,⟨⟨⟨Z187,Z5603,Z187,Z187⟩,⟨(R Z1357 u89 89),(R Z6648 u59 59),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2318,(R Z7801 u59 59),Z2318,Z2318⟩,Z3519⟩,⟨⟨(R u66 Z500 66),Z5846,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u32 Z1582 32),(R (R Z7126 u59 59) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2480 112),Z3863⟩,⟨⟨Z735,(R Z6170 u75 75),Z735,Z735⟩,⟨Z1870,(R (R Z7327 u19 19) u75 75),Z1870,Z1870⟩,(R u55 Z2796 55),Z4957⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6346,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u112 Z2073 112),(R Z7532 u35 35),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3163,Z5278⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5707,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u32 Z1432 32),(R Z6776 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2341,Z3616⟩,⟨⟨Z588,Z5956,Z588,Z588⟩,⟨(R u96 Z1646 96),(R Z7187 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2556 113),Z4734⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6224,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1937,(R (R Z7352 u75 75) u89 89),Z1937,Z1937⟩,Z2962,Z5058⟩,⟨⟨Z1140,(R (R Z6407 u19 19) u89 89),Z1140,Z1140⟩,⟨Z2162,(R (R Z7637 u52 52) u89 89),Z2162,Z2162⟩,Z3264,Z5372⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5751,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1486,(R Z6927 u75 75),Z1486,Z1486⟩,(R u112 Z2387 112),Z3665⟩,⟨⟨(R u9 Z631 9),(R Z6040 u75 75),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7247 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2713 113),Z4773⟩,⟨⟨(R u66 Z925 66),(R (R Z6258 u35 35) u75 75),(R u66 Z925 66),(R u66 Z925 66)⟩,⟨Z1974,(R (R Z7371 u52 52) u75 75),Z1974,Z1974⟩,(R (R Z3046 u115 115) u121 121),Z5143⟩,⟨⟨(R Z1199 u119 119),(R Z6496 u89 89),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2186,(R Z7696 u89 89),Z2186,Z2186⟩,Z3341,Z5477⟩⟩⟩,⟨⟨⟨⟨Z141,Z5554,Z141,Z141⟩,⟨Z1314,(R Z6592 u35 35),Z1314,Z1314⟩,⟨(R u112 Z2269 112),(R (R Z7730 u59 59) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5813,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1548 96),(R (R Z7057 u75 75) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2458 48),Z3828⟩,⟨⟨Z695,Z6110,Z695,Z695⟩,⟨Z1846,(R Z7310 u75 75),Z1846,Z1846⟩,Z2776,Z4875⟩,⟨⟨Z1040,(R Z6306 u89 89),Z1040,Z1040⟩,⟨(R u48 Z2044 48),(R Z7454 u35 35),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3121,Z5217⟩⟩,⟨⟨⟨Z263,Z5623,Z263,Z263⟩,⟨(R (R Z1385 u19 19) u59 59),(R (R Z6668 u52 52) u59 59),(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,Z2328,Z3525⟩,⟨⟨Z504,Z5862,Z504,Z504⟩,⟨(R u96 Z1602 96),(R Z7174 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2484 112),Z3871⟩,⟨⟨Z739,Z6180,Z739,Z739⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7334 u35 35) u75 75),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u55 (R u51 Z2806 51) 55),Z4984⟩,⟨⟨Z1102,Z6364,Z1102,Z1102⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7537 u35 35) u59 59),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3184,Z5283⟩⟩,⟨⟨⟨Z300,Z5721,Z300,Z300⟩,⟨(R u96 Z1446 96),(R Z6832 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2345,Z3620⟩,⟨⟨(R Z613 u75 75),(R Z5968 u75 75),(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1650 96),(R Z7206 u35 35),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2669,Z4744⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6236 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1950,(R (R Z7356 u52 52) u75 75),Z1950,Z1950⟩,Z2985,Z5068⟩,⟨⟨Z1145,(R (R Z6444 u19 19) u59 59),Z1145,Z1145⟩,⟨Z2167,Z7645,Z2167,Z2167⟩,(R u48 (R u32 Z3284 32) 48),Z5417⟩⟩,⟨⟨⟨Z353,Z5784,Z353,Z353⟩,⟨Z1502,Z6952,Z1502,Z1502⟩,(R u48 Z2402 48),Z3675⟩,⟨⟨Z648,(R Z6050 u19 19),Z648,Z648⟩,⟨(R u66 Z1753 66),Z7265,(R u66 Z1753 66),(R u66 Z1753 66)⟩,(R u113 Z2726 113),Z4802⟩,⟨⟨Z967,(R Z6266 u75 75),Z967,Z967⟩,⟨Z1992,(R Z7378 u75 75),Z1992,Z1992⟩,Z3052,Z5160⟩,⟨⟨(R u32 Z1216 32),(R Z6506 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2223,(R (R Z7700 u35 35) u89 89),Z2223,Z2223⟩,Z3380,Z5483⟩⟩⟩,⟨⟨⟨⟨Z161,Z5559,Z161,Z161⟩,⟨Z1322,Z6612,Z1322,Z1322⟩,⟨(R u112 Z2285 112),(R Z7746 u59 59),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3488⟩,⟨⟨Z459,Z5819,Z459,Z459⟩,⟨(R u96 Z1559 96),(R Z7067 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2472 112),Z3832⟩,⟨⟨Z704,(R Z6126 u89 89),Z704,Z704⟩,⟨Z1852,(R Z7315 u75 75),Z1852,Z1852⟩,Z2781,Z4903⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6322,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2050 48),Z7505,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3139,Z5242⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5634,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1409 u75 75) u89 89),Z6688,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,Z2332,Z3557⟩,⟨⟨(R u9 Z515 9),Z5870,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1606 96),(R Z7178 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3876⟩,⟨⟨Z748,(R Z6192 u89 89),Z748,Z748⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7343 u75 75) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2885,Z5010⟩,⟨⟨Z1121,Z6384,Z1121,Z1121⟩,⟨Z2144,(R (R Z7578 u19 19) u89 89),Z2144,Z2144⟩,Z3208,Z5303⟩⟩,⟨⟨⟨Z320,Z5728,Z320,Z320⟩,⟨(R u96 Z1457 96),Z6856,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2362 48),Z3637⟩,⟨⟨Z618,(R Z6008 u52 52),Z618,Z618⟩,⟨(R u96 Z1654 96),(R Z7238 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2673,Z4754⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z6242 u19 19) u75 75),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1956,(R Z7361 u75 75),Z1956,Z1956⟩,(R Z2993 u121 121),Z5098⟩,⟨⟨(R u55 Z1164 55),Z6456,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z2171,Z7662,Z2171,Z2171⟩,(R u112 (R u96 Z3310 96) 112),Z5434⟩⟩,⟨⟨⟨Z378,Z5792,Z378,Z378⟩,⟨(R Z1513 u89 89),(R (R Z6983 u35 35) u89 89),(R Z1513 u89 89),(R Z1513 u89 89)⟩,(R u48 Z2407 48),Z3733⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6062,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u66 Z1757 66),(R (R Z7296 u75 75) u89 89),(R u66 Z1757 66),(R u66 Z1757 66)⟩,Z2749,Z4818⟩,⟨⟨Z989,(R Z6274 u75 75),Z989,Z989⟩,⟨Z2007,(R (R Z7383 u52 52) u75 75),Z2007,Z2007⟩,Z3080,Z5167⟩,⟨⟨(R u96 Z1229 96),(R Z6524 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2237 u75 75),(R Z7705 u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3394,Z5503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20713 ok20713)
