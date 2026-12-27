import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s17432 : Store4 := (node (node (node (node (node (node (lf 1597573) (lf 1126010968322555978) (lf 1597573) (lf 1597573)) (lf 135802102669479) (lf 14967070931) (lf 3408225)) (node (node (lf 79724190736521) (lf 7231871352502177021966) (lf 79724190736521) (lf 79724190736521)) (lf 16980091053) (lf 15369543845) (lf 7379535378184181071888)) (node (node (lf 12684861581) (lf 8707755006783841157158) (lf 12684861581) (lf 12684861581)) (lf 12101460473106039078920) (lf 9298262528114529304756) (lf 9371909859828724056118)) (node (lf 130304812884109) (lf 185823505580115) (lf 3350935) (lf 725162012908371982))) (node (node (node (lf 110510650499205) (lf 9076545756577952743432) (lf 110510650499205) (lf 110510650499205)) (lf 9076653868811560468630) (lf 14832853149) (lf 3408249)) (node (node (lf 14295670941) (lf 7453376396575170412558) (lf 14295670941) (lf 14295670941)) (lf 17114325151) (lf 68726792233005) (lf 9371900836136794882072)) (node (node (lf 1315079681447624741) (lf 7748524321546269409330) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1679437) (lf 13872528070710125068344) (lf 9371909876321398472788)) (node (lf 7583703081) (lf 14832804037) (lf 3440925) (lf 1157540562485264398))) (node (node (node (lf 24740957921293) (lf 7231871351402665394188) (lf 24740957921293) (lf 24740957921293)) (lf 16711622825) (lf 17114587295) (lf 981891931351760920)) (node (node (lf 100066162573463) (lf 9002758787979561713686) (lf 100066162573463) (lf 100066162573463)) (lf 2105529) (lf 17047339182) (lf 7379481342685233922078)) (node (node (lf 12215189671) (lf 8707809067571555745862) (lf 12215189671) (lf 12215189671)) (lf 130306960629901) (lf 1144052860663513274) (lf 1157502079175065608)) (node (lf 168229171806259) (lf 135804116164759) (lf 3326259) (lf 1157532867514368038))) (node (node (node (lf 3154255887) (lf 7748542315054057996300) (lf 3154255887) (lf 3154255887)) (lf 16845856947) (lf 2105553) (lf 5829855753602429288464)) (node (node (lf 14698373279) (lf 7453376408669798318116) (lf 14698373279) (lf 14698373279)) (lf 117111478853765) (lf 16846315731) (lf 9298077842039919706156)) (node (lf 1523884) (lf 8191291231262545068174) (lf 17114816759) (lf 1157516373094875148)) (node (lf 134702591025317) (lf 16711885015) (lf 3211591) (lf 1107983375673507890)))) (node (node (node (node (lf 13221568645) (lf 1108000967859552338) (lf 13221568645) (lf 13221568645)) (lf 135802505322675) (lf 14698569931) (lf 3342701)) (node (node (lf 114908697043081) (lf 8707610878401625505806) (lf 114908697043081) (lf 114908697043081)) (lf 4228309023) (lf 16711983305) (lf 9371900831738748370960)) (node (node (lf 14966579343) (lf 8707773021182350671910) (lf 14966579343) (lf 14966579343)) (lf 14564270279) (lf 66528440148023) (lf 9371900854828492554298)) (node (lf 1450159) (lf 1089988771796639938) (lf 3514795) (lf 747686058359308302))) (node (node (node (lf 110512261243017) (lf 6124958620587021942796) (lf 110512261243017) (lf 110512261243017)) (lf 8120639541) (lf 14832738461) (lf 3506553)) (node (node (lf 116560313417880) (lf 9076689875064563744782) (lf 116560313417880) (lf 116560313417880)) (lf 466993) (lf 139104127393965) (lf 7379409283991684235292)) (node (node (lf 99517413531813) (lf 9224263847445717893170) (lf 99517413531813) (lf 99517413531813)) (lf 59928551661581) (lf 16712114361) (lf 9372081013107238862932)) (node (lf 11879702673) (lf 1761367) (lf 3227941) (lf 1107974028549603342))) (node (node (node (lf 95118293082253) (lf 8707610877302113878028) (lf 95118293082253) (lf 95118293082253)) (lf 12685107379) (lf 1827037) (lf 981891931620196380)) (node (node (lf 10330573028833030774806) (lf 9076689879462610255894) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 9445588753034933305504) (lf 13577380161132188794928) (lf 7600878300367170224158)) (node (node (lf 10920724719606218145800) (lf 9076861042636729712710) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8707854109071898083468) (lf 2072701) (lf 1157533965012746248)) (node (lf 133053122248883) (lf 9076798002144061571222) (lf 3350935) (lf 1157536166049300518))) (node (node (node (lf 5301854223) (lf 7231799294908138962958) (lf 5301854223) (lf 5301854223)) (lf 4094074909) (lf 1876163) (lf 7379400270195359711248)) (node (node (lf 14631256222) (lf 7453286337776762372134) (lf 14631256222) (lf 14631256222)) (lf 8412670172895966150788) (lf 2007157) (lf 9372080992216517935150)) (node (lf 59927477723149) (lf 14027448525) (lf 140204310257855) (lf 1157532865769537548)) (node (lf 16443154597) (lf 14564368537) (lf 3162443) (lf 1157560357318737988)))) (node (node (node (node (lf 1351813) (lf 1157562559026380908) (lf 1351813) (lf 1351813)) (lf 135802505322663) (lf 6241869901) (lf 3457393)) (node (node (lf 10537345157) (lf 7305712371992677990414) (lf 10537345157) (lf 10537345157)) (lf 12819325103) (lf 136355549839528) (lf 7895909108658213191704)) (node (node (lf 270361) (lf 9002956955159259398182) (lf 270361) (lf 270361)) (lf 13490495625) (lf 1117028513516011702) (lf 9371900864724097204300)) (node (lf 12819226767) (lf 64327135158341) (lf 3440913) (lf 1157532865903755278))) (node (node (node (lf 900812294652502148) (lf 7748272099076415275020) (lf 900812294652502148) (lf 900812294652502148)) (lf 12416639157) (lf 14967070927) (lf 3244411)) (node (node (lf 30238650343447) (lf 9076707889463073259534) (lf 30238650343447) (lf 30238650343447)) (lf 1564833) (lf 1135039063399170220) (lf 7379517370382741323804)) (node (node (lf 1026915284316102788) (lf 9002902928456405270596) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 121509793849541) (lf 1702428837122097210) (lf 9372063014101892137072)) (node (lf 16174686381) (lf 65426780905495) (lf 3162407) (lf 1157560354231730198))) (node (node (node (lf 774704907479523460) (lf 7305712370893166362636) (lf 774704907479523460) (lf 774704907479523460)) (lf 16845873339) (lf 1826977) (lf 1144026468625399884)) (node (node (lf 12416393367) (lf 7453232293481722200100) (lf 12416393367) (lf 12416393367)) (lf 1728707) (lf 16175177905) (lf 9371900839435329765406)) (node (lf 12416524453) (lf 14027448463) (lf 114852675792886373586534460) (lf 1157559253780561928)) (node (lf 64324987412517) (lf 5973401673) (lf 3522881) (lf 1157559255793827878))) (node (node (node (lf 95668115996815) (lf 7305649321597894688782) (lf 95668115996815) (lf 95668115996815)) (lf 12685107381) (lf 2007269) (lf 7895918111459421437968)) (node (node (lf 10478164998020239958028) (lf 7305793449980110340134) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 118211393167559) (lf 1675407239156768852) (lf 9371864822732938641460)) (node (lf 12684992677) (lf 16174948557) (lf 1056889) (lf 1157536164304470028)) (node (lf 34638307680295) (lf 67626341195859) (lf 3227987) (lf 1157540566243360838)))) (node (node (node (node (lf 22541666230281) (lf 7453124191697502322696) (lf 22541666230281) (lf 22541666230281)) (lf 9076653869361651925158) (lf 8389369885) (lf 3277173)) (node (node (lf 14295441541) (lf 7305793436785970806798) (lf 14295441541) (lf 14295441541)) (lf 12819292319) (lf 1941613) (lf 7895918115857467949080)) (node (node (lf 1319065) (lf 9076897053841562697766) (lf 1319065) (lf 1319065)) (lf 120410416455883) (lf 66528440393785) (lf 9298276018015710412876)) (node (lf 11745419407) (lf 134704738771141) (lf 3424537) (lf 909815644944941070))) (node (node (node (lf 614415) (lf 6125057699778824273932) (lf 614415) (lf 614415)) (lf 12416622761) (lf 17114587351) (lf 3506557)) (node (node (lf 100615985504407) (lf 7305658333195195957270) (lf 100615985504407) (lf 100615985504407)) (lf 1548449) (lf 17047617742) (lf 9372026939125384740892)) (node (node (lf 30239724216359) (lf 8707773038774536716358) (lf 30239724216359) (lf 30239724216359)) (lf 121509793849485) (lf 139105067032763) (lf 141300532297761)) (node (lf 1466419) (lf 135804250415255) (lf 3162419) (lf 909817295487451172))) (node (node (node (lf 918828892453707908) (lf 7453376395475658784780) (lf 918828892453707908) (lf 918828892453707908)) (lf 16845889723) (lf 1810593) (lf 1135039060579942512)) (node (node (lf 7969822190145161576584) (lf 9076545771971115532324) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 178126521434181) (lf 16443662515) (lf 9298086847040151207976)) (node (lf 6789194545579406164104) (lf 13893197967) (lf 9445872510601273245884) (lf 725162012774154252)) (node (lf 12148170917) (lf 8120901705) (lf 3227973) (lf 891810593559330866))) (node (node (node (lf 1187857) (lf 9002749776382260445198) (lf 1187857) (lf 1187857)) (lf 12685058221) (lf 15906676933) (lf 7379508356586416799760)) (node (node (lf 1810589) (lf 9076680881059448520742) (lf 1810589) (lf 1810589)) (lf 1646665) (lf 9298276040563618513108) (lf 9371846809433940754486)) (node (lf 15906349229) (lf 1728595) (lf 2105593) (lf 1098966829160628236)) (node (lf 65424633258007) (lf 138003542139091) (lf 3391829) (lf 1157562556476244038))))) (node (node (node (node (node (lf 1589380) (lf 1062964971585765458) (lf 1589380) (lf 1589380)) (lf 135802102669463) (lf 14967070923) (lf 3473761)) (node (node (lf 97316511015053) (lf 7305658328797149446158) (lf 97316511015053) (lf 97316511015053)) (lf 16980091037) (lf 974919) (lf 7822320286348798918672)) (node (node (lf 10671546511) (lf 9002902911963730853926) (lf 10671546511) (lf 10671546511)) (lf 119310502125765) (lf 9298276040562678857908) (lf 9372026953419035902006)) (node (lf 8707709976289488437388) (lf 185823505596499) (lf 3416479) (lf 1157507577135939598))) (node (node (node (lf 110512261111941) (lf 7305712368694143107080) (lf 110512261111941) (lf 110512261111941)) (lf 1515577) (lf 14832804045) (lf 3424633)) (node (node (lf 14295670917) (lf 7748524301755060109326) (lf 14295670917) (lf 14295670917)) (lf 9371806279240076607646) (lf 1639378441600868428) (lf 9371909843336049639448)) (node (node (lf 160531650773029) (lf 8707755013380910923826) (lf 160531650773029) (lf 160531650773029)) (lf 59928551710789) (lf 16712130805) (lf 9371927890719907987540)) (node (lf 7583703057) (lf 16443482325) (lf 3490077) (lf 1157554856136638478))) (node (node (node (lf 42333143965709) (lf 7305658327697637818380) (lf 42333143965709) (lf 42333143965709)) (lf 16711622809) (lf 761945) (lf 878294296783290396)) (node (node (lf 117658348617879) (lf 9076545764274534137878) (lf 117658348617879) (lf 117658348617879)) (lf 1450145) (lf 1974385) (lf 7895990176750040891422)) (node (node (lf 12215238823) (lf 9002956972751445442630) (lf 12215238823) (lf 12215238823)) (lf 8707854109071898132676) (lf 1144052860663316666) (lf 1157503178686709768)) (node (lf 102816619602099) (lf 135804116066455) (lf 3391797) (lf 891803996489564198))) (node (node (node (lf 5301739535) (lf 9002920912068589207564) (lf 5301739535) (lf 5301739535)) (lf 2056379) (lf 1712289) (lf 7379382255796850196496)) (node (node (lf 12483543196) (lf 7748524313849688014884) (lf 12483543196) (lf 12483543196)) (lf 8412670172896167502018) (lf 16846315699) (lf 9371864818334892130348)) (node (lf 1523886) (lf 5436448841) (lf 17114816735) (lf 801729253753634828)) (node (lf 16443187381) (lf 14564384921) (lf 3408201) (lf 1157560356110778418)))) (node (node (node (node (lf 1155205) (lf 1126015366369067090) (lf 1155205) (lf 1155205)) (lf 100617327796375) (lf 16846119123) (lf 3285391)) (node (node (lf 7674638256168252850316) (lf 9002758783581515202574) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8523341879) (lf 15369576617) (lf 9372026932528314974224)) (node (node (lf 8191210140627843072142) (lf 9002920926362240368678) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13490512009) (lf 135805995245751) (lf 9372080998813587701818)) (node (lf 11879702671) (lf 1089990970819895490) (lf 3211529) (lf 1157516373229092878))) (node (node (node (lf 756688309946753156) (lf 6567680478356856487948) (lf 756688309946753156) (lf 756688309946753156)) (lf 3825541145) (lf 16980353181) (lf 3187075)) (node (node (lf 116560313385092) (lf 9224263827654508593166) (lf 116560313385092) (lf 116560313385092)) (lf 96718788214909369626001440) (lf 1135039063399366860) (lf 7895918118056491204636)) (node (node (lf 95119098552453) (lf 9076707909254282559538) (lf 95119098552453) (lf 95119098552453)) (lf 114912724082885) (lf 9445854497302812229816) (lf 9372026971011221946454)) (node (lf 16174686383) (lf 65426781003847) (lf 3260709) (lf 1125988427059118094))) (node (node (node (lf 112711552868493) (lf 9002758782482003574796) (lf 112711552868493) (lf 112711552868493)) (lf 12685107379) (lf 1827033) (lf 963877534855512118)) (node (node (lf 84628054252200188107210760) (lf 9076707893861119770646) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1614019) (lf 1974509) (lf 7896107270340352737310)) (node (node (lf 11342766245) (lf 9076897071433748742214) (lf 11342766245) (lf 11342766245)) (lf 1695823) (lf 68727732084845) (lf 945844441561317384)) (node (lf 133053390684339) (lf 9076770979996205891734) (lf 3375425) (lf 945847192018108454))) (node (node (node (lf 96217938927759) (lf 9076473702282449567758) (lf 96217938927759) (lf 96217938927759)) (lf 8389107765) (lf 1990851) (lf 9371648630159615164432)) (node (node (lf 1286173) (lf 9002812839971183280166) (lf 1286173) (lf 1286173)) (lf 1630279) (lf 68727597867093) (lf 9371765743541136310324)) (node (lf 11879686309) (lf 14027448521) (lf 9445881521099733975230) (lf 891801246301208588)) (node (lf 9002857885867424759972) (lf 16711885001) (lf 3244363) (lf 909835987185123398)))) (node (node (node (node (lf 1613957) (lf 5239505895649074839560) (lf 1613957) (lf 1613957)) (lf 135802505322647) (lf 8389369947) (lf 3482023)) (node (node (lf 12147990681) (lf 7453286324582622838798) (lf 12147990681) (lf 12147990681)) (lf 12819325087) (lf 131956697792680) (lf 9371648634557661675544)) (node (node (lf 270353) (lf 9076743931454231822374) (lf 270353) (lf 270353)) (lf 7969930299079227113608) (lf 1144050661371592886) (lf 9298122895628379537484)) (node (lf 1564847) (lf 12544308438262711230532) (lf 3490065) (lf 891801246435426318))) (node (node (node (lf 900812294652559497) (lf 9002650696090946486284) (lf 900812294652559497) (lf 900812294652559497)) (lf 12416639145) (lf 17114587355) (lf 3342715)) (node (node (lf 47830836387863) (lf 6125057705276382412822) (lf 47830836387863) (lf 47830836387863)) (lf 2105535) (lf 17114734767) (lf 9371765730346996776988)) (node (node (lf 1026919682362613892) (lf 9076689904751377694788) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 130305886871749) (lf 1702429936633724986) (lf 9372081028500401651824)) (node (lf 11879653521) (lf 119311441748167) (lf 3211559) (lf 1157516374705487908))) (node (node (node (lf 918820095555379332) (lf 7453286323483111211020) (lf 918820095555379332) (lf 918820095555379332)) (lf 16845873339) (lf 1810649) (lf 1144031966183538774)) (node (node (lf 101715094462601) (lf 7748380198661611896868) (lf 101715094462601) (lf 101715094462601)) (lf 1613893) (lf 16577896691) (lf 9372080983420424912926)) (node (lf 11342749833) (lf 13893198023) (lf 9445872513900345131196) (lf 1157560353292206088)) (node (lf 11363716799950966136868) (lf 8120901719) (lf 3547567) (lf 1157560355305472038))) (node (node (node (lf 113260302041231) (lf 7453223274187839537166) (lf 113260302041231) (lf 113260302041231)) (lf 12685107373) (lf 1876165) (lf 7379454313390888255504)) (node (node (lf 10478164998020239958028) (lf 7453367402570055188518) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 113263121064130) (lf 1675405039931916340) (lf 9371900851529957670964)) (node (lf 11611185293) (lf 14027432081) (lf 1056881) (lf 945844441829752844)) (node (lf 34638307680279) (lf 67626072694859) (lf 3277139) (lf 1157554859894734918)))) (node (node (node (node (lf 40133852274697) (lf 6125057697579801018376) (lf 40133852274697) (lf 40133852274697)) (lf 9076653869361651925142) (lf 14832853205) (lf 3309941)) (node (node (lf 14295670937) (lf 7453367389375915655182) (lf 14295670937) (lf 14295670937)) (lf 17114325175) (lf 68727060930637) (lf 7379454317788934766616)) (node (node (lf 1319057) (lf 9224471006431507546150) (lf 1319057) (lf 1319057)) (lf 113263389532354) (lf 66528305946681) (lf 9372062994310682837068)) (node (lf 12819226767) (lf 14564368581) (lf 3473689) (lf 909805198712061966))) (node (node (node (lf 1155085) (lf 7305649320498383061004) (lf 1155085) (lf 1155085)) (lf 12416622745) (lf 14967038111) (lf 3359103)) (node (node (lf 118208171548823) (lf 7453232285785140805654) (lf 118208171548823) (lf 118208171548823)) (lf 2105533) (lf 17047617710) (lf 9372062967922403770396)) (node (node (lf 1324087980348211239) (lf 9002920943954426413126) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 130305886871693) (lf 140204578660539) (lf 141303082745889)) (node (lf 1378133375436881971) (lf 122609976631495) (lf 3195187) (lf 945846092506480676))) (node (node (node (lf 7527046286980976582788) (lf 7748524300655548481548) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 16845889723) (lf 1777873) (lf 1144046259834699888)) (node (node (lf 12550660253) (lf 9224119724561060380708) (lf 12550660253) (lf 12550660253)) (lf 178126521466949) (lf 16846348531) (lf 9372026945722454507560)) (node (lf 12550791341) (lf 14966972615) (lf 2089087) (lf 738678858970333196)) (node (lf 134702322573477) (lf 8120901657) (lf 3260741) (lf 1157533967831318578))) (node (node (node (lf 9346855575561) (lf 9076536752677232869390) (lf 9346855575561) (lf 9346855575561)) (lf 12685058205) (lf 15906676901) (lf 7379517363785671557136)) (node (node (lf 12684861581) (lf 9224254833649393369126) (lf 12684861581) (lf 12684861581)) (lf 40136939708425) (lf 9298276040563618513076) (lf 9298077847537477845046)) (node (lf 15906218125) (lf 50033618231379) (lf 2105585) (lf 1157559254048997388)) (node (lf 93694038668630720082395158) (lf 14832853203) (lf 3424597) (lf 945866983227408458))))) (node (node (node (node (node (lf 9463472261) (lf 1157554860700041298) (lf 9463472261) (lf 9463472261)) (lf 105015642841255) (lf 16846151899) (lf 3514795)) (node (node (lf 114908697059469) (lf 7453232281387094294542) (lf 114908697059469) (lf 114908697059469)) (lf 1564735) (lf 974887) (lf 9298077826646756917264)) (node (node (lf 12819095703) (lf 9076689888258703278118) (lf 12819095703) (lf 12819095703)) (lf 13490512069) (lf 2023543) (lf 9372062982216054931510)) (node (lf 1433647) (lf 133605361377491) (lf 3449251) (lf 738678859104550926))) (node (node (node (lf 110511187435657) (lf 5534662810227242549260) (lf 110511187435657) (lf 110511187435657)) (lf 3825655833) (lf 16980353237) (lf 3449251)) (node (node (lf 98966516727940) (lf 8707754993589701623822) (lf 98966516727940) (lf 98966516727940)) (lf 516157) (lf 1639371844329504812) (lf 9372026936926361485336)) (node (node (lf 160532187643941) (lf 9002902918560800620594) (lf 160532187643941) (lf 160532187643941)) (lf 42336231399437) (lf 136905775554745) (lf 9372026969911710318676)) (node (lf 11879702701) (lf 16443416773) (lf 3178789) (lf 1098966829294845966))) (node (node (node (lf 42334217707533) (lf 7453232280287582666764) (lf 42334217707533) (lf 42334217707533)) (lf 9150418326558640242840) (lf 729169) (lf 878297595318222876)) (node (node (lf 117659959230615) (lf 9224119716864478986262) (lf 117659959230615) (lf 117659959230615)) (lf 2105521) (lf 1657395039200706608) (lf 7379508364282998194206)) (node (node (lf 1384489) (lf 9076743949046417866822) (lf 1384489) (lf 1384489)) (lf 8117504253868195217548) (lf 1135045111048782010) (lf 1157507576733286408)) (node (lf 133602945179827) (lf 9076798002144061571270) (lf 3424565) (lf 1157533967026012198))) (node (node (node (lf 25840603766799) (lf 9076707888363561631756) (lf 25840603766799) (lf 25840603766799)) (lf 4094124085) (lf 9445732885817342951584) (lf 7895891089861657165840)) (node (node (lf 14631026844) (lf 9076689887159191650340) (lf 14631026844) (lf 14631026844)) (lf 8412634141899923931268) (lf 16309182643) (lf 9372026947921477763116)) (node (lf 1417261) (lf 7583965257) (lf 17114783967) (lf 1157522970164740108)) (node (lf 12685058213) (lf 14564368585) (lf 3457353) (lf 945863684692525124)))) (node (node (node (node (lf 11074117765) (lf 1157559260491448428) (lf 11074117765) (lf 11074117765)) (lf 135801968418983) (lf 16846119115) (lf 3408241)) (node (node (lf 7674638256168252850312) (lf 9076545759876487626766) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8523341855) (lf 16174882985) (lf 9372080975723843518480)) (node (node (lf 270367) (lf 9076707902657212792870) (lf 270367) (lf 270367)) (lf 14027399365) (lf 1144050661371822294) (lf 9372026963314640552008)) (node (lf 11745419407) (lf 1089990970954113218) (lf 3326217) (lf 801729253887852558))) (node (node (node (lf 900803498022609028) (lf 7231763265011608305676) (lf 900803498022609028) (lf 900803498022609028)) (lf 8120639529) (lf 6376087639) (lf 3195259)) (node (node (lf 116560313417860) (lf 7748542316153569624078) (lf 116560313417860) (lf 116560313417860)) (lf 1564857) (lf 1135039063399366828) (lf 7379454319987958022172)) (node (node (lf 99517145063557) (lf 7453376426261984362564) (lf 99517145063557) (lf 99517145063557)) (lf 130306155323595) (lf 2056315) (lf 9372081014206750490710)) (node (lf 11879686313) (lf 47834326425623) (lf 3309861) (lf 891801246972297238))) (node (node (node (lf 112711552835717) (lf 9076545758776975998988) (lf 112711552835717) (lf 112711552835717)) (lf 138001394393267) (lf 1827025) (lf 981891933365026870)) (node (node (lf 10330573028833030774792) (lf 7231871364596804927524) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1630403) (lf 1974481) (lf 9298077834343338311710)) (node (node (lf 12416524455) (lf 9224471024023693590598) (lf 12416524455) (lf 12416524455)) (lf 14027448523) (lf 114852675792889672658419772) (lf 1157540562082611208)) (node (lf 133053390700723) (lf 9076798002144061472918) (lf 3473729) (lf 1157540564095877158))) (node (node (node (lf 113810124972175) (lf 6125057700878335901710) (lf 113810124972175) (lf 113810124972175)) (lf 4094009373) (lf 16242213058) (lf 6715326490739862650896)) (node (node (lf 1279055281669775372) (lf 9076599816266155704358) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 5839069255) (lf 68727597867061) (lf 7822338320538517733428)) (node (lf 11879686285) (lf 14027448465) (lf 2105473) (lf 1157533965281181708)) (node (lf 1499191) (lf 16711884953) (lf 3162451) (lf 1157536168196784198)))) (node (node (node (node (lf 13221798021) (lf 6124949611188743929864) (lf 13221798021) (lf 13221798021)) (lf 135801968320663) (lf 8389369941) (lf 3506545)) (node (node (lf 14295474329) (lf 8707664921597154050062) (lf 14295474329) (lf 14295474329)) (lf 17114325179) (lf 136354744303784) (lf 7379409281792660979736)) (node (node (lf 1319071) (lf 9003074048749571244070) (lf 1319071) (lf 1319071)) (lf 1663051) (lf 1144050111280234678) (lf 9298239989218691383372)) (node (lf 1433743) (lf 14832804051) (lf 3375385) (lf 1157533965415399438))) (node (node (node (lf 122893) (lf 9076437672385918910476) (lf 122893) (lf 122893)) (lf 12416639129) (lf 14967070879) (lf 3391869)) (node (node (lf 47832447000599) (lf 6567788570245471715350) (lf 47832447000599) (lf 47832447000599)) (lf 1548473) (lf 16174932143) (lf 9371864809538799108124)) (node (node (lf 1026919682631049348) (lf 9224263857341322543172) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 112713566560397) (lf 140204713140411) (lf 9372081032898448162936)) (node (lf 16174686377) (lf 135804250415315) (lf 3309863) (lf 1157522971775352868))) (node (node (node (lf 918828891648401540) (lf 7305793435686459179020) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325107) (lf 1810641) (lf 1117012567442522202)) (node (node (lf 12416393353) (lf 8707610890496253411364) (lf 12416393353) (lf 12416393353)) (lf 46734412161093) (lf 16846332147) (lf 9371765736944066543656)) (node (lf 11879653513) (lf 113813078204559) (lf 9445872513900345000124) (lf 725157614727577612)) (node (lf 12416622771) (lf 8120901717) (lf 3178821) (lf 1157562554328760358))) (node (node (node (lf 113261375783055) (lf 7748371179367729233934) (lf 113261375783055) (lf 113261375783055)) (lf 12685107357) (lf 1876133) (lf 9297915697060171284496)) (node (node (lf 1286285) (lf 7748515307749944885286) (lf 1286285) (lf 1286285)) (lf 117661167575234) (lf 1675407238955171892) (lf 9372026952319524274228)) (node (lf 15906218149) (lf 16174948553) (lf 2105599) (lf 1157540562351046668)) (node (lf 30239992635415) (lf 12765696389844770185290) (lf 3293523) (lf 1157559257941311558)))) (node (node (node (node (lf 1188989886728896521) (lf 7453232278088559411208) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 9076626847213796245654) (lf 14832853197) (lf 3342709)) (node (node (lf 12147990661) (lf 9002893891570336563214) (lf 12147990661) (lf 12147990661)) (lf 12819226783) (lf 68727060930605) (lf 9371765728147973521432)) (node (node (lf 1351717) (lf 7305793456577180106802) (lf 1351717) (lf 1351717)) (lf 119860459299010) (lf 13872528070710259515448) (lf 9372081008709192351820)) (node (lf 3288702993) (lf 16443449557) (lf 3490073) (lf 1157536164438687758))) (node (node (node (lf 1946296333) (lf 7453223273088327909388) (lf 1946296333) (lf 1946296333)) (lf 16711622837) (lf 17114587343) (lf 3383707)) (node (node (lf 118209782161559) (lf 7748380190965030502422) (lf 118209782161559) (lf 118209782161559)) (lf 1515697) (lf 16107815086) (lf 9372080982320913285148)) (node (node (lf 100617059377319) (lf 9076707920249398837318) (lf 100617059377319) (lf 100617059377319)) (lf 130306960629957) (lf 138005018534075) (lf 141303619682337)) (node (lf 168228903354419) (lf 135804116164807) (lf 3277107) (lf 1157554857613033508))) (node (node (node (lf 1171471) (lf 9002902897670079692812) (lf 1171471) (lf 1171471)) (lf 1532083) (lf 2105561) (lf 1144050657881211000)) (node (node (lf 14698143901) (lf 7305712384087305895972) (lf 14698143901) (lf 14698143901)) (lf 117111747322053) (lf 16577880275) (lf 9372080988917983051816)) (node (lf 12483674284) (lf 13893165199) (lf 69827243728959) (lf 1157515273583230988)) (node (lf 16443154611) (lf 14564384981) (lf 3293509) (lf 909824992068845618))) (node (node (node (lf 82209907429036952849072136) (lf 9224110705267177717774) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16980091061) (lf 16443547845) (lf 7600878292670588829712)) (node (node (lf 14832345229) (lf 7453376409769309945894) (lf 14832345229) (lf 14832345229)) (lf 12101460473106039095364) (lf 9298276040563618382004) (lf 9371864823832450269238)) (node (lf 130304007577741) (lf 1522266157846528083) (lf 3187075) (lf 1157560353560641548)) (node (lf 101717107957911) (lf 16846135515) (lf 3391835) (lf 1157554860163170378))))) (node (node (node (node (node (lf 1122437) (lf 1098993768604794962) (lf 1122437) (lf 1122437)) (lf 105015642841239) (lf 138003407855819) (lf 3244397)) (node (node (lf 97316510998665) (lf 7748380186566983991310) (lf 97316510998665) (lf 97316510998665)) (lf 4228341815) (lf 581671) (lf 9371864802941729341456)) (node (node (lf 12819095695) (lf 7748542329347709157414) (lf 12819095695) (lf 12819095695)) (lf 14027399367) (lf 8121147447) (lf 9372080996614564446262)) (node (lf 11879702671) (lf 981902380739748034) (lf 3482023) (lf 1157515273717448718))) (node (node (node (lf 110512261177481) (lf 6051171644292049518604) (lf 110512261177481) (lf 110512261177481)) (lf 8120639543) (lf 16980353229) (lf 3473785)) (node (node (lf 116558702772356) (lf 9002902898769591320590) (lf 116558702772356) (lf 116558702772356)) (lf 499769) (lf 1639378441399271468) (lf 9372080980121890029592)) (node (node (lf 160532187676709) (lf 9076689894855773044786) (lf 160532187676709) (lf 160532187676709)) (lf 59928551710733) (lf 16712130745) (lf 9372062998708729348180)) (node (lf 11879702697) (lf 9003002018649834406084) (lf 3195173) (lf 1157559254183215118))) (node (node (node (lf 95117487743109) (lf 7748380185467472363532) (lf 95117487743109) (lf 95117487743109)) (lf 1531963) (lf 106390194915959185433296928) (lf 878301993364799516)) (node (node (lf 117659959279767) (lf 7748524306153106620438) (lf 117659959279767) (lf 117659959279767)) (lf 2105505) (lf 1657395039200477232) (lf 7379517371482252951582)) (node (node (lf 22542605918217) (lf 9224317901636362715206) (lf 22542605918217) (lf 22542605918217)) (lf 8707854109071898132620) (lf 1144052310303523002) (lf 1157532865501102088)) (node (lf 102266796671155) (lf 8191327264458147414166) (lf 3359031) (lf 909818394999078950))) (node (node (node (lf 43432789811215) (lf 6124994650483552600078) (lf 43432789811215) (lf 43432789811215)) (lf 4094074925) (lf 1990885) (lf 9371630615761105649680)) (node (node (lf 14631256220) (lf 7231925408891845099558) (lf 14631256220) (lf 14631256220)) (lf 8412670170696942895236) (lf 9224480056519836713138) (lf 9372080991117006307372)) (node (lf 59926403915789) (lf 7583965201) (lf 17114783935) (lf 882794047046451212)) (node (lf 16443220149) (lf 16711885013) (lf 3490121) (lf 1157554859760517188)))) (node (node (node (node (lf 13221601413) (lf 1157560360003092588) (lf 13221601413) (lf 13221601413)) (lf 135801968418967) (lf 9224371956933029675210) (lf 3441009)) (node (node (lf 7674638256168252833928) (lf 9224119712466432475150) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325111) (lf 136355549839560) (lf 7379400274593406222360)) (node (node (lf 270365) (lf 9224281855247157641254) (lf 270365) (lf 270365)) (lf 14564270277) (lf 1144050661371822262) (lf 9372081006510169096264)) (node (lf 1433767) (lf 1744981) (lf 3408145) (lf 882794047180668942))) (node (node (node (lf 900812294115631236) (lf 7305550241306580729868) (lf 900812294115631236) (lf 900812294115631236)) (lf 8120639513) (lf 14967070935) (lf 3219847)) (node (node (lf 1237015) (lf 9002920913168100835342) (lf 1237015) (lf 1237015)) (lf 1564849) (lf 1080994217999302828) (lf 7379481341585722294300)) (node (node (lf 125906229502117) (lf 7748524331441874059332) (lf 125906229502117) (lf 125906229502117)) (lf 114912724082829) (lf 69827377979483) (lf 9372026973210245202010)) (node (lf 11879686289) (lf 65426781003799) (lf 3326245) (lf 1107974029086474262))) (node (node (node (lf 112711552966797) (lf 9224119711366920847372) (lf 112711552966797) (lf 112711552966797)) (lf 1548475) (lf 2105567) (lf 1144021519950659638)) (node (node (lf 10268893321) (lf 7305658340891777351716) (lf 10268893321) (lf 10268893321)) (lf 1663171) (lf 1974449) (lf 7896134291938117009438)) (node (node (lf 11342766217) (lf 9224480031222948347974) (lf 11342766217) (lf 11342766217)) (lf 14027448519) (lf 114852675792889672658288700) (lf 1157554855733985288)) (node (lf 1482805) (lf 9076798001593970114710) (lf 3506497) (lf 1157554857747251238))) (node (node (node (lf 113811198828687) (lf 7231862345302922264590) (lf 113811198828687) (lf 113811198828687)) (lf 8389107741) (lf 1941733) (lf 7379409277394614468624)) (node (node (lf 1279072875734892573) (lf 9224173768856100552742) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 1468220762757857351) (lf 66528305913909) (lf 9298077846437966217268)) (node (lf 15906250925) (lf 14027432137) (lf 1056893) (lf 909815644810723340)) (node (lf 31339772796967) (lf 1794139) (lf 3195219) (lf 945864784204152902)))) (node (node (node (node (lf 1122313) (lf 7453115184498247565320) (lf 1122313) (lf 1122313)) (lf 7010591510958326464662) (lf 6241820701) (lf 3539313)) (node (node (lf 12147957893) (lf 9076599803072016171022) (lf 12147957893) (lf 12147957893)) (lf 12819292335) (lf 136355549610152) (lf 7600770210677578252312)) (node (node (lf 1319069) (lf 9076861025044543668262) (lf 1319069) (lf 1319069)) (lf 1486237360290627659) (lf 2039929) (lf 9372026965513663807564)) (node (lf 105015105872015) (lf 16443416787) (lf 3408153) (lf 909805195020738574))) (node (node (node (lf 614413) (lf 6124994649384040972300) (lf 614413) (lf 614413)) (lf 16711622839) (lf 14967038159) (lf 3416479)) (node (node (lf 47832447049751) (lf 7231871356900223533078) (lf 47832447049751) (lf 47832447049751)) (lf 1548465) (lf 17114456239) (lf 9371900838335818137628)) (node (node (lf 1368103) (lf 7748542346939895201862) (lf 1368103) (lf 1368103)) (lf 130306960629963) (lf 139105067229371) (lf 88520082333708)) (node (lf 8855234388183685070992) (lf 119311441649815) (lf 3424553) (lf 1157533966891794468))) (node (node (node (lf 918828892453732493) (lf 7453367388276404027404) (lf 918828892453732493) (lf 918828892453732493)) (lf 1564859) (lf 2105565) (lf 1135026965952036954)) (node (node (lf 14564139161) (lf 9002758795676143108132) (lf 14564139161) (lf 14564139161)) (lf 178125984563269) (lf 16443662547) (lf 9371864816135868874792)) (node (lf 12416524425) (lf 14966972619) (lf 9445872513899808129212) (lf 1157503178955145228)) (node (lf 12685058227) (lf 5973385241) (lf 3195205) (lf 1157532868319674418))) (node (node (node (lf 113261375897743) (lf 8707601871202370748430) (lf 113261375897743) (lf 113261375897743)) (lf 16980091067) (lf 16443613413) (lf 7379472327789397770256)) (node (node (lf 1548445) (lf 9002893904764476096550) (lf 1548445) (lf 1548445)) (lf 117661570228418) (lf 139104664330421) (lf 9372080995515052818484)) (node (lf 12684992653) (lf 14027399313) (lf 2105597) (lf 1157554856002420748)) (node (lf 65424633258023) (lf 121510733439179) (lf 3342675) (lf 1157560357452955718)))) (node (node (node (node (lf 1188989886728962057) (lf 8707610875103090622472) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 9076653869361651826838) (lf 16980353243) (lf 3252619)) (node (node (lf 14295474309) (lf 9076680867865308987406) (lf 14295474309) (lf 14295474309)) (lf 17114325167) (lf 62129722466349) (lf 7896134288639582126104)) (node (node (lf 29140078370853) (lf 7453376416366379712562) (lf 29140078370853) (lf 29140078370853)) (lf 119860593516738) (lf 13872528070710259286072) (lf 9372081009808703979598)) (node (lf 7583703085) (lf 134705007206597) (lf 3391773) (lf 945844441963970574))) (node (node (node (lf 5167751181) (lf 6567788564747913576460) (lf 5167751181) (lf 5167751181)) (lf 12416524441) (lf 14966972575) (lf 1135014318145765392)) (node (node (lf 118209782210711) (lf 8707610882799672016918) (lf 118209782210711) (lf 118209782210711)) (lf 1515681) (lf 139654084542638) (lf 7379454321087469649950)) (node (node (lf 11678318759) (lf 9224281872839343685702) (lf 11678318759) (lf 11678318759)) (lf 130305886822541) (lf 1144052860663513306) (lf 725156514947497992)) (node (lf 168229171789875) (lf 118211661586583) (lf 3309875) (lf 1157522971909570598))) (node (node (node (lf 2080514063) (lf 9076689873965052117004) (lf 2080514063) (lf 2080514063)) (lf 16845856947) (lf 1777825) (lf 1144052856904466556)) (node (node (lf 14698373277) (lf 7305793448880598712356) (lf 14698373277) (lf 14698373277)) (lf 112713432342661) (lf 16577880243) (lf 9371765739143089799212)) (node (lf 1425580) (lf 14966972559) (lf 14093889002893308837950) (lf 747686058225090572)) (node (lf 12416622757) (lf 14564384969) (lf 3342661) (lf 1157554858552557618))) (node (node (node (lf 82209907429036952849055752) (lf 6567788565847425204238) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12684992669) (lf 16443547813) (lf 9371765723749927010320)) (node (node (lf 14832607389) (lf 7748524314949199642662) (lf 14832607389) (lf 14832607389)) (lf 12101460473106039095304) (lf 9150688575524852891828) (lf 9371900852629469298742)) (node (lf 130303739076749) (lf 185823237144659) (lf 3318163) (lf 1157562552583929868)) (node (lf 135802102669491) (lf 122610245066955) (lf 3318163) (lf 1098989370558283850))))))
set_option maxRecDepth 524288 in
private def p17432 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1aca0d0c2fd0aea193c23084570b1e15d42bd87030af21c140d086d5045a0bf42bb87070c9e15b423084570dfe13ac1ea84150a4218842c185f905ba127436f839305a6111216ec5770aea1c1c2bc87050dfe13ac19082fd101a11c438041a183420bf42db880d0642118422b848b0e020b742f183488e030be417e85750af215dc22e844f0a0613e40e784d309ae136440788050fbe06f42dc857d0baa0b5c3f383050fe60f141d587008bc715d432784c48b6f0bf42ba85790e0a15dc383864f08c2115c27586ff0b1f0b741a484c58016000a0d0c2fd0aea15ec38185770e0e193c2308457093a1b7c0d0844586920136026800281e315dc2ba870704de106408985790e0a15b429080f10c4106862ba85770e0e11142bc87050ada0b4c16e86ff09d60f5420a85210c42160c2fc8392829315dc2ba89c90e0d032e17e85750af61c0c2bb870708c2115c065849d09361b7c37e84450342178c1a4803b0096013c33f86b30226068c20c826f0292163c078c5830b3e03c2222c5750af21c14327822f04521a743758311812e000a0d0c5750af21c1437f83d50aee1c1c275857b0e06032c24d86fd093a1b7c17e856d058a0aec29086230b0a16440d089d50ea219fc23881a30a0605240c18129092106862ba85790e0a1bfc1ea85770e0e13ac2b685210c4616142c8857b0e06032c24d86fd093a1b7c17e846108ae06840a483110691052601d804b0cfe044c22240cb85fa15d42bc87050af61c0c2bb87070ada1d3c0d084c50c1e1614311873b01961bfc27583d50a41032e2ba85790e0a0bf43a7873b061615ec38181a1098a183c2c285b70fe6032c1ed869d00521b5424381488e7708b411786d500521a72065c2fd0e9e15d42bd87030342131430785850c46166439d85790e0a15dc383856d0a42147c27689cb0dd6032c04d869c898b15d42bd87030ada13120d0c1a103461b54013867e939702bc28282fd0aea1174227830b0fe60f341d887008bc70bf42ba857b0e0615dc38382dd0dfa126c188874e888b0d9c03f42fd88de12642ba85790e0a15ec38185770e0e15b422e8457089e12b425589cb05fa110c22283d307aa0f641ed87010dfe1be434e82dd074e13a404a809b0d6613ec13784d30aa20f2431a80cf0b062754306867f0346132217ec9cb0af615dc25585750af21c14383845d08ae276427484eb09da1bfc37583a70136028416982dd0d3a1acc37c8111083209bc17e85830b3e03ba17ec5750af61c0c1b285790e0a08bc088856d08ba113c2cb85e30c42032417e851f015e0ec428283c90e01276624c85750af21c142bd87030aee1c1c2b68461058e0b144ec86b3021e106413789d70aa20aa4116822f0c6a18e436a869d0b06162430685a3099203cc1b2836700761be433f8029011d27662bd8577095612b424c85750af21c14381856d13b2148431086230c52160c2c285890c6a183c2ce89dd0d3a0444066801713aa19fc4efc1a306ce13224eec5770aea1c1c2b6809501261bfc375841513b709ac2a849d9845e08a434e80930dd5275e13784190a42154431086370c69275623082c7058a012c04749cb939627424e9c9cf05b527462bc857b0921273e2ef8581024d27362d685ff8bfe17724e5c57b0aee12b42ba85790e0a1c1c32782c1139611b427289930dd613b42bd8577095a05ec39e49cb89ae11b2011c0230005272620c89c784de03c24e2c41901e5267612e81c68e7b15d42bd87030aee1c1c327873d0ada0b1415d899d0d66106413780ef0b46162431c85510932127436f89c38bd6060a4cec57501ea2704048899d0d3927062ba864f000526763bd857508c20b1c16282c1000e00443a8808f138219fc00c86d502b206344ce49c18f4e15d423082c7058a1d44046807b0cfd26fe27182610399076e23f84d903b526f61df82f693770fcc1c049b98af615dc25549b78aea10f423249b58ae20f4c2168446934f0dbc4d349b386d6000c4c782cb062526c623a81308b87170c0e949af88ea04ca4d6c4d508d9269e16e831286070b2c1b58431134e0c0c232831907ca0ba24d5c7670ed20b224d4c2dd08460d124d3c41b083a0ba24d2c31906c10c0e1b5830308c90b9e16582e686070c0c1b049a389be072a4d0c5850c45173e2e780ec933f112c1b0499d828605624cdc47305cd1d6e3ae875b0591266608c898b08ba0b224cbc0f303a6168431285c4932b136c2364993825209e40f5499188de11b22e7c5a3055616242e7498f859a000a4c6c47308d9262e08c80d893130b3c18f498788ea11b24c2c25f02c5260e2b984c70556184430985cc930318dc30646318be2187c318497f82e6014230dc4df08d90bde16682f68beb17d427a857f0c3525f623a81e902690026230845700060024002834892c713744b1497b84be15024bcc009000517ae00880028b5f187c2f545818b0216ba4bbc57b0aee25aa4bac95b0bd925ce0df8967070125c62ff85f492df01143bb45f38c1617ca4b6c305091d25ae19984aa92d30e0c0e089678bea17fc2df4965801e000a4b1c5790aea0b04159850d0a1e0f0410b496183ea1ec24afc5b90c5718ac2d2495d83a206fa2dec60b0b79076e2bc857703b613ea4adc62b0ba925662bc8575077a14324abc08100e9255631785e092a7143410783c692a315ec2ba818f0975) (q (ReplayFast.packedGroup 6 0x13f623784fd0fe9194e2bd857708ee12b2328c58f0c4e001c2ba85790cba000a313c46f05b9177604880028b1f0b2c2bfc013000513f609784870fa1126e23c822c872f033416a80f284d70e5c13585790aee11a423584f8872f016c2bd85770aea1174227838f072e09ac16684690cb6197c32784ab09361fcc40287df09fa0f1440783ab0ca513f62bc85770aea134c286850f09f60ea40f681cf06fe259c0de4445819e0312135c26b088a127e003800284d70b2c1354445888a105622e846106261052222c05b0af615e42bb82c105660b342388491091e051417c89b90c9e189c24f857f09f6134c3f4858f088a086427e87c08b1f17743f3457f80b611c42bd85790922123c17c89b9059a0514313849f0fce07a42ee449d8af615dc2ba849d0b1e1cca24fc4710af215dc24f84fb01e213e224fc14500b6127c0e781e90afe177626285a5858a0aec0c1849d0a0d15fe16282bb0f7a04942d2857d0b7206fc123800302c2002c0c1449f89ae13540a285790aee05241c7849f100a204416c85d50afa17b41c083ef07e60c743fe449f80b615ec2bb85750652194416c85dd0afe16b424f81228ca313142f5875c8c4f193c02d87df0fae0ca431387650f6a0034001464f8af215dc26c81dd09f5189e02d857b0af215dc2ba8627071e0b642ee857f0b5a049409181cf09f613643ef849f893e128439946278af215dc0a481dd0fbe0ca426287648bc7273416c45c38132000a2dbc5790aee15d439a85090e59163e24f86e68a0f15dc2ba857b0e66118416382c50576023c0c1868d0dce011424f8776893b15ec2ba849c8a071f8c4b087d2893b126c25086e485bb15ec2bc846108ba0c4c247426b874a0b720edc2db029f2734092412f8af615e40a7849080b715d402d8651000501e60c6813e80b7016c0d085750aee1c742bd8717058a0aec03c800b03061b8c24e80070e9d01e60058078825b13642364079802e0b04162805b0aea01e436b8159034215dc38e857b0e2e118416382bb0306023c3718687093a1ddc020807b0d6a1e8c0c6815d01b601c203cc01700b606842ba85770e3a15ec38b8461058e0b1415d800b0306023c3718687093a1ef43bb811f00821bc404e86b480b7016c0068079136204b403c85790af604ba096c07900b600344d7407980b600342ba85790e3615dc38e807909da13ac37887110252028402c407980b6003401d811d0af215d438d85770e3a01e4343812d0d6a016420c826f02521bc4114810f132d04b602d800d034215d42bb871d0af61c5c02486e3093a25f4406407980b6003403c812d02520152096c5750226016c01d811d0af21c6c2bb871d0de209ac11481d30b8a16142d080f5138a1ad202dc1a10af215d438d85770e3a15ec38b81db0de204b4281812900b61b8c35a849d101a028427587108a0711d44e8412d8aea076c0f486f080b715d40ed86f1034215dc38e857b0e2e118416382c5025204b40a986e3011e016c343444588ea15ec2bc814b0921076e2bc85750e3608a42bb871d04d6073c23a857b0e2e118416382c505820acc22281db09f6134c24881530296023c10c8687009a044c0d183670a0e1f8c3e981f1130511162ba85770e3a15e438d84ed088913f60fb804c888b1dec23a857b0af215d423082c7058a12440a9808f0ea21a1c03d87a7032a12ea097c12f09210c0616b82fd939a048a16ac59f0c6e165a0d0c46f1371016e0758165093a010402d8776805315ec2bc84910052123a0a4c50308ce13f2065c4df0a1d0256237848e80ff0014001404d8af615e42bb85750ada1c1c381870501961be41b283d9012a1a74088822f00fe1b7c0cf849d0992183c2c28599019a013401d8575012a1a7406586f908c20b1c16280170036023c33f404d8aea15ec38180cb0df20d942bc87050aee1c1c03f86df093a15b40cf84c90c1a160c2cf81a105fa203427686eb012a1a74088804d01420524359407f8aea01342bc87050aee1c1c327807f09da1bac078c0a3000501fe2ba85790e0a025434e822f034215ec38180cb0df20f641b282fd0aee1c1c2b6846108ae2034290849b0c4e1bf42c385e501e20c0403f82d3069103c62ba80950d3a032c37c80170036275433f4095809a15d42bc870501961be41ec82fd0aee1c1c2b682c50576111416a809b012a1bac359826b0452148407886210306160c08e85c285ab01342ba85790e0a15dc16a8706888b068402685750af61c0c2bc870505fa15dc38386df093a203416ac4ed01361baa0d0c57b0af2032c16a407f807615d42bd87030af21c1406586f907b20d942b6822f0a42188c2c280f10222164435980490cfe068c03f40f1807615d42bd87030af21c1406586f907b215dc383856d13ae03c424d867f00961bf2026c5750af21c1406585770e0e193c37f84eb009a266c00784150e7901362bb85750e0e15e438286ff09d615ec38180cb0df20bf4327846108ae068437e8349082a203424e804d0dbd10562bd857905ab11c424741a189360b543f340cb85fa15d42bc87050af61c0c2bb870703421bf424d80cb0dfe13ac40684710922140c27c8145039e13643ef81bd0b7207a42be87bd0b4a049216ec47d045b004c17440cb8aea15ec38185770e0e068437e849b0196005c17e8461058e0b142f1808f0eee19fc02189c1013e) (ReplayFast.packedGroup 6 0x2d43d840a188fa11b204dc2c5057611fc23b8182809b0b3423640298aea15ec02680a1034200a404d877a805315d42bd80290d7202f404ec5790aee027404f81488137026c2ba857b08c20b1416381a1011e1a2c050845700521ae432d845d0ea201ec3d380eb0d4a006c386812f00260d141898355063e037403940eb8aea15ec01486b90cb6177204dc5750af6118416282c70342023c34580a100521ae432d826b0ea2026c36d801901d5026e2ba857b04d6028404d81990e1902862ba857b00521ae42bb87330af21cc427584ed014106662ba857b08c20b1416381a1011e1a2c01486b90cb61d4400d80eb8bba1a9204dc5750af6118416282c70342023c345809b01d6122c4dc40eb83420aec2ba857b0cb60b144e1409b80b606842bd85770aea1b94258849d12dd00a60d085770aea15ec39985790e62118416382c505820aec159820d015e026c04789990d161a94014805b00861d0400d80190e1a1b6c135877b09da1bd40758129896212743bb40eb858a0aec094848b014726e40c140298aea15e42bd8731058a0acc15d82c1041a02bc04d89990d4a08bc1ed8461058e0684047868b005215dc399826f083203ac275872513521c3400d80a281d711840d0802908ae0d1c24c85750af215ec39882c505660aec160820d015e026c4cc86a5045e0f6c2bb87330ada275a04dc5770aea15ec399841904de005c0e2872501361a942bc873107b603aa051c10f0145026e01485770aea15ec399826f0832043c0d085790e6215b42308457058a0aec0cc809b0dea03bc2d085a30b0a16242e2863903a6154408e8499030611120e2c5750af215ec39883d50aee1ccc275802904de106408781a10ada118422b80ef0b42168c2c285890bf618e41c9855105a60d1402d826b06521dea075c10f045e028e06682d501dd00a62ba857b0052013632d849e805315ec2ba80eb0e4a028c2bc8731058a0acc15d82c1041a02bc4cc86a5045e0f6c014872f081210342bb873304de1064087856d08ba113c077859f0b061884290851f09d213b428286f509ce0f240e2804c81d715d42bc857b0e620b1415982bb0582083405789990d4a08bc1ed85770e6615b427582a70799028e2ba857b0cb6000c1c785750af60b1415982bb0582083405789990d4a118416381a1011e1a2c014872f0812028c386801b0e821d3402183810bda004c2be87470baa0b6a051c5790aee117422b82e1074e028c144402987de083405780eb034215ec2ba85770e66196c22782c7058a0aec159898901ca042c037835502be000c0088007030612640144445868e127402d41d389da08a40e9420d841a160c2cf85750af615dc399826f0832104e08780ee879b15d42bd8461058a0b1c0d0808f0d1618d42fc859f0aee1ccc1378419021e15e4398856d08ae13ac1ea85510932271c1c9804305a60d2402d40f3821e03ca106c5750af6043c2bc87310b2e083435283db045e0322106c5750af6083437a865b062108362cb85750af615e4398820d0d4a0f341ea87250af615d432d85c2879b15d42bd85790e6208a42bb873309da18842b68520841b08a408783db0191032e2bc8575041a032a1cbc111072d0e961378094870b18942cc42a78b061884290428988e213ea132c473091d028639280a10de9013639580b50099089e23a848e8343002c09741998aee15d42bd87330af21cc427584ed0e4a026c37a412f8af615d405ec65b000502562b6846108ae167c31a89c70aa200ec24c8348805315ec2bc846108ba00a41898094812715ec2ba8199097500a623c857b0af2123c23c80290af215d422e8093074a1c9a049c0290af615d42b6846108ba0b1c16282c1025e068419f89a7011e1c94390868902260d9c0d184c90c1a183c30885830b0a161c31a85990c46173413286f3054e0a24049822f044e1a8402680bd1315024e2ba856d08ba113c28f8505079a02bc06480930d410a262ba856d08ba0b041ed851b0d42262c049c093017602f435b86d1009a09bc14482aa854f15d42b682650de6104c2a882a704de148435b83db0709104e2ba856d0886106429086b7045e0e1604986a084cb13b411484fd08861482097c029025e099423c845d070a0e964d389b8870b0ea4165857b0aee15d42b6846108ae113c16382c50e4a126c199833f011e1a2408983670346132430686110b06161c2cf8603074a1c8c1c4840f0a82037c35b841904de03ba132c4790af615e42bb85750ada11741608491095612b44bb89a713aa1c94344811306ce068c264860d0c1e18442c185850b0e18d43118603070a1c841d284450e4614b4271853d13261c24379826509da15321c2c5750ada117422782c1070a0f1428284df0a16264c02686f3044e13b428e43858aea15b4160838509ca1c8c4c984130de613f627689da888b15d42b68457089e0b041e983a50e46103c27289930de613b41148520874b104c4da412f805215ec2bc85770aea15b4230845d08ae113c16382c504d611dc20a83a506660cfc392872709f2023c26984d509ae1a241e2840f02260d9c0d184c90e421c8c30884130b0e180c4da40298b1e189c32883d509d60e3c00b85790aee15d42b6845d089e0b04159846f025e13f432784f909a6135c0148219078a013422282270a06148428486290d461624088859d0199))) (q (q (ReplayFast.packedGroup 6 0x482076c57b0af2118422e82c505820564189849681b30b1416080d900120562075c5790aea117422780cd09be254c28740cd92a203343e984870fed03662bd857908c2117424b849108de11cc0048312819b121424187c48197011c0c140bd8a6618c41c140bb820601da059c0d50155028e16880e9071a10ec085409986d2269204ac36f083a1192048c573098d011608c80bb0215010e27b84250aa9010623c82e8805300444d7401b85aa15dc2ba85790e6a0b1c23082c501de023c3468113003602bc01486a7045e0f6c02286250b320322014c461016615d42bb82c5058e03bc047868d012a15e439a865f005215b422b83110dee000c114809101321af439483d509de1dec29080430c461c7431283490c1e0a9a00dc5750aee118416282c701de023c34681130af21cd422e82c101b21a9c11783db008a18942cc80410e1e006c06640418aea15dc16382c108ba036435380450c4a166423082c501de023c34685790e6a0f6c117811300821b7400c80cc808315d42bb8461058e03bc05982c108ba03643538313008215e439a856d07b608bc02286250c46147c282865f091617ac23082c5058e023c22b82c105760acc0ac818d028601d410d835504ba0d14051815c808b15d42bb8461058a0b1c077808f0d1a02cc01483670346044c020805d0ada115c2c8860f00fa277c00c84990dba0d2438e80450b4a04ac14440458aea15dc38e86e7008a02f2059c0130511025e0c681628083089c020807b8af615e418282648083089c2bb8575058e118416280410d1a023400b830b0219010604b8289071e0b7403d87870f2215dc2ba80070016026404f87430eae1a9c35e801b0032010404dc2fd05b1025e04a807b0f4e0b7404d82270aee15d42bc87350cbe0b1c22782c505820aec159872909de1bdc0f584e507120efc08587830da60a2400380970e861a9c00d801901621c3c36e870705e2056409e820c813701ec3c880950f4e15dc2ba845d08ae0e943d0407b844e15dc2ba865f0af20b1c230845d058a0b04154830b011a1a3404d80d9016602ec05c87070a2616dc3a9807b098a1df2059c2dd044e0aa41858305058e0b042ba857708c20b14046868d0cbe115c36980670e3e02cc0ac89d106a611bc1a1871d098a141a059c5770aea1b4c154822708c20b14163830b011a1a34033871f05e20b74160845d0136036406380650dd2025432f82bb041604f40f589d10dee119c2e1822705520c2c18282c70aea15dc23082c5011a1a3404a85790e6a197c394838909de0f3403d84c50ef5026e2ba857708c20b14163822705520c2c046868d060a0b7404a845d08ae113c16082bb05661a9c05983cd074e006417f86dd03d6056406580eb02160f24369809b00ca1c1c09e86e881d70b7416082c5044e0aa418585750aee1a9c23082c7011a1a3418280b3079a006436e8159026e025415d845708ba0e9c17f81eb037201ec2bc873507b608bc08980af0416032438380c10b2a166431e86250b8e16840fd82a5050e03b438580db0d7902ce2bb85750af21cd435383db045e089c154830b0052118416282c7011a1a341b381a3022615b405980af01d60322059c5750aee118416282c7044e0aa4185808d0d1a113c16082b302161b4c03280670dd21c7c178872d038a02cc04d87450e0e006410f813d0db90bfe2ba85770dee089c154830b08c20b14163808d0d1a02542bc87350e5213bc3a8807b0ef6002c05540eb81d61672154c415021b15e411385770aea197c17a80290e1e0d9439a83d905d60bfc2f286130b36179c30286150c520254163845d089e0b04159844302161b4c08682a9077a0b543a880d90ea61a9c28c80cc855315dc2ba85790e6a00a42b6845d089e0f24282851f0552131a221c5790af6089c24784730aee15d432f82f5077e127c1e644158aee15d43878227012a15e432f857b058e118422e8457058a0b0400b808d0d1a01ec00d86a701b20bd424783bf08e60e9c39480ef0ed21dec1c88774838b13740e243cd8e8e02543a885770aea117422b874d074b0e9c1c88728872713744ac422785ba254411382c505aa11cc2bd85790582056424842dd8aea15dc32f85ea844f03bc23082d50af615e422e8313044e11842bb857508ae0b7423783490a0e1c72170c33500a50b562bb85750cbe127a153c49913bd0a262bb85750cbe000a135c74900f61db2106c5750af612fa0e9c6150c0a164a0e2c5790aea14320ccc95102b1025607780950aee15d432f80030026001c20a414989a604a6238846c81df15d42bb865f098903ae3028615098d02760c68076812b0b3404a826b0afe027205ec57b0aee04a402d409d88c2115c3298348813715dc2ba85b7017a1cb204ac09b09d20b342308457058e0b1415d826b0006004404e80070026060c0478345093203ac057814901de02520a4c5790aee026404b814881df00a42bc85770aea15b408881c501de1cd40cc868c838b00a42bc85750ada1aec3358199845e06644ef40ef883209bc2a880ef0c72068630285a2833304442bc85770aea183430785830b0a1664064844307b61cd41d286ba812b00a42bb85750ada199c34986a702260d9c0d1841904de13244c0809481d70b3422e844f01d6262420482f7079204be269846c81d7113c16382b306aa0c6408580e4817b) (ReplayFast.packedGroup 6 0x9f4213c42701d9115e1ee844f886e0682209c5610a190f4e27181ca819706bc0654393811e06a40af434787821374106434182020c9e00580a486170f0c17b4303861e1252164c46909210b1620381528583057c14881608577132c25e42b3883a108c0b4428580b2014c0d7808c815b02b4053823b1315099e237834104a7132c25740098012131a114c00904a502560048094837b002418141a1801211920cfc009059105be0b7815e829f053c16c419987220bca089c6ab01621a42088c40b01c903661318160812718e40d0841280b70b3426240098012016c2bd8579091e124418582c505820664004808b859a17aa03dc1f50379016e284805b0af615d425c807b0f3a0d74049851c80f714ac284805b001600d43b8405b8a7a15d4233857700b6098c2a0405b80b611cc159405b88ea0c9c02d80370efd016e274850900f6118422b834700b615ec2ba84b9069611cc045854b0a5e1f9c18b800912a217a43e7895b090a0b6c40783910725022e284807b08c2115c1a3805b05760b140c1857b0aea12ec25c85790aee15b422782c10e2a1b8438c819f032a022c0b0868504ba044c1b381eb01221bbc30b860f0452099c06c89a1050a157408883d30e250c9e23880370ef50ace16282c105760acc2aa832713560c8c2aac07b0fce0c943bb40a3800a028a2a9c2f905b115461c882d88a9f16f40de454d81ea016229ec00b0a5711a40014521801603d4056451f866a08ba1c9c39310090d160b9800d026101ee1a2807b00110d16284857b0aee118422b846f095a12ac0bd83448a3b1fb424387c88a370b944ae451988ee11b2289c2630045142628480088a17273c16b45098af615d41a984b8888f25c42ff84468a0f0e441be444787220b64223837c8a0b05ec0af45038042023a27ec3f3070513de1318162851b09740b1428b867608ba142c285051a0a2c36686fb00de02fc08544ef802a0992276c78f0f221192275c4e1081605a226ac07700e606a404744c985a2000a263c279034a0b22221c5470a82107c22144bf8eea1dcc16444a3872213d224ec3270646210224dc8b707222302246c3a905ed122e1c783ef070111761bf844785f20ea40f7444586460b6a221c27d025510561a7830703890fc60fc81c0844304fc24684bc843b0884156821c87b313840ae4083810601420a6c14d027d0f5626a8128879b0c140e243bd828e048a1d2c30503dd0e361f081208717091c0714389859626321c3c14502810dee081807084b708cc10d425384a6096a1b2c3730119096e12d82c8863f0fb405541e583ca04d218ec56309710c6e1ae81c4862307440de82ff92be049a17ec5d905ba129a113c481044d0bd6271826103950bce1bf897505b50bc607a80e6821f043c2e740b3800e02ca088c5710a3d032608880c885d315bc2a742e58b921702171c5c90b190b8631b85fc85bf182c30c42dd8c3e181a16ac62f0b150b1e300844685570b2c4b2407d822601f2022c43b008902662188098808715dc02142a9801e0b82020c2cb00810a9e008897c845b0b2c11642a587ca269a144c00d12fd0a1e165899a84d708e44c9408f8236023a046c11b0119099616582e48117046c045422f859e0c6a085c1150215089e16582e8841b0b441c441fb85a20e1a0f8c2cb05c507be16682f4838b0b34179416985a20e2a0aec2d10719054e167831c825715dc2ac41218af214aa086c5750ad503be2bb855681db15dc2aa40eb8aee154a06cc2ab0ba61742066c35d05ed028e040805480ff0b3c18f80e100ed008e0bd8160803706340a140098af615e42ba8461089e0b141608951097212ec0ca8361059e033405180eb00361e2c0868467091e12440048161004605640b980350ec100262bc89510aea15ec25d819508c212e42278361019a028c16780eb00360434233848f05f21f343df87c502921f4409087d5069615dc22e824702b612b43e7854b00fe18bc2f082ef0752144c0f681c10b82172430e86330a620fbc1bd831d09ea002406c81cf06260b7c09a407f8af615dc25687cf0a9615e4248848f059e118422e85bb0c5a25740df85310f66073c1f78153026a0c7416f8312803725442ba857b0976065423084b9089e0d8416782c50576006c0b080ef08ea11bc239818300fe03b2077c4610aea15ec25c844f097606541b0801b02c225442438795059e15e4247849105f20514077862f0b1604ac0a981730e9209ac00e412b858a0b04011815881df05142ba857b097212ec4a8819508c2113c1b080cd0146121c16781490fea006c0b0816501d61f6c3ca85a701de1edc0b980350ed9006e4a885750af612ec0ca84610972113c1b080cd0146061424387f101d61f6c16781490fea04843fc87390a0a15e42bb856d08ba091c0ad812b08ce123c24884ad028a1fcc2a5801b02ba16ec2e0862f0b9216cc3048633027614c40f781f107de0fc418e855f0642002431d84a709460c4c31e819f066a172c3b68169055505760df895d039e1edc008813482570b3c2bc857508da143c286847508de07b41d480d912d20fbc18e40a3858e0acc4b184dd081209740e6820f014504862bb8575081a136c29f410d82921f444b187cd0f7e117422b82c1057611b423a846f08e61ecc0f587cf01da1f041d3800301b207441c880050dda0ca43b040ef83a2)) (q (ReplayFast.packedGroup 6 0xaa4144805680670b3c0a48033071211b423a805788b20ae400c837908be0e9c15f81170232157402b403387de006426f803306f2117c22c811b022e0aa41d382b9057e0464144805783d602a2019c4df0066015c18580c900ce1de43ac809d079a1d9c22385bf0275027615f82b905860ac40f681f50ebe07141e6814105f21d9c0a2814b072202743ad406788be11442318459006a1e943c0806703da07d43c481c5079a050417c84ed028a052c1c88785013b07440a74067891a045408b838b12d100ce26f837908be114408a8117006602740648111015e0f1c03380350f020eb41c185f705ca044c01ec11b022a045c08c803c80cf04443aa80670eb102be08a8119042a0302033c37908be114408d8115023202bc1d683c70706019c2fb82e50276165c05880630d9d04ee08a811702270e2c0e041118ed600d43c9403382221dac01a80330f25044608d8115090e1d7c01a80730f11043e1d681f512d103263b180350f1900f6089803d0b2d00b62318459071211b423783488033032400c8057022100660648019006a00b200cc019021e032208fc11b022a01ca088c0c9022210240648019021e00d4016811b022a155424387ca8067046c08a803280af046c08a835500e500b6204879e80330324204811702360064002805102ca014c190811f051204643dd8057024e16b42ff82d705f200b202bc1170232073c05240198276032408d81170512015c08f8019098e1e7c206880b0572116407782cf06a604fc0c287cb031e08840e241858e96200c3dd82bf02360b0c09b814702b206142a58149100d061636c80630ce904fe22882b1021a2024260818f090a1f2a08fc0c90236045c15484090fc9006608f845f0192046c08b82a908c60c4c02b8289007604ec3dd88030e960bec00c840d00a60144405832102ca0b5c18085d9028a0b7425284a70986152c2498471100d04ee20480c8823f0324088c4090fdd043e15f82b905860ac420484be81e70bfc0df40c9898e032407980370072016c3aa40f381920b342638799006a13143b740f18016014a064c4c708a2045408b846306c203243fd87990fd60b4401a876f02222004071855d0fba1194123811b022e0a243dc82b107de063c260855b0aee14cc0a486330a361ffa064c11b022a045c15883ef006e00e43aa879f0f26044414482d10f561e14071855d048e1e342438789031e13042ad85770a660524319851b0f49026e29184fa8033002c00c405782360cec02b406584de0ba2019c35900e5007e0b28126803b13640e440198236045400e866f022e1aa4032801f0d8e04ec00c86bf027a1b0403880610ea90076032810f0136001c39f8599003e004409d8001023619ec34080330cf203c4341841707ae00740e18762803b046c33c867b05620b0c15f82b90eb606e40dd81eb0b7616e416a862b003a049c0a2822b04da03cc23885a1092a0e1429180c9015e086a019c0070e7e019400987670022045c08c81cf01520e3c01982e305b100ce15882c3057e0ae43ad811b028a04fc08f815b0ced006608d8119028a0064019873e8277046c08a81190cc61a5404d8064821f045408b838a803f01940f683870022007c003873e8137017c2ac8754803f004c3b382b105860afc15c875b023204540f680c10eb20194000845f08a2045c09d82d5003e00740588225016a1b2c04d86c50ab21d5401c876f01ca038c12e840903d605241e4409b823204540f680c10eb21cdc08b81cf04d202a41c7809b033a043c071825d03e61d8a09dc1170232169c2eb818480cb004c3b382bf0236045415c82c3056204643af859b00661cfc008875b028e19cc35f869b00ca167409d81ed016203043ac459d822e04642da85b10bfe18ac0c2c2d9024a0e3c0e780a880cb046c08a818500ca01c43aa459b857e0b0c008800702b1166600b82bf0236045c16181190cd21a3c00c86ad0b32166c09e801102b1166e08c81170d1e045435480c10d6202c43ac4599822e0454354811b0cd201c435780650ea904d619d84b10a72054a006c00d02fe04d22cbc671016219922cac03100560f7c1bb81a0879f069c0d582c88123068c1b3809087970f3c22583ca8b270b34167836b06c11106220810a8b230f941ee81ee8b1b0dfc2c5c97505b1010e13e80428b130d641174587875a0dfa2c2c3df0791160e20f80ee8aff0db4047457d82e6057c0b082c1068915e61c885568aef10cc29d810c89df0a7c14a816289030a5c1478162826300542408130844f08bc00a8481044e054c27783e50862106c1b581a0812b08bc4c481c505ee10bc04a457387e623ba1a2c00d02e60d142b98577026904c60b0815f026204d42ba82710af115de13885768af7098c0734579852215de0d3819e8aeb04d411c81308ae705cc0068345047204d2171c01d05c6177a2b8c2fb05ad15be0b1827302bd02561ef809484a305e406fc25102c1015e0bd802301be015a2b5c163027e057c14782330ad515b60b1856b02bd02fe14c80bf0876042a2b5c1ad04e6067a2afc233033d157608a811704ba038a2acc11b022a15522abc51d05b515560c680708a5f0c8416d450d898e14343c6451d92ea0e02286c0390fba00d43b18509859e1312263c1950236045403840678236045408c869f0cca019c34c4465890e1f1a230c4ad095e) (ReplayFast.packedGroup 6 0xfd2215c42b02550cbe12b816284bf08c419741ff8462097c2278984839307fc0ea81c88b9b13640e54201832608022e5c90911e60ca442245c989ca05a21ecc38507b1031e1e0820f018d130e26180e2809306bc02481828b8f137c0e645c589ae05a218ec35b0639170e23784cb095e12ac140842501d91706239899487b30f741ec44ff85b6059c4e7431f863e13fa2ddc5650a1d16e6071843501cd04b6238812c8b6f03d41b2409b88e2026a2d2c4710b49079600881e4842b11bc10a45b581ea038a2d9c23b03d5096e242885e828700d44414097803601e404b814304b515661ab8988840306240cf4143831a156410081428b63120c46c45a7859a127a0a1c079031a050c2b642b9859e04ba04dc4d3013509162fb85df07220ae2108c1570489065e242893c828708440cb81428a3b0fcc28e425b84ae096a28ec51d08891696269852309f1168e24289268b43137c10c459f807200d442941b382f2093c0b0408d836602322cec4cb0925166e01c89068b330c94424426782f6099a2cbc41f095512de0e784b68b171f1c2be884483cb05c40f24587908a00d44424577807215ae01b88288abf134c29184fe854f05cc153455d890a24aa077c4ff01de13ea2abc4dd08d9019e1c880668aab119c1e1851086a711bc4a04095812a0d4c00c89888a9f10340a9454d88de24e229cc0351075019e29c80668a870a042a0453f88e2249229dc08100a514e62ff897105730b6c15c83808a6f11c449d4199875a0662299c25902c514c60b2824701e5146e2a484f48a1b06542824501890e2342276c24701e1131e1c88586898709fc0b0407f81e206541ac807e80cf074403344bf881a262225bc54908ad019e2d685bf00cd12c61ac80f1032a262429d84c0894b020402842018402050a1c9c391072512860b2846487330e6416c425f84be0582246c471128511960ca815e88c7112422983c688bb05b40b044558bfe25c422e82d8850b11542118284852f119c12a81cd052e058a1b2c05106ca016213dc1eb04f6029a22fc58705f6162a22cc0f5014d115e09384a708a30b742d4444f852e0022223c48710e11106005810102ee014220bc45b08270d0c142432f851e067a174c32f05d1101e29c827701d90f664c480b7089d0f5e2b0853e87670a740854289835202320f7c3b3061207ba0c0c1250a9e16aa0bec18102fa067a0c7c18f05110f2625a84b0876f1584287439f88720f1a1ccc5db0be6161a1c9c1d106fe070c2f6862b12b6049c25082da871717dc2ef837f05da0b621c3c309076e07ba1c2c41b0846054a1c1c48311190b16242887a80bf101c162805f131101ee0e8807a86ab09740e54345890e222a185c3230af10afe3c482be86070ea4112413580460a2c282817b096a04d206fc17701bd0ba619c81a085c708bc4c4832107de155a16ac2fd05b50b0e16e85d885730fbc15c42bf812a220a15cc32102a50ac60b6818902bd02561a9809485530a441a242a182260e4a144c56b028509b6239830280cb1064032426989ca0572115c00b0a99089626d841284430974074400d88f6003210dc2a108810866167846c81df0a0421280ee842b132c248420b89be083c0e441f9883e03b20f9c2770a6e03b20ecc3c303dd070e0e885f506fd06ee23784cb091d06762b08546830b12dc2a1414b821a050626584ba827f137c4c8413b8676054a099c4710a46123a08fc4710a46124208dc1a503050466243886c822706bc047411187320e7c0d0410f8666054a078c19502c503260f7836b05ed030e2698518816f054c1b48988816b097400881d9038e072c233828d02c204cc0d2829702e2157a058c25d02c102be0c88187033d027627c823d0a0101a60e582310399019e09381bf02ca0186123816080bf0da427082b309c20f6422b816880af0e043188530807b065427b402d860a11cc249401980320de422c8451005a103c08a811704c6038a016c057005a0c6408d811701e200f202bc359005900f602b801907de157406482eb06f2117c228811b022a045c08c80e3048e00f43aa8067078e1d641d6810f12d2165c3af805f00c2063c3614067822a0464033403d822e045407182470aba032408c803d00cf019c0f680c080cf045c08a80e3048e15740648119013900f601a82eb06f2117c22883c70f020eb401e896880c70b3c0014057805a0d4c016831900ae0d6408840578236045c07840338722162c283402d859e00cc0168063015e117c228801906f20f241f7805708e211b426c806909060bdc033406988a200641bc845f07920fbc02b806905ee02c40fc84830fb102c624187ac80d3006408b811507de01a4071811b022a091c2aa878d0f020ebc4b440af88e20afc158812d0435018e08a8119018207b4019802d0032045408b811907de018c10580c30752038c12389690a19018e23882cf057e0ac4096821880af0de408a81170232047c3d4855d0fc2015c031409d92d20ea406140638aba117c22882bf0236045415881190792086c3d7806900be02740318597016a198202fc11b022a046402f80b70b2d027608a81190d2e02d4367406982360454034867d00be1b22034c11b022a018c034866c80af038c12380c1018607b41d48968805b00cc02b822f059e00b400c8379081a15742734067890a1f0a02bc11b022e)))) (q (q (ReplayFast.packedGroup 6 0x54c1a683368a37107421181fa85130dcc144438d847a0e32194c3310651140e26b85188353000c05d80730352140a10dc21b073d0fde23a857c866f0ffc1fb432d866e0cb40d044c389860064287c52702ae0852261c1410aca159c2c984c3033e09042ce40a38102028a25bc3ab096e1692286c323094d11160ee85cc87db06b41f6419191f60fcc47a4187830e064400485e102c1096e222848704b51116426848310850fe606783f885fb05bc0cf424d888a0c8c17e40eb81d609f41264297800a018a148c00b0b6d097e233829704bd074e14881d289f705dc0b044a9850212a408d44f98476002209ec2330279094e237825284ab09540e4819e896702dc0a98337034110ae12382a885070a0c215449b812a23c2249c489044911ee149807087ef0fdc0d0413d834e04f40ac443b82c6037c05744198a4611c408f8407892a0dd418940b383c602ca157c2af09f50f8616585c0863f0e7418f4117889a045a032c26f00c90f3600585f8876311c41e643a588e60e92100c47304010ebe23c896a875711c42af4377883e101a046c52309a611c427c827d0abd009e1bb802701190e7e28a850f08c6179c21d83e103410e5624188f886070f7424942ff82ae1652049c36909790196032841901250bce1d582f3120a0eb448942f3875e0ec447f407d8cb201f431f42a983a2059c14fc2ff12b9097e12e828d053e0582125c3fb072a07ea0f4c0f70496038a0edc4dd02b9026623d802305521412034c2cf1176026445f82cb116e0c8c16888bd059a22e424188c300d2230424d85790a3a0fbc462814f84c60672034c2cd11720b2c45b8099117e120c46182cf11760c8c03482d1117a11a4291855f071e147417983031189026616788bb006e00e441b850d10cd01a616888bd059622dc16688b9059e22ec0e780990936053c45f8069116a0e2c17281bf0072091c0788866829f0b2c45b82cf11760c8c16688b905a222f404c88c10906230c24d81cf0af211141f783f30bb6231416f851b07a5026604c81e9116502660e782cb116e0b3445c82cf117611ac23484831186148c04c838f09f2152413e81dd03c622d40a788bf0646115c0b285e4829f0b4423582cd042a05140c081ed0a22143c1ef839e8133148c0e782cb116e026445f81bb029e085204cc523059622dc0e782cf117611ac191844503b6177c0a28581023e049c267816502c2057c12f84b30a1d01a604c81dd0132073c16888bd00d2231416788bb07e60b2c45b82cd117211a4460849b099611840b28209116605fc41b8507864a15e2104c1a3024e0bb42d689710a0d0266235835480d30bd416688b908d611a424188c30ac212e42658261137e05042a380690a82082414f827d033e12bc0c580988c03137c2fec25d0395012e0ca815f009601d22fdc1b1023d17e607a80508beb0b442ab440b85a2102c00145e9886213022e9c2d1059a174a24dc49b11790f7e1ef83e10375179e226845b078d0ca619581a0864f03d419342d58652059c16a435b86d60ddc039406f887e01bc1d9434f86b60d3a2e3c1dd041500760ee801c8b230a3c14c80e289f7178414e80e28903116c4cf443783fa07540e3442583aa171a064c2f7019210c420d85910341097e138825e804b0ddc01243cd8a46134c2af842509f50e5e20c8396839b0cd42c441cb839612040e643a5874a0f34182843705cd1206118816302c212040044207840e09540e345758aea179600c815e85cf004c13282e706d20e6a092c5ad024909ee13d80aa8a170ca40b3845686cf03941b380e6881713ac2058263013e039a1b2c3290a15007e2c0801f06c9142e0b3850a8af710342bd45e391c607444a145c988ce10240ae846708120f640b4449387c6029a134c26907b2172214fc1cb00d200220ffc4e3137e07fc1aa423f847e056213bc29f021900b6239896d005a09041c683a483a709dc0cf409185a20b3c219840e80fb02440e9807c891f11a4249848f034e0fb6120819e84b309640cf41f1861e0a1a047c47303e1009615b8025098a023a121c24307da262a1b3c2930215012e1b9804a81470014051827f00a501f61b3807c8bc309c4148819e8973132c25c45dd897e13dc206826303091676237859c8baf0fac1b581a08bab040c06043c588760f1221cc437087213021d5c8b911860eac45e45d3887603041e545d1890e25121a7c34f03410f0624388c88347178c09340e184e6039a03ec1a300f9031e06383c1041e038413445c784ba058c00480b0898706ec2c982ba861b093c261419d89b60672100c369061a099200cc01904010e6e00c839a87b300641ec41ff803207fa12fc01904bd063e00c818e8afb00642be405f8032017a174c01905d105f600c817c8223006408840b5803202d22cac0190b2902be00c80ae8adb00642b642a980320aa2098c0190261089e00c8226801300640044229803208a20dec0190379135600c89b6834300640d0419f8032067a107c20f0b8d012e0258112822f042426a4115859611f40974019822a045c00c80e48b9f137c1c4444f899612b20f9c1f309590f9e16883e687f3001c053414f828a0be40a743f582ca03ca1f3c4e113210f5e000846c87a7136c1eb439b87360e840d0412187ce0482075c0eb02560fe421285c885c31444086424d849a0f4a163c2c705c2) (q (ReplayFast.packedGroup 6 0xfbc0a741bd85ae121c0de8297031e0c420dec18f0452121c46988d7037a23341c888db05ae206c17182fb06ae0c442a8813b0bb623542f982df0a960e0425183ef039e0ba40a941bd85ae063c24381bd062108be2258357045d099e1ab84cb08de08542ce83eb0bae0cb42cb84b283b726240ed811283e3004c1958331073607c40d040a185a2135c0504229813e099c114818f067e0d3c472433f813e0cfa114c267013e08a219fc485119d099e13384dd05ae0c3e16885c908d90b5e0c780390a01099e0c78220821b0aec0a0835709de04320f9c4cb08ce008c0bd826703e5088624385b080df0a34110806f1311042e21a810a808310d4207400f801e0cfc2e180408587129c16182d685cf0c3c1734339806e20b2012c025088106161c783ba825704ac09a835882570d642a78339097e103406f84f704c604ac0c243c388e20ae21dfc47d0571043e265810e82530b3c09443bb801611642d98520870f00e449f415d89ae05742e241f9864207e4278434188460d0a174c2e90a420fa4193422980722382102c1e70681063616884d7025103fe1fe822901fd0536084840e80f31074029401b831a006c03c814d040a15b21bbc081000a00aa1b1c54b05a90d6e210840e855b00e4156434f881205a21a6c41b081d0cee0b6815e866f0a3408d80b0866713642fe431d88a6112c207431190da00d441c422f845e2624201832882bb0f640ae413f859e04fa09dc13b00450bf600c82fc85170cb419b413b85160cec282813b02f60ddc1e441118222121401b803900b6008441a4111831e016c0108576811f044404743058042027c16684c506090c1e01c803710550c1601c830684ef1074210853a83df12742cc409f8042027a07fc0ff01cd044e15d82770971027e08981ef082a027a17bc1d10a96142a163c885005a21ca0efc4dd130d00a60ef8028855f13942fe42ad806e209a132c54b0a1903ae27080ea84ab0d34132410f8666043a125c24904a9082615682ae809309fc02441c989be0722016c11d005903e61c88208813f0b4400180f90776100417b843f03f6027c07240f983420fec07c8366822726f41df81ef04960d3a023c44d08250086166800306ba0c6c0ca84bd00ea057c1ba8021008e044a0d4c35b035100b601e802c8353040c0d4429f800e03d429d429d899e060a12cc1d1053d087e0aa85fa83b3037c12c843a838b00d442c4181890e168a06cc039006a215a016c48701b2060424281d9060a11cc16584f7132a26b401684b5038907661f088a8830300e406c803508e60b2c0278485132a0aac43240d9858e0a7410f818101b205940ec84871131076616683d5113a0c440f681f503ee21a444f81d9132a12242aa41818302121c18e83090016263c451431d88160c1e01b88308303087c243818100b60c1a130c26304c213da183c26301b2144c0b288a506460bc41f78579090a229c12688a883030c1c18e81d103010c7601b82cd07aa20ca0c0c5a7059a00dc4098181090a209441a83c313290c1e01b882e858f0a74027889b081622b406c8165058e121c45042c78f361e5c29682cd0b4e0f5440c88af077a0e4416385ac853b00e4183804f053a102c005898f090e24da184c00b09910a76183826309ee036406f845d0612073c17885b5064e101414e83b301a2067a184c165024e16b44b8800b05e216d418483ef053a0e0427c838f08b10b1e2ff897105b60b641bf82c707010c26290848b05e10b1e216841107a20d8c1634307843e013c01a840b0072215c4308307090e2162183c4a90b4e0a0e247881684c30bc42da84050765087e10f81ff04c2121c14142f5859625e2141c0d904c600e444a853302ca136c1c482830956093448e428389b615842a1819c84c3121c027804d03fe132c13184f701b206cc0c983ed0b460c74183830903420ff407c80e6843f121c027821f1126228427182f504c20b3426183d50886158428f421f8aba11c4237804f043e098c24280351256214c06f819c843f11c42378467009e04dc17a89bf04c208c4221829b0ac6158410f8197070e10540d083fd0a8a0a0c073455d809e07fc48f82cd132a1572299c485112d107e00c8533033d06762b084db033a150420f812a87db16741f681ba8a3f121445844a9859a0f54431404f86b2153c2bd804f01b107360e681bc86b3153c27b80d909521772025c3590096162219ac09510e106f600783350a3e054c23981bd04c90c9619283008b6f13941c441d383a6113a266c4db1321130e16684e313210d862668360879f0ac40cf416f879e05ba25bc1d1072225ca247c147024912060bd825284a30b4426e8990809b136c237899107ae094426d846f009a158426584b9028206540c981890902123c26189b28927055c01543c38786124c0ec43f581e2065412383f502bd03ae075897a849b0c8c25b838f049a274c2d2c549039e026a2c9c2d109ca2642281c2d10a05159617c85170375157e0a2821488ab059412941258722074422a81248a8f0e3c1d544af89ba0e220c0c14703ea0602255c4710099083e12e820e886707dc0fa88ca80e704240394191832223ca1d7c4330981076e21984b882d313740b483d903b507e62a484aa821f11e41d7810f03f212ba1b5c36b09a90a0625784ab03f30a040fc434d845e06f40a94337845e) (ReplayFast.packedGroup 6 0x43c0708041010201c40838217073e15840c780a5042e0204002807881c3043c052818f000a00b4074808100e2041c10b807980f203841e740e9805a043c05282d1031e0b3c07d82170b220a6c147829901fa03a42f4840e81f700b408782d108d60b34002821b026203ec19d819e80f3024407e807881230b4423582cf012103ee168846b059e03ec07180e504e6016420e8091881e0244217851482630b4423582cd043600b408782cf04ae05fa087c1bd003103e600280af02ee074c0b040e181f6038425240db810209c406d85e108f6067a06dc23b04720dda052c46b0bf9013615e82cb059e0014073853b010610741b4817d0685009e48384eb121d00360528885069e220c241888d001a223c02680da801b0294442834f014a22142b580db02f6043c440834d110e00341c883451106120c44680db0a4606ec10a8027079900361a68887110602944428483111a036c0878881137617b44ad84cb001a0d142a98132801b036c237852d026221fc0878881014a2214274800d0082074407c41318666029444280371052036c0f985fc81b722240a8813f0262043c44080a5110a15f402081cd11060ac40de8483111a09340b282c10522058406d819e839b04fc0528885059a0cf20a8c34d110e0294442810f110222241a2830b07e6223c1a78883090622340ce8130827f14f4098c0a50aee2212087c35b014b029444082bf066604fa052c01305fa0d34052888d06ba0d1423981cd0b42043c414887f11120954190813105520544020413185fa223c2a584730b4221fc123816102ca04c402081d108ad0d7605283bf11190bf617e81ff09b60e2415f888086b722141558576869f00dc02d882881f30d3444383f30af20c84185888908aa03e209fc2fd069a221c1a2813f1112137c1c882cf0c36261c29e804110520b542a581ff111d0afe1a782be86b305241a2434f869e120c23882b911190d3e43f834503ca01041a68067110d0bf644680a5812a0bf2003c007019e02921a2c345114e0b341a784c510650d3e1a288a7012a00dc4574345831e0d121a6c09f11060e0c26e82d1069e22142bb853d08d90bf62418882858f07940168040855b20fc01a887e84cf11bc15641ed83da06bc1bd4229890623f20f6c0bb0afe0dea0edc0f5019e0fe41848327071e073c0e0824701ce16e41a641c1837e03cc2df81650bfe14bc11540db83c60b1a052c247037e07040e781ed014a036c060418982c2058c0bc8018821b0434287818902c615bc14a410d821a06240ab82288313064c23782fd02f206240b041b3827e04340c981b304ba076c2128019038e08cc133429582820a5417e815706b1052e14a814a86b30854293814a814f07441fa402b81aa029c024802a86af0794016803d00810ab6227842704a5052e156814a8623065423280f106f615bc12b81af033e080c188434186ae100c4c4433f83ca237c0168934867b04bc0884339806e212a194c90b108a172c0e8839109fd0aee44682a1806a213213ac847006a221a136c39511e1072642080351101050e0a18842812f0ac40e4809702c2058c4d18193001108be15d829d0979089e228826483df132c15d814107620dac099411992ae0a7c2908351068101ce08c8073081d074e13a84a4826f079409b41898312074a039c08106be01ca0f0c47f09a60f5c23281ef03c2149407741ef88ca05c40f7415188ea0b3c23684e7026304c40b88227054208bc0a8852704da0ca219ac3ff0ab10cc6010803511590cb6233857c86570974073431b890a121c499419b8336041c0384315806e096a08bc4070921033604f835d063603340d481170b0906a608182cd06360d740d442d7813e0b442ab892683bf0b440ef42a3871e1472150c01902d5079623a81e5002200a40f7417f854603a4071856906b501de03b807106da0a820b5c16302d6057a076c0ed095900360bf82d700190c4606885d485d30c5406c833885cf096c01a88a885c704142da42c5890a121c16242d7899611820f8c1f104a90b1e12b832701aa067a162c03911510ab615d843d02810a5e01a8850832f121c0cb422d890a121c4a44201832a08b423c8013057605041af820105ce135213bc0210081092e12b810501d104de09b8485044223920f7c0190aea058c0b5c16b04ae067a07fc2b501fd053e16981ee812f137c125401b8036025a095c2d10bd504660028276809f002c22c402982a200a2020c12b031e21b40208875013e111a020c18f025621b42238297025621e40c7886d0082013c163811910de0ab443b830b029e0b12156c12b031e21b4020804f090a013443d41198082063c095886d090a0f8443d4041823204ac4388041052f0b340c7812b10da12140a4887a808304ac0c7886d090e04ac14b812b031e21b4223812b10fa0fcc43c804110de0c2c43b82ad0b4e0ac40bd8290808304ac43e83f3062a21e41bc818f10da0ab400788770a96010416241198256063c08c4297866a21ca023c449008d08b623c822c833b037c1318513033904ae01c812a808306f430083bb071e0e8402b824705e201042da422d867a0e841164185837a0612095c12b052e23841668035098a20f214bc0950256142429c412b8072063c243812b04420f0c468422984ce076a0dec24f09f504ae243818f037a00e409588d0829f))) (q (q (ReplayFast.packedGroup 6 0x5a01fc90b05d623a40e8803f120e0fd400b403f804e00fc0268844807f009c0b280748063009c0b2890b007e00c4483804d108a01d648588e903a204740b08247030a0702026c1671212120c128890c807f009c485804d120e00c61c88199006200fc422404d804e164c4848167009a2112013c02711d2028c2c08127039e01d404988ba80eb009c48588e90102029416983910332117c03a40279216074401340a38bee028c45d890b098e029615789068147009c0e780938906082c4864081921602041c88907004e07442c988e88103242c04081a3039e074424188e9121a082c45d83990b26241a040c2f908de132c2ce81bb028a145c09185ad0b5617fc16f81f905b5009e48581270b5a16ac2ff82df09062434013846f0bea241c1c885510aca13ca013c1270b520b74485890901260e3c1c88081094e152c01340939212049c241890d0b560b7c2de85ad12e2242c0d184f505da15242a5890f09b615841e9854107de091c1be895d120e03ac474409180020634483400185d60002044c0c700e1021e468807d87ee00a202ac5cf121a0e94114404d8906025c486403180b6001404388fc805f00d400640238002007e010800d006a016c4224001803e23f440e800111d2163c0ee88f3090624342e388bb0a8e117a000c8fd00e2234447e80010562002c08a814911e600bc0e781e303ce0fd40cf8019004600c445d402f91fa207447982fb09a611c41d5831f071e106422f858d047e056445d83a9005d000640e88d1108a013447982fb09062434000890906ca169403e400189a61464000847709a6148c10a816f02b200d40f1800d063e01460ca81ee809b0454038401f854e00a200bc8fd004622ec0068035108a06f4026801712160fdc4688483121a180447481d1056206741c5800b01ea076c00f4017908a005c23f858a802f120c486852309a611c40de82b1025e005c40e82fb0b1a03d414883a900a205ec1128511033e08c40774023801a23f401a8845037a008c026c38f0722242c29081e300a9008e1d6845f06fe20742fb804d05ca0fdc4688483121a0524300890b11d225741c9824700462422043c45f1039020616984990b96002c1c78391120e027c47e8483121a13741a3820d076a001407a80ac80fb23cc24c88450b96059c1614075903a00142e5407380e612bc4864073813e08a2038c483121900a64228035001a11940ca8171005205aa032c845006a00840064005800a0134001405981ce042c071404d88d215f400b403188d60b3416782130ace145426084bb08720d8200bc05901aa005c02c8005009a00c416882cb064e013c0f183e508360e9a026c07100b1010e01c800c802f00ac168818f008600340208059009a029416582cf000a005c03280d3032201cc01882f90b3601d40e7832680eb01d416c81a30bbe05941728161048e06fc2b988e880eb0e3c027407380b2034c038c239064d0196021805905a20b2c06a8327009e03d40f183670892112c1d3404380b20af416582cf08ca03c40ca80db02f6046200bc0590446013401d801701aa1904193804f01ea08f402186490caa195c1ed826f072d01660de805585620064197819e809b013406f82b1083d01360268055009a034c03a80d305a20b3400280c501820f142e9845305fd015623582030a4e0eda026c26100ca03e419d81d880570134015819501020dea015c02b00aa0b341624055859a0b3c0cb402f84660312015c04d005600bc028c10504ae038a017c2c7009a00ac07e82130122092a015c04d00e200bc01580550ade067a015c02f009a00ac0cf827900a100ae038804d014a0014069852704720b24265815f008208e401882f9039e0b4416582cd059e05940b1824700560e3c0d18487125a0cfc49783f312e6247202ac20301a60152028c0cf014a0b2c23482cf000a0ad4102810104fa09ec02880590112108c227834280ab149c108402f80aa087c0438071000a0554039802e80ab021c15b8071058e0b2c23482cf000a01f40d681b500aa01442148427095a024c1a1407d800a01c4043802f02da01ce16582cf036e01540288375085213441a14071858e0b2c23482cf000a01c415b8087034a069c0d5802f00aa0144214836f023e03b41a1407180e206f40cf4071809a11ac29382030a220ee416380d3018216ec038809101ba106c1fc4071809a034c0028493009a001404481a101fa039c0ad805908460fe2026c04d00e200140398079846a01d6118832680e7149c168846b059a14442dd8463078e0f8c1ee8595047202aa038c485059a0f04168818f014a087416683cb009a121c49381f50c9601e4032c15701aa0dda026c0a505a2063c1668071043a0134032848500ea174405282d1059a0b3c2438927129e24f40fa83f300e61932032c0a505a201c40c7821d059a0f2c032864b090a01e616682d100ea174416682cf075a22a401c893c80eb0b341e04065859e01d40fb806480eb0b340c04065886607d401c886a809b0b1c040819b058e020402680f900e90136163804d06d20a7a026c2c700f205f402682cb059e0adc05180ff06850136163807902fa020402e852d031e0294038821d05960b3c00b819f031606b40d884bb01ea046402681eb0a6a13a403e80650c8a190c09c864680f302041e64071814a0b440c7846b059a) (ReplayFast.packedGroup 6 0x114c013809f06260574214838504d205a402580e501ce0a4c022824f025602a40f5838d04721252013c2cf093d009618480118022063c1678025098a211a012c03b0022063c03f8274802700440c78013005200440c78013004e0092014c09511fd009e008818f0026009c03f800d02760132013c2cf0185004e281846f00be027c10c84dd021a132c19a828b005e044c1ef81fb06320a02008c18f002209740098011802201fc00b82ac802700c401481cb09b2003c1c884df03fe001c0b08163034a0594009804f004e00cc09381cf040e071c0fe8095033e06240bb890106c6096a019c1cb09b2003c01485810489009e03f816300de100c00983b3061a005c01383368063072c26c800f09be00a41bc82cf05d600c403782f307de00cc17d8483093e2082018c02903961364007839109be07fc003816102c60694009804f0906064c0188437033d00c60bb8179109a0d8c48b402980c600c404a82ab00520aac167807f001a120c239861b0541018e008858f11cd004e05a83f7002201fc156401180c60044027801300fe025416780170392050c0338483001e052415d401380fe0d04239801303e101ce00b884280e300d412d4065802e211a003c065002e001a013c027036501b601e81e080570794015406b80ba010200ac0150005001e003884e80cb000401b8017109d015601b8007000100fe0108043007d007e0f288e28037007c12382590072006a029c1e504ed013e03f8040809b00d44234047807a010a01fc095000100c6018860111f100c6241849a805f170c15281bb0b3a0904090402980fe050a013c46f06ae009c0c78029059e04d44ca84b109060aea013c357004d00a62898001007a15da013c027059a13342898029004e169c0c780cd0aee0002014c095004f063c289803d0285009624189128037128400640178556142418480f5001600fc02a804f064e005c13084f701be144c13180af05e216d40f183fd00d60e9c029845b0685005e02a8327009e142401280f5000a00a4039824f04ae005c229842308360e8c115802701ca09ac0cf823d0099005e2848055009e00a40398257049e0c9c18480f50016005c1e6822b0062020c1a1819f0a0a078c03583a7063a039200bc50900aa013c014807304ae093c01f80250016006c00b8327061203d40b6817b02b6067c11e81e3074e116c2258303063a0d0c072805300da131423582e1098100a60028055009e00fc284830901ea002c142802f02f6011c014402f86120154193800b01ea001402782850a1200fc01783a703c6008a02ac005007e142418480f5001601940bd805504c2011c1b3840f063a0a14056405580ca05dc0b68509061200f402a80d700e1015601e8055007e063c032816d047e090c284830901ea002c056807302b60134072841b081e10c41d7404d801600fc07a80ad02120132039c30905e216d420d814c80e30c740cf825705e1013602d800b00e2014c02682a503420dc424b407180b6021418984c508d21252032c03f0a1203d400583cd045600c402683430a0a11941444055807e142407a800b02e602641158031000a0d0c026c453084602b201fc04d007e0014284830901ea002c027832700aa05b40bb817b033e08c40f185d5050a105c1d34055864e013c0028509079a08ac018842306861414144818704621752026c03f01a2013412783ce809b034401f84fb08ba067a01fc25705c500c61e68373045500961848509004900be229844b0053103c1b3402781ea002c02981af0455009607a81ff04ba0cac2da8435081e106c20e804f0a4208ac11d81d702da067c104828c8047057c0b0824f0031007e0788042802f03d42c88079042d003e00780010086003c0008339002e0c244884017803e235c00b88eb001e00040788465048e05940bd8915055623dc07981cf04c61484151891a803f05cc2324017801e000419c801700b6240a00bc4830c022462007c2cf00fe003401a84c51095001e03f802e80030004483809f11fa001c26e8070800f001c2fe88e8800f0004483800700e623ca003c1b9010e00044838007002d0006000800f071223ca000c00f11e600041558844800300ec00f88e9000222ec00788f305ea161c232819503d9007e007805511e5003e00f80250046003c485402580fa234447e802700470ccc00fc8e900fa23441698023004e23f4166801f117600044c8890900b60ca2011c07d11a2001c011401f859a1314422802f059a13140d4400f801e022c468400f80aa23cc1c8805511e6007c0078064803f00c40e78354801f11ac26240018002007c47e400188d6003c479849f010e0004013400f80520bac1d6846b11a208a448684d309b6242c0078845005e0804078842b1211003e468890b121e004c0dc800f1212152c0e1838f050e0eec012804e80530cb40144031859a0b4c02d80311322172c4e94031908a059c4c88908800f23a42d388fd000e00c200bc09f11fa02440134007807e241c00b800708c900fe0c68026800f009c00b819501e215bc003833311d1001e1238027012200142c082e5000e22ec1f8803f1219005e1758016807f148c08e8165043e048c2af81828063009c0488483121a0634483838b071e02341d580b30032073c0af853102c5009e01888bb007e009c0448906804f009c0b282eb08ca)) (q (ReplayFast.packedGroup 6 0xba2000c007059a1314002800700020254001830510c1000e0038001006e001404a83308003001c0298001012a008400485a7001600340078003006a2062001c095028e0494001400f8b4e0a0c429400d800e02540008485059a0034432814910c5003600382cd0002121404a8021006a0d64458400b800e0024010805300160b34088803906b1002e2d38001006e0c1c01c8125028e204a004c0070042079400485a704ba0a34058819300b209fc08d801903aa267411b813d04290026010825d051a02c421b8193003200240f480f7133a02fc05c832b019202a2003c00103ca121c003804100fe0042003c013000e0594000802d090e002c00680170046214415a816704ce248a006c00702ca11940098001005a003c243858f001a24d44a688ab00ce0e1a006c00702ca1194009800f0002003400d8014801b121c1f9801d001a018425b401d890e163c014401b800e05942328001090e163c00d8024802b121c00a401b859e007c0074013800e059423284e90002004c00d8197059e0072009c001090e001c0b284d308ca009c01583c3002500ae09488a0804f121c2328039006e005c41740078002003c243800b0b1e001c48e831b067e009c496802b12620fcc01781cf0756026c1c7854900ae091c0788028805f00e407984ed113100ae243858f125a029c014c0391131009e03f8025913200d400b8854800f0004016800f090e002c00381811252009448f807f1122005c14b402587e6009449285070af20c2c42883210902248a012c24d0a46248c0dd821505f2051401b830110a20c842404007801e001c167801f80ce01fc00ec001090a121c00b82e70292217401a8344800f00040038001090a121c49e801b806e005c12d4007890e079400d8039006e005c41780f1014e11940ca83f5049e21741178007039e0ec41d58351073a135200dc01b01e6073c12c893b0a6e134c1eb84d308e2026c1d5831f0a920e3c00b8859006a0b5445080511271006e12380f1002b2284009c0170389003e0028001090a121c005858f1242007c4a2800f002e216a007c005125e003c0b284650029003e002802d128e079400783531282132c00989430bc6049c2d585bd00f6231c1888015806a228a009c005057204cc08f893705f20514192400f800a0bdc4a1848d0572093449b400b8c020014007858f002600042438485026e065c4a2802d129e0fcc01b825b0016252c2bc830b06421204116400b8562002c26c801d03ba1114238812d063e0a3c124802b033e14a4119811680270c6c136400f8c020004243848500fe22a400b8070800f050414e84ba800b00042438007001e005424281e5013e0b4424f804b000a004c46e88e5012e00dc41d4013813e003c0008487000e0054168849f009600142c780130bfa00040168487000e003c00a846502ca0b44009846d032a03c404f89290a7e24744118031077a089c4914015813e0abc4484013801e0004243848508ce139416b400f8002121c0f282d1013e003c020849f009600464708037002e20ea007c001005a001c243809f001e0044239846f08e20fd445583451132229429e82f7105d00460038001090e121404f85f50022029c454400f83a2003c008c001090e121404f85f5031a252a007c0070002121c04f82d108e20d1424f804b0a6e003601b801710b9001e01c8001090e121404f800709ba00d400b885e800f0c3c000805d058e07940358487013e0b440cb893f09ba11b423986010a9a14dc496891f05ee005c42c40058002121c0cb8601123d00060c780008007167c183889280030044000802f001e006c001803700720034002803d01e20654232824f09060a54426821f0305000e008800100860054007802f00220004001803d01e206540038247002600dc012401387e60eb427e80bd0bde17c42ad89550b5e13041a5835106be00dc177831700660be417d8321011e00a2001c01b001e004c008803d020603c40ca8465061a095c03b850506f602ec158804901960d7c0cf80e50a56000c2c1840f08d6106c04e401b801e11fc01782eb0022000401b8039001a15f4232817500da096a007c00f002b004c02a8064801f004400080370036003c01380290556006c007802700520b2c00a8838804f0044000803b0642009c1298017029d00ee00880010af20fcc02380068067005c40a4029802e2102012c017106d006e0088001001e009401c800d014e006c03488b504be00a200dc017005e0bac0088001062a083c00d4029805e120c30d88c2804b0044000800f005e00e401b800d00660e440cc845f004a029c078846504ba00a2019c011000200e4006800f006e029c078825d107e0aac473402f807e00ba018c3e704a2052c0a040138026027c017c011000200dc039402982f620fa013c01100020c8c013883902ea053a013c17302f62352012c323029e001440f40138022000400980370049004e0c6800f00260b44013804104421194128816511aa127c00880010646206c2b885d908160b741328006804f005c0c6800f055e00440008043014e006e01b883e80270abc00984830022000447388f9031a077c007801b1199009604f84750afa077c12d40138b6e12bc050800f09060b4447680150022000400d8220802300442048153002200942c78013016e0d2415984670a36) (ReplayFast.packedGroup 0 0x18f000e000404a80210b1e000c44d805b01b1000e010858f002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17432 : (runProg 6 (evenMask 217) (s17432,get4 s17432 0) p17432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h74 h77 h85 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s17432 := ⟨⟨⟨⟨⟨⟨(R u65 Z23 65),Z6626,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1395,(R u77 Z2334 77),Z3759⟩,⟨⟨Z380,Z7097,Z380,Z380⟩,(R u96 Z1560 96),(R u113 Z2558 113),Z4849⟩,⟨⟨(R u74 Z714 74),Z7600,(R u74 Z714 74),(R u74 Z714 74)⟩,(R Z1844 u52 52),Z2997,Z5697⟩,⟨Z1141,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3328,Z6106⟩⟩,⟨⟨⟨Z180,Z6816,Z180,Z180⟩,Z1412,(R u112 Z2378 112),Z3859⟩,⟨⟨(R u74 Z504 74),Z7137,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1608 96),Z2754,Z5041⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7698,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1924,(R Z3078 u52 52),Z5842⟩,⟨(R u32 Z1219 32),(R u74 Z2180 74),Z3454,Z6144⟩⟩,⟨⟨⟨Z261,Z6961,Z261,Z261⟩,(R u96 Z1457 96),(R u112 Z2437 112),Z4104⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z7329,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u96 Z1654 96),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5225⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7777,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z1970,(R Z3153 u117 117),Z5956⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2231,Z3561,Z6412⟩⟩,⟨⟨⟨(R u5 Z303 5),Z7009,(R u5 Z303 5),(R u5 Z303 5)⟩,(R u77 Z1511 77),(R u112 Z2484 112),Z4734⟩,⟨⟨(R u77 Z660 77),Z7531,(R u77 Z660 77),(R u77 Z660 77)⟩,Z1753,(R u113 Z2936 113),Z5479⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2025,(R u119 Z3248 119),Z6052⟩,⟨Z1348,(R u112 Z2274 112),Z3644,Z6526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6646,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1399,(R u77 Z2339 77),Z3817⟩,⟨⟨Z392,Z7102,Z392,Z392⟩,(R u32 Z1578 32),(R u116 Z2668 116),Z4888⟩,⟨⟨(R u77 Z765 77),Z7607,(R u77 Z765 77),(R u77 Z765 77)⟩,(R u116 Z1852 116),Z3009,Z5737⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z2133 u73 73),Z3337,Z6118⟩⟩,⟨⟨⟨Z187,Z6888,Z187,Z187⟩,(R u32 Z1426 32),(R u112 Z2389 112),Z3863⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z7143,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u32 Z1636 32),Z2780,Z5063⟩,⟨⟨Z920,Z7704,Z920,Z920⟩,Z1943,(R u116 Z3093 116),Z5852⟩,⟨(R u96 Z1235 96),Z2189,Z3491,Z6162⟩⟩,⟨⟨⟨Z287,Z6966,Z287,Z287⟩,(R u85 Z1497 85),(R u112 Z2472 112),Z4172⟩,⟨⟨(R Z588 u10 10),Z7368,(R Z588 u10 10),(R Z588 u10 10)⟩,(R u96 Z1658 96),(R Z2866 u52 52),Z5250⟩,⟨⟨(R Z1014 u52 52),Z7789,(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1976,Z3158,Z5996⟩,⟨(R (R Z1304 u73 73) u81 81),Z2238,Z3613,Z6420⟩⟩,⟨⟨⟨(R u5 Z315 5),Z7058,(R u5 Z315 5),(R u5 Z315 5)⟩,(R u32 Z1531 32),(R u113 Z2509 113),Z4758⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z7580,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,Z1763,Z2946,Z5586⟩,⟨Z1115,(R u112 Z2058 112),Z3256,Z6064⟩,⟨(R u74 Z1353 74),(R u112 Z2281 112),Z3661,Z6564⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6688,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1404,(R u48 Z2350 48),Z3829⟩,⟨⟨(R u74 Z496 74),Z7119,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u96 Z1600 96),(R u116 (R Z2676 u115 115) 116),Z4915⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7615,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u116 Z1860 116),(R Z3049 u115 115),Z5801⟩,⟨(R u85 Z1188 85),Z2144,Z3394,Z6132⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6894,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1440 96),(R u112 Z2429 112),Z3869⟩,⟨⟨Z518,Z7150,Z518,Z518⟩,(R u96 Z1646 96),(R Z2784 u117 117),Z5128⟩,⟨⟨(R Z932 u81 81),Z7738,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1955,(R (R Z3130 u53 53) u57 57),Z5870⟩,⟨(R u96 Z1242 96),Z2209,Z3498,Z6288⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6983,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1501 85),(R u112 Z2476 112),Z4620⟩,⟨⟨(R u74 Z594 74),Z7493,(R u74 Z594 74),(R u74 Z594 74)⟩,(R u113 (R u65 Z1705 65) 113),(R u116 Z2879 116),Z5297⟩,⟨(R u116 Z1030 116),(R u119 Z2013 119),Z3184,Z6020⟩,⟨Z1316,(R u48 Z2247 48),Z3619,Z6440⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7086,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1546 96),(R u116 (R u113 Z2550 113) 116),Z4778⟩,⟨⟨(R Z695 u13 13),Z7588,(R Z695 u13 13),(R Z695 u13 13)⟩,Z1796,(R (R Z2967 u50 50) u57 57),Z5624⟩,⟨(R u85 Z1126 85),(R u112 Z2070 112),(R u48 (R u32 Z3283 32) 48),Z6072⟩,⟨Z1371,Z2307,Z3701,Z6576⟩⟩⟩,⟨⟨⟨⟨Z158,Z6740,Z158,Z158⟩,Z1408,(R u48 Z2364 48),Z3847⟩,⟨⟨(R u74 Z500 74),Z7128,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u96 Z1604 96),Z2734,Z4931⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7630,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1899,Z3056,Z5814⟩,⟨(R u119 Z1193 119),Z2176,Z3434,Z6138⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z6946,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,(R u96 Z1450 96),(R u112 Z2433 112),Z3878⟩,⟨⟨Z544,Z7323,Z544,Z544⟩,(R u96 Z1650 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5189⟩,⟨⟨Z941,Z7771,Z941,Z941⟩,Z1959,Z3141,Z5918⟩,⟨Z1254,Z2225,Z3553,Z6370⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7001,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1507 85),(R u112 Z2480 112),Z4716⟩,⟨⟨Z616,Z7499,Z616,Z616⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u113 Z2928 113),Z5395⟩,⟨Z1036,(R u119 Z2019 119),Z3210,Z6038⟩,⟨(R u74 Z1341 74),(R u48 Z2259 48),Z3635,Z6498⟩⟩,⟨⟨⟨Z353,Z7092,Z353,Z353⟩,(R u96 Z1556 96),(R u113 Z2554 113),Z4828⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z7595,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,Z1818,Z2993,Z5671⟩,⟨(R u85 Z1130 85),Z2083,(R u112 (R u96 Z3309 96) 112),Z6090⟩,⟨Z1376,Z2327,Z3708,Z6600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z6634,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,Z1396,(R u77 Z2336 77),Z3761⟩,⟨⟨Z382,Z7098,Z382,Z382⟩,(R u96 Z1561 96),(R u51 (R u49 Z2589 49) 51),Z4861⟩,⟨⟨(R u77 Z761 77),Z7602,(R u77 Z761 77),(R u77 Z761 77)⟩,Z1846,Z2998,Z5704⟩,⟨Z1147,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3331,Z6108⟩⟩,⟨⟨⟨Z183,Z6830,Z183,Z183⟩,Z1413,(R u112 Z2385 112),Z3860⟩,⟨⟨(R u74 Z505 74),Z7138,(R u74 Z505 74),(R u74 Z505 74)⟩,Z1624,(R (R Z2755 u50 50) u53 53),Z5046⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7700,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1930,(R u116 Z3080 116),Z5846⟩,⟨(R u32 Z1221 32),(R u74 Z2181 74),Z3456,Z6152⟩⟩,⟨⟨⟨Z262,Z6962,Z262,Z262⟩,(R u96 Z1458 96),(R u48 Z2461 48),Z4128⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z7330,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u96 Z1655 96),Z2840,Z5229⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7779,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z1971,(R Z3155 u117 117),Z5960⟩,⟨Z1281,Z2235,Z3564,Z6414⟩⟩,⟨⟨⟨(R u5 Z304 5),Z7013,(R u5 Z304 5),(R u5 Z304 5)⟩,(R u85 (R u77 Z1512 77) 85),(R u112 Z2485 112),Z4741⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z7532,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,Z1759,(R u113 Z2937 113),Z5480⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u48 Z2041 48),(R u119 Z3251 119),Z6058⟩,⟨(R u74 Z1349 74),(R u112 Z2275 112),Z3653,Z6528⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6650,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1400,(R u77 Z2340 77),Z3823⟩,⟨⟨Z403,Z7104,Z403,Z403⟩,(R u32 Z1579 32),(R u116 Z2670 116),Z4900⟩,⟨⟨Z775,Z7609,Z775,Z775⟩,(R u116 Z1854 116),Z3041,Z5752⟩,⟨(R u119 Z1184 119),(R Z2134 u73 73),Z3352,Z6120⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6890,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1430 32),(R u112 Z2390 112),Z3866⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z7144,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,(R u32 Z1642 32),(R Z2781 u117 117),Z5067⟩,⟨⟨Z921,Z7710,Z921,Z921⟩,Z1951,Z3101,Z5859⟩,⟨(R u96 Z1236 96),Z2203,Z3493,Z6166⟩⟩,⟨⟨⟨Z289,Z6968,Z289,Z289⟩,(R u77 Z1498 77),(R u112 Z2473 112),Z4492⟩,⟨⟨Z590,Z7375,Z590,Z590⟩,(R u113 (R u65 Z1695 65) 113),(R u119 (R u116 Z2867 116) 119),Z5271⟩,⟨⟨(R u116 Z1019 116),Z7794,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1977,Z3163,Z6002⟩,⟨(R (R Z1305 u73 73) u81 81),Z2239,Z3614,Z6422⟩⟩,⟨⟨⟨Z334,Z7066,Z334,Z334⟩,(R u32 Z1532 32),(R u113 Z2518 113),Z4767⟩,⟨⟨Z671,Z7585,Z671,Z671⟩,Z1765,Z2958,Z5597⟩,⟨(R u85 Z1122 85),(R u112 Z2061 112),Z3260,Z6066⟩,⟨Z1355,(R u112 Z2285 112),Z3665,Z6570⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6713,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1405,(R u48 Z2351 48),Z3830⟩,⟨⟨(R u74 Z497 74),Z7120,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1601 96),(R u116 (R Z2677 u115 115) 116),Z4920⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7616,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1866,(R Z3050 u115 115),Z5805⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z2162 u10 10),Z3397,Z6134⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6898,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1444 96),(R u112 Z2430 112),Z3872⟩,⟨⟨Z519,Z7307,Z519,Z519⟩,(R u96 Z1647 96),(R u119 Z2822 119),Z5137⟩,⟨⟨(R Z933 u81 81),Z7739,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1956,(R (R Z3131 u53 53) u57 57),Z5871⟩,⟨(R u96 Z1244 96),Z2217,Z3500,Z6352⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6984,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u77 Z1502 77),(R u112 Z2477 112),Z4692⟩,⟨⟨Z599,Z7494,Z599,Z599⟩,Z1712,(R u113 Z2921 113),Z5312⟩,⟨(R u116 Z1031 116),(R u119 Z2015 119),Z3206,Z6024⟩,⟨(R Z1333 u10 10),(R u48 Z2248 48),Z3620,Z6444⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z7087,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1547 96),(R u116 (R u113 Z2551 113) 116),Z4789⟩,⟨⟨(R Z697 u10 10),Z7589,(R Z697 u10 10),(R Z697 u10 10)⟩,(R (R Z1814 u67 67) u115 115),(R (R Z2970 u50 50) u57 57),Z5637⟩,⟨(R u85 Z1127 85),(R u112 Z2071 112),(R u48 (R u32 Z3284 32) 48),Z6074⟩,⟨Z1372,Z2312,Z3703,Z6584⟩⟩⟩,⟨⟨⟨⟨Z159,Z6793,Z159,Z159⟩,Z1409,(R u112 Z2375 112),Z3848⟩,⟨⟨(R u74 Z501 74),Z7129,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1605 96),Z2748,Z4942⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7631,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z1920 u69 69) u117 117),Z3068,Z5815⟩,⟨(R u119 Z1194 119),(R u74 Z2177 74),Z3436,Z6139⟩⟩,⟨⟨⟨Z247,Z6950,Z247,Z247⟩,(R u96 Z1451 96),(R u112 Z2434 112),Z3880⟩,⟨⟨Z545,Z7324,Z545,Z545⟩,(R u96 Z1651 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5191⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z7773,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z1960,Z3147,Z5934⟩,⟨(R (R Z1275 u9 9) u17 17),Z2226,Z3555,Z6374⟩⟩,⟨⟨⟨Z299,Z7002,Z299,Z299⟩,(R u77 Z1508 77),(R u112 Z2481 112),Z4720⟩,⟨⟨(R u77 Z647 77),Z7500,(R u77 Z647 77),(R u77 Z647 77)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u113 Z2930 113),Z5414⟩,⟨(R u85 Z1070 85),(R u119 Z2020 119),Z3211,Z6046⟩,⟨Z1342,(R u48 Z2261 48),Z3637,Z6500⟩⟩,⟨⟨⟨Z354,Z7093,Z354,Z354⟩,(R u96 Z1557 96),(R u113 Z2555 113),Z4839⟩,⟨⟨(R u77 Z705 77),Z7596,(R u77 Z705 77),(R u77 Z705 77)⟩,Z1822,Z2994,Z5678⟩,⟨(R u85 Z1131 85),Z2084,(R u112 (R u96 Z3310 96) 112),Z6092⟩,⟨Z1381,(R u77 Z2328 77),Z3710,Z6602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z6636,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1397,(R u77 Z2337 77),Z3763⟩,⟨⟨Z383,Z7099,Z383,Z383⟩,Z1572,(R u51 (R u49 Z2590 49) 51),Z4874⟩,⟨⟨(R u77 Z762 77),Z7603,(R u77 Z762 77),(R u77 Z762 77)⟩,(R u116 Z1847 116),Z2999,Z5706⟩,⟨Z1148,Z2121,Z3333,Z6114⟩⟩,⟨⟨⟨Z185,Z6885,Z185,Z185⟩,(R u32 Z1419 32),(R u112 Z2386 112),Z3861⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z7140,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u32 Z1627 32),(R (R Z2757 u50 50) u53 53),Z5053⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7702,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1931,Z3082,Z5849⟩,⟨(R u96 Z1229 96),(R u74 Z2182 74),Z3488,Z6158⟩⟩,⟨⟨⟨Z263,Z6963,Z263,Z263⟩,Z1463,(R u48 Z2465 48),Z4136⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z7331,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u96 Z1656 96),(R (R Z2862 u52 52) u55 55),Z5237⟩,⟨⟨Z989,Z7780,Z989,Z989⟩,Z1972,(R Z3156 u117 117),Z5968⟩,⟨Z1284,Z2236,Z3566,Z6416⟩⟩,⟨⟨⟨Z308,Z7014,Z308,Z308⟩,(R u32 Z1520 32),(R u112 Z2487 112),Z4745⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z7537,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,Z1761,(R u113 Z2939 113),Z5505⟩,⟨Z1095,(R u48 Z2047 48),(R u119 Z3254 119),Z6060⟩,⟨(R u74 Z1350 74),(R u112 Z2279 112),Z3656,Z6542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6680,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1401,(R u77 Z2341 77),Z3827⟩,⟨⟨Z404,Z7105,Z404,Z404⟩,(R u32 Z1582 32),(R u116 Z2673 116),Z4903⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7610,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u116 Z1856 116),(R Z3046 u115 115),Z5785⟩,⟨(R u85 Z1186 85),(R Z2135 u73 73),Z3359,Z6126⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6891,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1431 32),(R u48 Z2402 48),Z3867⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z7145,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R u96 Z1644 96),(R Z2782 u117 117),Z5078⟩,⟨⟨Z923,Z7733,Z923,Z923⟩,Z1953,Z3105,Z5862⟩,⟨(R u96 Z1238 96),Z2204,Z3495,Z6258⟩⟩,⟨⟨⟨Z292,Z6969,Z292,Z292⟩,Z1499,(R u112 Z2474 112),Z4496⟩,⟨⟨(R Z591 u10 10),Z7491,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u113 (R u65 Z1701 65) 113),(R u119 (R u116 Z2872 116) 119),Z5283⟩,⟨⟨(R u116 Z1024 116),Z7795,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u119 Z2006 119),Z3180,Z6004⟩,⟨(R (R Z1306 u73 73) u81 81),Z2240,Z3617,Z6424⟩⟩,⟨⟨⟨Z335,Z7082,Z335,Z335⟩,(R u32 Z1533 32),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z4772⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z7586,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,(R u51 Z1773 51),Z2959,Z5618⟩,⟨(R u85 Z1124 85),(R u112 Z2065 112),Z3264,Z6068⟩,⟨Z1360,(R u112 Z2287 112),Z3697,Z6572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6718,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1406,(R u48 Z2360 48),Z3831⟩,⟨⟨(R u74 Z498 74),Z7123,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1602 96),(R u116 (R Z2678 u115 115) 116),Z4927⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7624,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1871,(R Z3051 u115 115),Z5812⟩,⟨(R u119 (R u85 Z1190 85) 119),(R u74 Z2169 74),Z3432,Z6136⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z6899,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,(R u96 Z1445 96),(R u112 Z2431 112),Z3874⟩,⟨⟨Z522,Z7321,Z522,Z522⟩,(R u96 Z1648 96),(R u119 Z2823 119),Z5164⟩,⟨⟨(R Z934 u81 81),Z7740,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1957,Z3135,Z5872⟩,⟨(R u96 Z1245 96),Z2218,Z3505,Z6360⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6992,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1503 85),(R u112 Z2478 112),Z4700⟩,⟨⟨(R u74 Z605 74),Z7496,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1723,(R u113 Z2924 113),Z5362⟩,⟨(R u116 Z1034 116),Z2016,Z3207,Z6030⟩,⟨(R u74 Z1336 74),(R u48 Z2254 48),Z3632,Z6448⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z7088,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1548 96),(R u116 (R u113 Z2552 113) 116),Z4797⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z7590,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,(R (R Z1815 u67 67) u115 115),(R (R Z2971 u50 50) u57 57),Z5649⟩,⟨(R u85 Z1128 85),(R u112 Z2073 112),(R u112 (R u96 Z3300 96) 112),Z6076⟩,⟨Z1374,(R Z2319 u13 13),Z3704,Z6592⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6810,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1410,(R u112 Z2376 112),Z3849⟩,⟨⟨(R u74 Z502 74),Z7134,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u96 Z1606 96),Z2749,Z5001⟩,⟨⟨Z883,Z7688,Z883,Z883⟩,(R (R Z1922 u69 69) u117 117),(R Z3074 u52 52),Z5816⟩,⟨(R u32 Z1215 32),(R u74 Z2178 74),Z3437,Z6140⟩⟩,⟨⟨⟨(R u5 Z249 5),Z6951,(R u5 Z249 5),(R u5 Z249 5)⟩,(R u96 Z1452 96),(R u112 Z2435 112),Z3881⟩,⟨⟨Z548,Z7325,Z548,Z548⟩,(R u96 Z1652 96),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5192⟩,⟨⟨Z967,Z7774,Z967,Z967⟩,Z1967,Z3150,Z5942⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2229,Z3559,Z6384⟩⟩,⟨⟨⟨Z300,Z7006,Z300,Z300⟩,(R u85 (R u77 Z1509 77) 85),(R u112 Z2482 112),Z4728⟩,⟨⟨(R u77 Z648 77),Z7513,(R u77 Z648 77),(R u77 Z648 77)⟩,Z1749,(R u113 Z2933 113),Z5417⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u119 Z2022 119),Z3224,Z6048⟩,⟨(R u74 Z1343 74),(R u112 Z2269 112),Z3639,Z6502⟩⟩,⟨⟨⟨Z378,Z7094,Z378,Z378⟩,(R u96 Z1558 96),(R u113 Z2556 113),Z4841⟩,⟨⟨(R u77 Z706 77),Z7597,(R u77 Z706 77),(R u77 Z706 77)⟩,(R Z1839 u52 52),Z2995,Z5679⟩,⟨Z1137,(R (R Z2105 u9 9) u33 33),Z3318,Z6096⟩,⟨Z1389,(R u77 Z2331 77),Z3735,Z6612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z6642,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1398,Z2338,Z3813⟩,⟨⟨Z391,Z7100,Z391,Z391⟩,(R u32 Z1573 32),(R u51 (R u49 Z2591 49) 51),Z4875⟩,⟨⟨(R u77 Z764 77),Z7605,(R u77 Z764 77),(R u77 Z764 77)⟩,(R u116 Z1850 116),(R u51 Z3008 51),Z5707⟩,⟨(R u85 Z1177 85),(R Z2131 u73 73),Z3335,Z6116⟩⟩,⟨⟨⟨Z186,Z6887,Z186,Z186⟩,(R u32 Z1420 32),(R u112 Z2388 112),Z3862⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z7142,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R u32 Z1632 32),(R (R Z2759 u50 50) u53 53),Z5056⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7703,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1934,(R u116 Z3087 116),Z5851⟩,⟨(R u96 Z1232 96),Z2183,Z3489,Z6160⟩⟩,⟨⟨⟨Z285,Z6964,Z285,Z285⟩,Z1466,(R u48 Z2471 48),Z4144⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z7363,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u96 Z1657 96),(R (R Z2865 u52 52) u55 55),Z5248⟩,⟨⟨Z992,Z7781,Z992,Z992⟩,Z1974,(R Z3157 u117 117),Z5992⟩,⟨(R (R Z1301 u73 73) u81 81),Z2237,Z3572,Z6418⟩⟩,⟨⟨⟨Z309,Z7055,Z309,Z309⟩,(R u32 Z1530 32),(R u113 Z2508 113),Z4750⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z7578,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,Z1762,Z2942,Z5508⟩,⟨Z1114,(R u48 Z2050 48),(R u119 Z3255 119),Z6062⟩,⟨(R u74 Z1352 74),(R u112 Z2280 112),Z3658,Z6552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6684,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1402,Z2342,Z3828⟩,⟨⟨Z405,Z7106,Z405,Z405⟩,(R u96 Z1599 96),(R u116 (R Z2675 u115 115) 116),Z4911⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7611,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u116 Z1858 116),(R Z3047 u115 115),Z5788⟩,⟨(R u119 (R u85 Z1187 85) 119),Z2136,Z3393,Z6130⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6892,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1432 32),(R u112 Z2428 112),Z3868⟩,⟨⟨Z512,Z7149,Z512,Z512⟩,(R u96 Z1645 96),(R Z2783 u117 117),Z5105⟩,⟨⟨Z927,Z7734,Z927,Z927⟩,Z1954,Z3108,Z5865⟩,⟨(R u96 Z1241 96),Z2205,Z3496,Z6286⟩⟩,⟨⟨⟨Z293,Z6970,Z293,Z293⟩,(R u85 (R u77 Z1500 77) 85),(R u112 Z2475 112),Z4512⟩,⟨⟨(R u74 Z593 74),Z7492,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u113 (R u65 Z1704 65) 113),(R u119 (R u116 Z2873 116) 119),Z5286⟩,⟨⟨(R u116 Z1025 116),Z7796,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u119 Z2009 119),Z3181,Z6012⟩,⟨Z1307,Z2241,Z3618,Z6432⟩⟩,⟨⟨⟨Z346,Z7085,Z346,Z346⟩,(R u32 Z1535 32),(R u116 (R u113 Z2549 113) 116),Z4774⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z7587,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R (R Z1787 u3 3) u33 33),Z2962,Z5623⟩,⟨(R u85 Z1125 85),(R u112 Z2067 112),(R u48 (R u32 Z3280 32) 48),Z6070⟩,⟨Z1362,Z2295,Z3699,Z6574⟩⟩⟩,⟨⟨⟨⟨Z141,Z6723,Z141,Z141⟩,Z1407,(R u48 Z2361 48),Z3832⟩,⟨⟨(R u74 Z499 74),Z7126,(R u74 Z499 74),(R u74 Z499 74)⟩,(R u96 Z1603 96),(R u116 (R Z2679 u115 115) 116),Z4929⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7625,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z1892 u33 33) u53 53),Z3052,Z5813⟩,⟨Z1191,(R u74 Z2172 74),Z3433,Z6137⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z6919,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,(R u96 Z1446 96),(R u112 Z2432 112),Z3875⟩,⟨⟨Z531,Z7322,Z531,Z531⟩,(R u96 Z1649 96),(R u119 Z2833 119),Z5177⟩,⟨⟨Z936,Z7769,Z936,Z936⟩,Z1958,Z3138,Z5879⟩,⟨Z1250,Z2224,Z3510,Z6368⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6993,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 (R u77 Z1506 77) 85),(R u112 Z2479 112),Z4704⟩,⟨⟨(R u74 Z607 74),Z7498,(R u74 Z607 74),(R u74 Z607 74)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u113 Z2927 113),Z5389⟩,⟨(R u116 Z1035 116),(R u119 Z2017 119),Z3208,Z6032⟩,⟨(R u74 Z1339 74),(R u48 Z2255 48),Z3633,Z6496⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z7090,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1549 96),(R u113 Z2553 113),Z4803⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z7594,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,(R (R Z1817 u67 67) u115 115),Z2991,Z5652⟩,⟨(R u85 Z1129 85),(R u112 Z2074 112),(R u112 (R u96 Z3306 96) 112),Z6084⟩,⟨Z1375,Z2326,Z3706,Z6596⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6813,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1411,(R u112 Z2377 112),Z3854⟩,⟨⟨(R u74 Z503 74),Z7135,(R u74 Z503 74),(R u74 Z503 74)⟩,(R u96 Z1607 96),Z2750,Z5030⟩,⟨⟨Z894,Z7697,Z894,Z894⟩,(R (R Z1923 u69 69) u117 117),(R Z3077 u52 52),Z5837⟩,⟨(R u32 Z1216 32),Z2179,Z3452,Z6142⟩⟩,⟨⟨⟨(R u5 Z257 5),Z6960,(R u5 Z257 5),(R u5 Z257 5)⟩,(R u96 Z1456 96),(R u112 Z2436 112),Z4044⟩,⟨⟨Z557,Z7327,Z557,Z557⟩,(R u96 Z1653 96),(R u119 (R Z2838 u115 115) 119),Z5198⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7775,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z1969,(R Z3152 u117 117),Z5954⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2230,Z3560,Z6408⟩⟩,⟨⟨⟨(R u5 Z302 5),Z7007,(R u5 Z302 5),(R u5 Z302 5)⟩,(R u85 Z1510 85),(R u112 Z2483 112),Z4732⟩,⟨⟨(R u77 Z654 77),Z7522,(R u77 Z654 77),(R u77 Z654 77)⟩,Z1751,(R u113 Z2934 113),Z5453⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u119 Z2023 119),(R Z3236 u55 55),Z6050⟩,⟨(R u74 Z1347 74),(R u112 Z2273 112),Z3641,Z6516⟩⟩,⟨⟨⟨Z379,Z7096,Z379,Z379⟩,(R u96 Z1559 96),(R u113 Z2557 113),Z4848⟩,⟨⟨(R u77 Z707 77),Z7598,(R u77 Z707 77),(R u77 Z707 77)⟩,(R Z1843 u52 52),Z2996,Z5692⟩,⟨Z1140,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3326,Z6100⟩,⟨Z1390,Z2332,Z3756,Z6618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17432 ok17432)
