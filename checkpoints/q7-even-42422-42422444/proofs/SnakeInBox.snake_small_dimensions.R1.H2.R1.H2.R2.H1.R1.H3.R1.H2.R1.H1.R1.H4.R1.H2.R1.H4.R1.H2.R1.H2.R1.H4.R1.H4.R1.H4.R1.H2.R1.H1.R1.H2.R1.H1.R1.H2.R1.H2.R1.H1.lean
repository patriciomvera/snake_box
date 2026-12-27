import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s9961 : Store4 := (node (node (node (node (node (lf 90117) (lf 14832803997) (lf 90117) (lf 90117)) (node (lf 12282355881) (lf 139654621708502) (lf 12282355881) (lf 12282355881)) (node (lf 12416639145) (lf 3342675) (lf 12416639145) (lf 12416639145)) (lf 128657491869899)) (node (node (lf 1006739467) (lf 1925349) (lf 1006739467) (lf 1006739467)) (node (lf 128655344107691) (lf 17114816703) (lf 128655344107691) (lf 128655344107691)) (node (lf 12685058221) (lf 78074452492296) (lf 12685058221) (lf 12685058221)) (lf 130306960629957)) (node (node (lf 81604190059559036492267526) (lf 15772246187) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 3408159) (lf 1433647) (lf 1433647)) (node (lf 1548465) (lf 137448349712396) (lf 1548465) (lf 1548465)) (lf 14027432081)) (node (node (lf 156136825651229) (lf 16174940336) (lf 156136825651229) (lf 156136825651229)) (node (lf 16174686377) (lf 3506497) (lf 16174686377) (lf 16174686377)) (node (lf 1646665) (lf 1933420) (lf 1646665) (lf 1646665)) (lf 14564384969))) (node (node (node (lf 2483101701) (lf 14967070935) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 139654218825910) (lf 1384489) (lf 1384489)) (node (lf 12416524441) (lf 3285391) (lf 12416524441) (lf 12416524441)) (lf 59928551661581)) (node (node (lf 5033287691) (lf 16443613413) (lf 5033287691) (lf 5033287691)) (node (lf 59926403964965) (lf 3227907) (lf 59926403964965) (lf 59926403964965)) (node (lf 16980091053) (lf 129751499767816) (lf 16980091053) (lf 16980091053)) (lf 1695823)) (node (node (lf 1187857) (lf 1639371844329504812) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 3326245) (lf 12819226795) (lf 12819226795)) (node (lf 1459212463857270853) (lf 93468018163726) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 22683533396)) (node (node (lf 120958896808076) (lf 2007157) (lf 120958896808076) (lf 120958896808076)) (node (lf 1482805) (lf 3260741) (lf 1482805) (lf 1482805)) (node (lf 14027399305) (lf 129753781469226) (lf 14027399305) (lf 14027399305)) (lf 14564368537))) (node (node (node (lf 4630814725) (lf 14967038111) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 1702429936633724986) (lf 11342749833) (lf 11342749833)) (node (lf 12685107371) (lf 3219847) (lf 12685107371) (lf 12685107371)) (lf 121509793849541)) (node (node (lf 81000834017453136196747268) (lf 16443547813) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059301) (lf 3318163) (lf 103915460059301) (lf 103915460059301)) (node (lf 12819292335) (lf 6051171644292049518604) (lf 12819292335) (lf 12819292335)) (lf 13893197967)) (node (node (lf 936845489248256136) (lf 8855504637150434525356) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 855780697969082510) (lf 3309867) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 116561924391109) (lf 137448483930126) (lf 116561924391109) (lf 116561924391109)) (lf 134704738771141)) (node (node (lf 1351717) (lf 139104664330421) (lf 1351717) (lf 1351717)) (node (lf 7852171301) (lf 3244363) (lf 7852171301) (lf 7852171301)) (lf 1486230763086635018) (lf 14832853195))) (node (node (node (lf 1122313) (lf 1827033) (lf 1122313) (lf 1122313)) (node (lf 1342104577746755594) (lf 14020088513050675216444) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 16845856939) (lf 3416479) (lf 16845856939) (lf 16845856939)) (lf 121509793849485)) (node (node (lf 112160656195725) (lf 15906726091) (lf 112160656195725) (lf 112160656195725)) (node (lf 130304007577765) (lf 3244303) (lf 130304007577765) (lf 130304007577765)) (node (lf 17114325167) (lf 8707502790911056789516) (lf 17114325167) (lf 17114325167)) (lf 14027448521)) (node (node (lf 1532061) (lf 1040431) (lf 1532061) (lf 1532061)) (node (lf 16174686383) (lf 3309875) (lf 16174686383) (lf 16174686383)) (node (lf 14430101705) (lf 1392682) (lf 14430101705) (lf 14430101705)) (lf 1761367)) (node (node (lf 98967590600869) (lf 9298262528114529304756) (lf 98967590600869) (lf 98967590600869)) (node (lf 1499191) (lf 3162451) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 14832853205)))) (node (node (node (node (lf 90119) (lf 16980353229) (lf 90119) (lf 90119)) (node (lf 1425576) (lf 139654621708470) (lf 1425576) (lf 1425576)) (node (lf 16711622839) (lf 3318163) (lf 16711622839) (lf 16711622839)) (lf 1679437)) (node (node (lf 2885787659) (lf 1990885) (lf 2885787659) (lf 2885787659)) (node (lf 128655344124075) (lf 17114587327) (lf 128655344124075) (lf 128655344124075)) (node (lf 12685058205) (lf 90169080578056) (lf 12685058205) (lf 12685058205)) (lf 121509793800333)) (node (node (lf 81605370723237347941498886) (lf 1126029664986939562) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3154468879) (lf 3178789) (lf 3154468879) (lf 3154468879)) (node (lf 1515697) (lf 1163278) (lf 1515697) (lf 1515697)) (lf 16174948553)) (node (node (lf 14832345229) (lf 2007283) (lf 14832345229) (lf 14832345229)) (node (lf 20535754804) (lf 3178821) (lf 20535754804) (lf 20535754804)) (node (lf 14027399365) (lf 1998964) (lf 14027399365) (lf 14027399365)) (lf 16711885015))) (node (node (node (lf 4630585349) (lf 14967070927) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 16712114393) (lf 26940786647049) (lf 26940786647049)) (node (lf 16711622825) (lf 3309941) (lf 16711622825) (lf 16711622825)) (lf 59929625468941)) (node (node (lf 5033517067) (lf 15906676933) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 3252619) (lf 59926403964941) (lf 59926403964941)) (node (lf 4228341791) (lf 134149546344456) (lf 4228341791) (lf 4228341791)) (lf 14027448523)) (node (node (lf 9346855575561) (lf 1639378441399271468) (lf 9346855575561) (lf 9346855575561)) (node (lf 11745452175) (lf 3162411) (lf 11745452175) (lf 11745452175)) (node (lf 1459208065542299652) (lf 8707628892800135020558) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 22683533398)) (node (node (lf 1288081174635470862) (lf 1675407238955171892) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 3825639461) (lf 3293509) (lf 3825639461) (lf 3825639461)) (node (lf 14564270217) (lf 137452107808836) (lf 14564270217) (lf 14564270217)) (lf 16711885001))) (node (node (node (lf 1006706695) (lf 17114587343) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802157192) (lf 9372081034555501002938) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16845873339) (lf 3244411) (lf 16845873339) (lf 16845873339)) (lf 130305886871749)) (node (node (lf 112711552868493) (lf 15369543845) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 3326211) (lf 95119232770189) (lf 95119232770189)) (node (lf 12819292319) (lf 6272532573176966791180) (lf 12819292319) (lf 12819292319)) (lf 14966972559)) (node (node (lf 936845489248239752) (lf 9298240007368015970476) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879702701) (lf 3326251) (lf 11879702701) (lf 11879702701)) (node (lf 125358017413317) (lf 93469494558756) (lf 125358017413317) (lf 125358017413317)) (lf 134705007206597)) (node (node (lf 1315075283132653572) (lf 9298276040563618513076) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 134702591025317) (lf 3260747) (lf 134702591025317) (lf 134702591025317)) (lf 1486237360156401674) (lf 14967070923))) (node (node (node (lf 109961364504713) (lf 1810641) (lf 109961364504713) (lf 109961364504713)) (node (lf 1342104577880973322) (lf 139105067245789) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 8389107765) (lf 3383707) (lf 8389107765) (lf 8389107765)) (lf 130305886871693)) (node (node (lf 112161729937549) (lf 15906726059) (lf 112161729937549) (lf 112161729937549)) (node (lf 103915460010125) (lf 3211543) (lf 103915460010125) (lf 103915460010125)) (node (lf 1441185969646010416) (lf 1146892) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 16174948559)) (node (node (lf 1794205) (lf 647215) (lf 1794205) (lf 1794205)) (node (lf 11879686313) (lf 3326259) (lf 11879686313) (lf 11879686313)) (node (lf 1687752) (lf 1605700) (lf 1687752) (lf 1687752)) (lf 1777879)) (node (node (lf 125355869667493) (lf 9298276040562678857908) (lf 125355869667493) (lf 125355869667493)) (node (lf 1515703) (lf 3227987) (lf 1515703) (lf 1515703)) (lf 119860593524939) (lf 14832853197)))) (node (node (node (node (lf 141837671120900) (lf 14832738461) (lf 141837671120900) (lf 141837671120900)) (node (lf 1491112) (lf 136355683942582) (lf 1491112) (lf 1491112)) (node (lf 12416622761) (lf 3514795) (lf 12416622761) (lf 12416622761)) (lf 59928551710789)) (node (node (lf 5033271307) (lf 1990891) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 140204511576254) (lf 1417261) (lf 1417261)) (node (lf 16980091061) (lf 1114120) (lf 16980091061) (lf 16980091061)) (lf 130305886822541)) (node (node (lf 95668115996815) (lf 1941613) (lf 95668115996815) (lf 95668115996815)) (node (lf 11879702699) (lf 3227941) (lf 11879702699) (lf 11879702699)) (node (lf 104466222612656) (lf 6272631653468280750094) (lf 104466222612656) (lf 104466222612656)) (lf 14027399313)) (node (node (lf 14832607389) (lf 16846332147) (lf 14832607389) (lf 14832607389)) (node (lf 20535787572) (lf 3195205) (lf 20535787572) (lf 20535787572)) (node (lf 14564270277) (lf 2048122) (lf 14564270277) (lf 14564270277)) (lf 14564368585))) (node (node (node (lf 2483134469) (lf 14967038159) (lf 2483134469) (lf 2483134469)) (node (lf 11879653541) (lf 136905573990584) (lf 11879653541) (lf 11879653541)) (node (lf 1531963) (lf 3252619) (lf 1531963) (lf 1531963)) (lf 114912724082885)) (node (node (lf 80999653353768227677749252) (lf 15906676901) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 3260675) (lf 59926403915789) (lf 59926403915789)) (node (lf 12819325111) (lf 137448081276936) (lf 12819325111) (lf 12819325111)) (lf 14027448463)) (node (node (lf 79724190736521) (lf 9298240007368016167116) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015105904783) (lf 3244331) (lf 105015105904783) (lf 105015105904783)) (node (lf 1459212463588810756) (lf 107761669537806) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1744981)) (node (node (lf 14966841503) (lf 139104664576213) (lf 14966841503) (lf 14966841503)) (node (lf 7852204085) (lf 3342661) (lf 7852204085) (lf 7852204085)) (node (lf 972891882211803272) (lf 137452510462026) (lf 972891882211803272) (lf 972891882211803272)) (lf 1794139))) (node (node (node (lf 73735) (lf 14966972575) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 9372081034554964132026) (lf 1400875) (lf 1400875)) (node (lf 12819325099) (lf 3277179) (lf 12819325099) (lf 12819325099)) (lf 112713566560397)) (node (node (lf 112711552966797) (lf 1099008066820014244) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059277) (lf 3350935) (lf 103915460059277) (lf 103915460059277)) (node (lf 17114325175) (lf 7231763265011608305676) (lf 17114325175) (lf 17114325175)) (lf 999913480378728590)) (node (node (lf 1252047979033116678) (lf 9298240007367613317292) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 11879702697) (lf 3162419) (lf 11879702697) (lf 11879702697)) (node (lf 125358554284229) (lf 107763145932836) (lf 125358554284229) (lf 125358554284229)) (lf 120960776315076)) (node (node (lf 1315079681179164676) (lf 9298276040563618382004) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 134702859460773) (lf 3293515) (lf 134702859460773) (lf 134702859460773)) (lf 1486237360290619402) (lf 16846119115))) (node (node (node (lf 109962438246537) (lf 1777873) (lf 109962438246537) (lf 109962438246537)) (node (lf 102266259734699) (lf 139105067245757) (lf 102266259734699) (lf 102266259734699)) (node (lf 12685107381) (lf 76974940848136) (lf 12685107381) (lf 12685107381)) (lf 114912724033677)) (node (node (lf 112161730035853) (lf 16846250187) (lf 112161730035853) (lf 112161730035853)) (node (lf 130304812884133) (lf 3490077) (lf 130304812884133) (lf 130304812884133)) (node (lf 1564861) (lf 93467883945996) (lf 1564861) (lf 1564861)) (lf 14027448465)) (node (node (lf 119859250970780) (lf 8523472943) (lf 119859250970780) (lf 119859250970780)) (node (lf 11879686289) (lf 3350935) (lf 11879686289) (lf 11879686289)) (node (lf 1753288) (lf 1654858) (lf 1753288) (lf 1753288)) (lf 1827031)) (node (node (lf 125356406538405) (lf 17114800311) (lf 125356406538405) (lf 125356406538405)) (node (lf 1564855) (lf 3277139) (lf 1564855) (lf 1564855)) (lf 128656686547147) (lf 14832804045)))) (node (node (node (node (lf 872488965) (lf 6376087583) (lf 872488965) (lf 872488965)) (node (lf 1491118) (lf 139654621479094) (lf 1491118) (lf 1491118)) (node (lf 16711622837) (lf 3244397) (lf 16711622837) (lf 16711622837)) (lf 59928551710733)) (node (node (lf 2885804043) (lf 16242262244) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 3162371) (lf 24741897609229) (lf 24741897609229)) (node (lf 12684992669) (lf 93467615510536) (lf 12684992669) (lf 12684992669)) (lf 130306960629901)) (node (node (lf 113261375783055) (lf 68726792233005) (lf 113261375783055) (lf 113261375783055)) (node (lf 97318524510351) (lf 3309861) (lf 97318524510351) (lf 97318524510351)) (node (lf 1613893) (lf 8707601871202370748430) (lf 1613893) (lf 1613893)) (lf 22683500628)) (node (node (lf 121508719730829) (lf 2056435) (lf 121508719730829) (lf 121508719730829)) (node (lf 20535787574) (lf 3227973) (lf 20535787574) (lf 20535787574)) (node (lf 13490495625) (lf 137455329034356) (lf 13490495625) (lf 13490495625)) (lf 16711885013))) (node (node (node (lf 4630618117) (lf 17114587351) (lf 4630618117) (lf 4630618117)) (node (lf 12416524453) (lf 68727731871803) (lf 12416524453) (lf 12416524453)) (node (lf 8254873643) (lf 3187075) (lf 8254873643) (lf 8254873643)) (lf 114912724082829)) (node (node (lf 81000834017446539126980612) (lf 16443547845) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 3293443) (lf 97318390292645) (lf 97318390292645)) (node (lf 12819325103) (lf 78074720927756) (lf 12819325103) (lf 12819325103)) (lf 14966972619)) (node (node (lf 936845489248256140) (lf 9298240007368016167084) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12819226767) (lf 3260715) (lf 12819226767) (lf 12819226767)) (node (lf 1459212463857246212) (lf 111060204470286) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 7852433477)) (node (node (lf 122058542669966) (lf 139104664461525) (lf 122058542669966) (lf 122058542669966)) (node (lf 4094074917) (lf 3162443) (lf 4094074917) (lf 4094074917)) (node (lf 1486237360290627659) (lf 137455329034356) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 8255135819))) (node (node (node (lf 122887) (lf 1827037) (lf 122887) (lf 122887)) (node (lf 1342097980676988938) (lf 68727732084845) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 16845889723) (lf 3391869) (lf 16845889723) (lf 16845889723)) (lf 130306960629963)) (node (node (lf 94568470151309) (lf 16846266603) (lf 94568470151309) (lf 94568470151309)) (node (lf 97318390243469) (lf 3244301) (lf 97318390243469) (lf 97318390243469)) (node (lf 12819226783) (lf 78074720927756) (lf 12819226783) (lf 12819226783)) (lf 14027448525)) (node (node (lf 14497022105) (lf 1040463) (lf 14497022105) (lf 14497022105)) (node (lf 11879702673) (lf 3277107) (lf 11879702673) (lf 11879702673)) (node (lf 125358554316997) (lf 1343524) (lf 125358554316997) (lf 125358554316997)) (lf 134155184308437)) (node (node (lf 1315079681447600132) (lf 9150688575524852891828) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 134153036562613) (lf 3342667) (lf 134153036562613) (lf 134153036562613)) (lf 129206509478091) (lf 8389369947))) (node (node (node (lf 109962438312073) (lf 122060556402896) (lf 109962438312073) (lf 109962438312073)) (node (lf 128654538801323) (lf 1139548161054572732) (lf 128654538801323) (lf 128654538801323)) (node (lf 12685107373) (lf 76974940848136) (lf 12685107373) (lf 12685107373)) (lf 130306155323533)) (node (node (lf 1171471) (lf 16846250155) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 3359007) (lf 130303739076749) (lf 130303739076749)) (node (lf 1564857) (lf 129751768203276) (lf 1564857) (lf 1564857)) (lf 14027432137)) (node (node (lf 1286173) (lf 7584194609) (lf 1286173) (lf 1286173)) (node (lf 11879653521) (lf 3375425) (lf 11879653521) (lf 11879653521)) (node (lf 1753294) (lf 134153975529546) (lf 1753294) (lf 1753294)) (lf 14564384981)) (node (node (lf 125356406571173) (lf 16711868599) (lf 125356406571173) (lf 125356406571173)) (node (lf 12416639157) (lf 3293523) (lf 12416639157) (lf 12416639157)) (lf 128657491853515) (lf 16980353237)))))
set_option maxRecDepth 524288 in
private def p9961 : Prog := (q (q (ReplayFast.packedGroup 6 0xfa60fc81fd02fd041617683e90299033608780a9019a041220dc199043d05660f68158882b10540c04159830605fa03cc0b300f1046e119815880d7046c03542df82c60b7a15fc2bf010d00be011802e837306dc0dc40ed832603b2160c2c1010d0eee06283ba870708e41c143f1848205fa093c22d07e100d60938034863708b418d410b83d6042a209c22b082510461198152843b0214043808f011a1042084c01b00af042402b41b9843608740dc815302a208bc0eb43a3832a0e8c02d817e87e302fc03d42b181e20ac40e342cd859a0fc220cc0a501410ffe0ca83ff02fe0e5c0a943dd84e2087a099c15b02be05840ec8132806b00d410240dd81ba014a1d3c1d103a6087a1c1c19302fd0416054810501310b2e0ae81b902bd03361658076818f0334063814485ab06540bd40ed81da082c0bf410580020b5407240ff820a03fc042431b817e01fa138c1e503be0572130c217043606d205cc0bd0172051205dc0b701760512099c1c707060532092c12504e1011606780450266021a0f0c1b102f905660ac83a702a607f418d41bb83860f74130416d82b6057c0f0816c81b303640dd81c302b50e4611e8390882f08cc03e440b81660282057c30301fe102a051c0a1014602c405784118192051204fc0b3013d0ff611883a0813f027c050841107f9079e0f581e706350ea6119824107da01fc03d80a1023a105a1cfc39f02f90e9e1d4820d0636077c10f439f84660e7c0bf815303ca082c0fc83a686ef09040be8377082b056c0af81fb841207ea1fec0b307fa0e9420a807e871307bc1c44415823a105220bc2410532027c097841581aa0512102c20500d10fd6100806887db01fc082807a874b02cc1fe810500fd070e0e18260862f024418b439583fa087a18bc07b024201f203cc2f1007a01e40e0809100a1078e141828903c60a32109c2130549047e08f83a483f707840fd42df83220e52160c241057f028c08fc083013e04b4080811e853f04cc108806e85330904050411f81b6047c0a2428f822a0512127c0270565081e1278251024a080c14f41bb8376036413041f7830a0fd2081c1030519042e085828c81db064c1f6406b8256081c0fb828f00d60b0415f831705be03b414c4413834a054a208c09f025e0282207c03d00720374028440d824603da205c0910109102605583f0880f099c1c34405809a006a201c23f023202821c6c10f07191006008814a87ff06540be43fd816601ea0a7c011029d0fee048807a84ab004412a43c5878a0ba2184c30905210fe6116822687ef060c0e6839e87eb00ac0b843b380420eca1f9c09101050fc6011809687df008c08783aa87db08e40be43eb81a2035404243e982c205721f3c0f901090f96166809887c7005c1e843e18242034c0a243c9859a025a135c1cf04d505260a482e7058a05c40d483c902bd0f7e0f4805687bb06ec0ad43db83da07220a4c14902c205741e4c1d9079100be055802e87b3071c1ebc16103b205721eac00b002a0aa21e9c185029d0f4615483c7058a0ed21aac37b05590c8e191800b06a90ec607c83b085af026416b80e4879f059c0ae43c38786053a1e6c2d105d60bd40a583b5876a05c21e5c22f02a50f260e382fb05f20b141718171076a05221e3c3c302950e260ba838903910a560b1815a85270a541128292878b0dfc0e543c385c600121e0c08901090c0e0488078822f004c15741138226045a079c0f3011e0c0a1dfc23300fd0ef60e08050822f045c0a243bb811a020a1dcc13300dd0ede0ba81d90352057a155c087010a030404482aa876b05840d4815a85570aac04b43b38026012c00382a9054e00ba1d8c0f1075f038c16ac2d500ed0ad617782f705860ad403983ad812e02240608082861b0034039430781ca0264170c0e9014a01fa16ec18702e10ace16e82b285b70b7416d42b7861a0c1a153c30d056d04ee170813a800b0a9c00242b3856600121d5c0e705ae026216fc2df02750e36073809b05af0e3416b42ad855a001218ac0cb010d0c4e025804286130c2418a426f85220c4c0e5426d84da09bc11341fb837e07ec10f427184e207fe0ff829e8753078410683a78372087a1d2c0cb01450e8e0ca8038860b059c0a942bd860a0af21d0c263044d007e0b3801e873f08cc0ab431b8466055215fc31b057d0c661158156860708c403e427b8196020a12ac14b060601ca129c2550442094a13ac27b044609d218bc319062d0c0e16382eb86060baa187c10f061d0bf60e5800505fa0c24156439d83de07221cdc213043d0e5e1058397073307e40fd8156872f06e41cac165043d0c4608780e685770c4415d4393846e09421c8c267044d0e3e11b822682ef05dc113438d86120b3a1c5c22b044d0e2616282fa870f08fc11342b9861a0ae21bbc24103010c4e17d82ff861a0c4a178c0b3006d0ac617f826b05620c2a154c2a900090b4e015817506ee026a15ac2b505a50b3616882af800a0ac415742c5861a0bc2155c2cd00e60aac16242c9856a0b221c2c19502ad0b2e16182ca87070b8c17c4373800a0dcc03b438186060bfa1bfc30905f90c3e0e580e705fe0c0c16c42d585aa0b0e18782c286fb03c4072437b86120b5a0b9c02b02e50de6008807286ef0b4417ac30305e90dd617782e3861e0b8a1b9c2c3061e0a9a1b8c30d0599) (ReplayFast.packedGroup 6 0x1401a8043044e098c133800306ca0d8419280d702d604cc0d4806b06ba0e240158029012e0d62035c1ab035e087c0cb81f102fd0066159806a800b006401a8043044e098c133800306ca001408c807706c20d0c010833b033606f203bc01505660c0406b81590785001603b800506ba00a404bc11f068501de00a82b306020d7406b839c80d70bf417b83b68087015411c823b06b201ac087835d03de00ac02181d902be06a40ba82d305e60964184406b806a00e41b2404d816e05ac0a6804c80b302441ab400586b2043c1ae81ef00560f541b882c505fe001202ac00306c1010e0f781cb04de0bec162825702e900e6133838e800b026c148825d02e9000e0018035044e098c133803900aa00140218059039e03c414b814f061609aa02cc035044e098c1b1404380860d7a02ac3670087073c021400583de0012021c039002203c40e382b103b20412001c00300860d64120835c808700d400281ef044a0d641c38364800b061401c8011000a06a40b782ef05e60b8c1bf814b07ae072a002c15b02be05840ec83c50801000e01c8011000604cc0d480e3007200141ae81b10685000e02181cf039a00e400280a9044a004401a835d047a0d0c0d8815b02be05840ec8003030605ec0f681cb05f20b0c1bc8077011203a404280f904fe0c3c13b836e8007001405480110802095417282e705da0ba404482bb06e20adc16482db06fe0214124824b00ee025c0e580f904be000c073806b00a9010e01c802b028100e61ab8039016900ee100840e807300e41018241006a02441928343002a0b041bb809f018206a407f833a80730d640a3803501220c94005801500720c0406981a903620d0c01380c300b20f5405280ab057201fc1f6833b0086048407b804904c605dc01d40d382b6057c0b681d9037e067a01cc325002a002c0a381e105660d0c01181b100720cea05ac35706ba02d401a8091030a0c94005801507a200ac1ac40b586ba00d404883bb030a034c06b80f3064a002c00a83d1005200941a1833b019602cc05a40d3877600d40a48029004a0d0c069833a816b02d4063419f839607b40bd416980c6103a026c0b702d6013201cc15b02d200e207fc02100960f5415c804281a7032c05983a5016a0a3c04e40c7828a031c08a809c816b044405a809c81230c5c1f9809107f6021403e80d3026203fc0a24169837e05b209ac0ff07c1016e1428281026a057a01cc17b02b605b402d81c5007105360cf81a68283050420240e383ee0dd41e9404d809a015c01c816901c505060c283b48213030c04d40b783ba06cc0af4035816e08b40a08035016e08b41ab40e380c6087a01ac0e3006a053416482db048e08a200ec109003905c60fa817e828300441ab40e3839e00d411440b7806a0d8204bc0a9075901e6110811880e302a402cc01701860f2201ac035030a016403c807108460d640e7802b029101e602c8035030a01e40e78149000200ac1e9835305d6038a03cc423006a0164008818506b202a401582b5079a05c412d809680b300d40c280590462035c03c80290291016601a8185048a051c17880b700b201e205bc0110845016601483e2806b00d41ae403783020ef40bf403580b2002c00782210232084c01b803504d20cec192809107e6021409880d10282050c05b80f706050166110811900b102be00a832080b300dc01a81cf06b207241a14037842600d41348037001e080c1108059067500de01a81cf042609a4101822100f2005c15f80af004200dc19d421387b600d6210803480b30b0401bc40b00b200da101c1b106ed053618082ed0299072600b829881c703c4071414f85d60e040a7815982b20722002c0a90022005c013800505520b0c1b883ac825f088409741e1802e093a09ac135042500d6211803506b906660ed815c831302b41d94035848a051c01a8234825f0fa41ee4035828e04bc1108119068600d40c1818902fe05f419d81f103e606ac0de821f02d7076c0b5412f84420fa413881d4823307840d88414806b088401f801703320084013833b06b20ddc15f81ab035e0324037803503ea07c4152821f03b6088a01ac1af044205fc09781db0446084c2018119006a01720ccc011044200141e382af05860584071815d02b603a40ec81dd03b606ac17e821f03da05fc0cc8203067609d4056827f07820c32212c22b06c1108e1ab842184620d8a114c36104520d8a1edc245028e0bc613482348533009c05740d7839e0d8a057c22107860acc0c1830107b605fa03cc315068500de17880d7016600dc03c80af053203da145c1f50301088e111828b0501101605482c705a20eb61d6837887b30d8c117835a862b088408fc0cb023e0c52080c083010e040404941c7839e071a0dec17f02fa0f640de805b081d0f660bf805b0071015e026840500ae00720d3c1a7043d0ed617582f5076a10020a6c3d90299107e097821f035605f21dec1af025d00de01b83bd0079041e083828c831f02a41554121824604840c781410246048402880368533048408e8298883b0d54072441b82720a0a0c7c03d038200da097c18f083504b6096812e82d705ac0ae412f825e021a1f3c13905490ac616482db00e9091e078807481c70b1c16c807581c601d20e3c0f10022071c15882f905860b8c03b8247029d038e04483e701c5)) (q (ReplayFast.packedGroup 6 0xbd41c0817307ee0e72009c23100c5003610d813e80130134002c35700e200240068017000a0d3c00980030046007c19b4013800601540878095003600dc07c83ab014e004c00fc03b0699004e03c80130669006e00d834c802f00340388350801b00340048071018603940138095000a00dc07c838d06d900360048071000600340878109059e0dec0918095006e006c1ad400d801a006c1b5400d865a0dac049803b06810026004806b00060d3400f83488013035c03a807100120354006805500260da402a801300760b041bb80c1035200a419f4013847208ac0c980dd023209b4071400d80a60ca2004c0d50026003400480168027004c01d801f0679005e01d831e8027008405680170026012c0c4811705520dcc0c582c705b20a9c15c80eb01de01cc01680890116021404180f90182039c020812b00c1005e00b83270482048200bc0ad065603c400b810680e30d5c0388075800a0d72038c001072101ae002834e806f00dc043404d81ae0d5c002804d06b9018e07a827880ab036407081ba8053004c014401f82c20ddc0d7801f03e2013e01a821e803f06bc0b083f105be052200dc16102ce00ec04d80d30002006c081804f00aa037c0f4801e809b06c401fc161007d00a6010800700d5009614681e304320f9a002c0d7000a00ac012802901ca00d41a180b70216087c1ac833b019609ec0d180630202036c01e4005823e035c0268015021602dc004801903de002415782d9058e00d410f814700ea03a4078836306ca0f641318004809b03940578009003207bc00482af05b20b1c0a3807501e20d0c1ec8365080e01341ac807106c102be00980ae827f068c0b44005874e001200bc0170641047e07283248127030c049401d8222027200dc01b0039040e0b381d1003a0704027814301be0f7c00f40e581aa035e001835a81ab00040bb40cd83d6040c146813f054900de06a8085006e0faa052c163019901be037829f027a035a04cc2d905a2043c04c80e5014a047a04bc001012d01c60138070821706b414a404d84ce042a021c04d022a010a0a4c00102910516062805a828308cc05c8207077d04de0a78410825f03ec0a2841b010d025e04b815c803707a40f2801a814f029c1f741038502040c14440ff84560e4c09240e3847202d2069c00102a503360ce8410818b07740b740a982ae07ec0aa409b80020552049c013026d01e60b6833302e20d1203bc08d011e0512007c08d011e08c400780f50289015e132829d04e501560aa80e302a501460a68280807700040ca838500ee01440bd830504e2058c0d881af0076087a028c00107fe05e40a0403f806a00040ad813b05be087c1cc817a80030604119800106ad00d60b28198800300041ac8221057e031418a818102ea00fc0288181006a08841ec8343064a005c02a802100520cec1d1835c807f0c540c0817502ce0f3c0ad803f041a04540da403f830208840a8815b04e2034c1f48260806f04fc0494001806e015c01f818100f203c40548001001a0d9419d8195009901e60c0822f06c5015e2128180807f0604115822f00ae00fc1b08363015200240ba83250296026c1e74057830208bc02b80a7001a0aac07c815906c5015e0c0822b045e0d841b18343067602a4004832502ce05ac02b40378056009c011835d0302088403c816102fa06bc097832f032a00dc0b28150815302a407f40018152000406640ff8762063a02ac00901e2088402a80fe830300d41ad417f81f608720bec15b0442057c0c081fb02f905de1e78167012f05d404b815a82eb06e414a4137804604da092c125077d02fe11980be823308ac08c4127850a083c14140bf8826069405f8127063604d41c9812481b303640414125819e0c642088125026a094a0b6c16d014e02a419c4171814e02b41a5416f83b6087a07dc0fd01f605120b6c33101560d1a0a4c09702b901660a4817e80a705841c1805901ba07e41ee40338066014c0e28152822f002408b416183560a5208ac191031a06bc16f8199043d01f6042807d0106045403d40018002043c16b414182be0a540a04097841a025a084c02702110566078800d014e0eba0a7c15b02ba06dc08d414d82be0b2c1cd414b82ce056a0a4c22102ad04d607081c28067070401941318106021420b80cf022b04c409a40a38776051408a80a282830e1404f82d4827707740af4137814e0034166406182760af4030413382be0b2c105821e825308fc152412381f20c4206ec193063100ce01980dc824308bc1d0411f81d20efa08cc19304720932035c06b0551042e11b838a820f00341b94105804a0b7207fc37d00120d5207bc267046e0fe2076c1e70216041c20b40e383fa075a06bc0d5010e04dc0a240d5810a0354043405381be014a069c1d50796075a067c23300f501a609180688147090405140b584a2093409481fe813f07e40ef8209043d026e10681b4812f05540a981df072901de0ca815280d70ae41894059847203b201bc05903e600da02cc03703e2107a02ac10d08320dca026c23d02e1010e11e828a80230dc41bd8306801f01f403f808f0175002e07e80cf010d001614d82788007000c0088055006a010c1138263000a002c01a80588017002c008800f006a051c191831d017e0c6c1f6812101ed00160058055001e0c94026833a8007) (q (ReplayFast.packedGroup 4 0x32009c3b900b9003e1dd817e801704c4046808f012e058c01180010016003c089801301f609f414e82928027099c04380d102720a4c144829b0189002e09882670016006c03b829b03a6004a007c267025e03d402b400d82620034096811100ed00360728131003a008c0478001001e085c006826102be01bc02e80650051003e0118131011e025c0b181650002087c019805d001e02c40598028801f000403f809d081a01a4064800e80670854108815e8047025c0b1816500020e64011401d811e0eec00080cb003a01dc0638045016600ca00ec0b10039001601a8055012e03dc07680410342006c10f803f05460012020c09701da03dc0008157024a02d405e8225025d00fe00d80c5000a03f4143403b875202c40514037816205fa016c00102c2025c01f8397022a046c0d78059073e0e9c11280cd00b5008613380fd0059007e1168137017e00dc010817502ca04f4096821f0052007c011c133013e02a200fc06d00b900160028131011e04dc09a80ed02c6050405c822501fe06840a240118046001c00a8010801f08c4079800f003d00de07980b9019e0efc07a8076802f00ac04c81ef002d00b615081e280530fd41028156804f107417083e4804306840e9815680230ab4154810f0021007e05d807a8037042c05b804e802f) (ReplayFast.packedGroup 3 0x306b600041ae8009008600b2000c0010012003c1ac400180120004048832500060d6c002833b0012006c046808f012e005c0058035014a03b41b282670042003409780bb0346019c01e40058012000c0008011000e00e4002836a800f00ac00a800705520b1415382af05a200040048027021a00640f683610056061c0558409020a00bc01880c10352012402f80870276011c0094005812e058c098808d011e002c002401b800201f2007c0010776101c01b807b00fe0fb4007813d01ea047404e80a1010208940f18025024e04a2006c0c500a1002e00483fd001a007c005802d04850036098808f0076))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9961 : (runProg 5 (evenMask 217) (s9961,get4 s9961 0) p9961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h52 h57 h66 h67 h73 h77 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u89 := (R u77 (R u73 (R u65 Z449 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u16 := (R (R (R (R Z6209 u10 10) u52 52) u74 74) u116 116)
  have u80 := (R (R (R (R Z6210 u10 10) u52 52) u74 74) u116 116)
  have u64 := (R (R (R (R Z6211 u10 10) u52 52) u74 74) u116 116)
  have u128 := (R (R (R (R Z6212 u10 10) u52 52) u74 74) u116 116)
  have u11 := (R (R (R (R (R Z7182 u10 10) u52 52) u74 74) u75 75) u116 116)
  have u25 := (R (R (R (R (R Z7242 u10 10) u52 52) u74 74) u89 89) u116 116)
  have u41 := (R (R (R (R (R Z7272 u10 10) u52 52) u74 74) u105 105) u116 116)
  have u55 := (R (R (R (R (R Z7279 u10 10) u52 52) u74 74) u116 116) u119 119)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u83 := (R (R (R (R (R Z7221 u10 10) u19 19) u52 52) u74 74) u116 116)
  have u99 := (R (R (R (R (R Z7259 u10 10) u35 35) u52 52) u74 74) u116 116)
  have u123 := (R (R (R (R (R Z7281 u10 10) u52 52) u59 59) u74 74) u116 116)
  have good : Claims4 f s9961 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u112 Z2387 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u83 Z967 83),(R u123 (R Z3046 u115 115) 123),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u96 Z1444 96),Z3706,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z1923 u69 69) u97 97)⟩,⟨⟨(R u1 Z195 1),(R u113 Z2507 113),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1093 u69 69) u81 81),(R u123 Z3250 123),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u96 Z1556 96),(R (R Z6742 u52 52) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z1967⟩,⟨⟨Z321,(R u113 Z2726 113),Z321,Z321⟩,⟨Z1148,Z3462,Z1148,Z1148⟩,⟨(R u96 Z1649 96),(R (R Z7026 u52 52) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2071 112)⟩,⟨⟨(R (R (R Z694 u10 10) u13 13) u16 16),(R (R (R Z2891 u116 116) u119 119) u128 128),(R (R (R Z694 u10 10) u13 13) u16 16),(R (R (R Z694 u10 10) u13 13) u16 16)⟩,⟨(R u96 Z1245 96),Z3618,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1818,(R (R (R (R Z7278 u10 10) u52 52) u74 74) u116 116),Z1818,Z1818⟩,(R u112 Z2273 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u112 Z2428 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R u123 (R Z3051 u115 115) 123),Z989,Z989⟩,⟨(R u96 Z1456 96),Z3823,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z1943⟩,⟨⟨(R u1 Z207 1),(R u113 Z2553 113),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1102,Z3321,Z1102,Z1102⟩,⟨(R u96 Z1560 96),(R (R Z6869 u52 52) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z1977⟩,⟨⟨Z353,(R (R Z2757 u50 50) u53 53),Z353,Z353⟩,⟨(R u83 Z1185 83),Z3496,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7112 u52 52) u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z2946,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1307,Z3637,Z1307,Z1307⟩,⟨(R u99 Z1851 99),(R (R Z7673 u52 52) u116 116),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u112 Z2281 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u112 Z2434 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1018 83),(R (R Z3131 u53 53) u57 57),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u77 Z1500 77),Z3868,(R u77 Z1500 77),(R u77 Z1500 77)⟩,Z1955⟩,⟨⟨Z272,(R u113 Z2557 113),Z272,Z272⟩,⟨Z1126,Z3326,Z1126,Z1126⟩,⟨(R u96 Z1603 96),Z6887,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u99 Z2016 99)⟩,⟨⟨(R Z404 u80 80),Z2783,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1198 u119 119),Z3524,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7162 u52 52) u116 116),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2176⟩,⟨⟨Z883,Z2991,Z883,Z883⟩,⟨(R u25 Z1316 25),Z3665,(R u25 Z1316 25),(R u25 Z1316 25)⟩,(R (R Z1894 u33 33) u53 53),(R u77 Z2330 77)⟩⟩,⟨⟨⟨Z141,(R u112 Z2473 112),Z141,Z141⟩,⟨(R (R Z1067 u17 17) u53 53),(R Z3181 u64 64),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u77 Z1512 77),Z3875,(R u77 Z1512 77),(R u77 Z1512 77)⟩,Z1959⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u113 Z2713 113),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1134,Z3385,Z1134,Z1134⟩,⟨(R u96 Z1607 96),Z6896,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2061 112)⟩,⟨⟨(R u77 (R u73 Z650 73) 77),(R u55 (R u51 Z2805 51) 55),(R u77 (R u73 Z650 73) 77),(R u77 (R u73 Z650 73) 77)⟩,⟨(R u96 Z1236 96),Z3560,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u99 Z1796 99),(R (R (R (R Z7232 u10 10) u52 52) u74 74) u116 116),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2189⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z2997,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1360,Z3697,Z1360,Z1360⟩,Z1911,(R u112 Z2375 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u112 Z2388 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u123 (R Z3047 u115 115) 123),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1446 96),Z3756,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z1924⟩,⟨⟨(R u1 Z200 1),(R u113 Z2508 113),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1094 u69 69) u81 81),(R u123 Z3256 123),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u96 Z1557 96),(R (R Z6750 u10 10) u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z1968⟩,⟨⟨Z323,(R Z2731 u119 119),Z323,Z323⟩,⟨(R u55 Z1164 55),Z3488,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u96 Z1652 96),(R (R (R (R Z7047 u10 10) u52 52) u74 74) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2073 112)⟩,⟨⟨(R u77 Z706 77),(R u123 (R u113 Z2921 113) 123),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z3632,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u99 Z1845 99),(R (R (R (R Z7280 u10 10) u52 52) u74 74) u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u112 Z2274 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u112 Z2429 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R u123 Z3081 123),Z1001,Z1001⟩,⟨(R u96 Z1457 96),Z3848,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z1944⟩,⟨⟨(R u1 Z213 1),(R u113 Z2554 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1105,Z3322,Z1105,Z1105⟩,⟨(R u32 Z1575 32),(R (R Z6871 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u99 Z2004 99)⟩,⟨⟨Z354,(R (R Z2759 u50 50) u53 53),Z354,Z354⟩,⟨(R u83 Z1186 83),Z3517,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R (R Z1735 u33 33) u50 50),Z7113,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z2971 u50 50) u57 57),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u25 Z1309 25),Z3639,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u99 Z1853 99),(R (R Z7758 u52 52) u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u112 Z2285 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u112 Z2435 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u116 116),Z3154,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u77 Z1502 77),Z3869,(R u77 Z1502 77),(R u77 Z1502 77)⟩,Z1956⟩,⟨⟨Z289,(R u113 Z2558 113),Z289,Z289⟩,⟨Z1127,Z3327,Z1127,Z1127⟩,⟨(R u96 Z1604 96),Z6889,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u99 Z2021 99)⟩,⟨⟨(R Z405 u80 80),Z2784,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1229 96),Z3525,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7203 u10 10) u74 74),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2179⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z2994,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1348,Z3666,Z1348,Z1348⟩,(R (R Z1896 u33 33) u53 53),(R u77 Z2336 77)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u112 Z2478 112),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1068 u17 17) u53 53),Z3190,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u32 Z1532 32),Z3881,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z1960⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u113 Z2714 113),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1138,Z3424,Z1138,Z1138⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R (R (R Z6911 u10 10) u52 52) u74 74) u116 116),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u112 Z2064 112)⟩,⟨⟨(R u77 (R u73 Z651 73) 77),(R u55 (R u51 Z2806 51) 55),(R u77 (R u73 Z651 73) 77),(R u77 (R u73 Z651 73) 77)⟩,⟨(R u96 Z1238 96),Z3561,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R (R (R Z7251 u10 10) u52 52) u74 74) u116 116),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,(R u123 (R u99 Z2223 99) 123)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z2998,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u123 (R u83 Z1395 83) 123),Z3701,(R u123 (R u83 Z1395 83) 123),(R u123 (R u83 Z1395 83) 123)⟩,(R (R Z1919 u69 69) u97 97),(R u112 Z2376 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u112 Z2389 112),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u123 (R Z3049 u115 115) 123),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1450 96),Z3763,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z1930⟩,⟨⟨(R u1 Z201 1),(R u113 Z2515 113),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,(R (R Z3261 u119 119) u128 128),Z1095,Z1095⟩,⟨(R u96 Z1558 96),(R (R (R (R Z6758 u10 10) u52 52) u74 74) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z1969⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z2734,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u83 Z1175 83),Z3491,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7083,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u112 Z2074 112)⟩,⟨⟨(R u77 Z707 77),(R u113 Z2924 113),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z3633,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u99 Z1846 99),(R (R (R (R Z7282 u10 10) u52 52) u74 74) u116 116),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u112 Z2279 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u112 Z2432 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1016 83),(R (R Z3104 u116 116) u128 128),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1466,Z3854,Z1466,Z1466⟩,Z1951⟩,⟨⟨Z268,(R u113 Z2555 113),Z268,Z268⟩,⟨Z1114,Z3323,Z1114,Z1114⟩,⟨(R u96 Z1599 96),(R (R Z6873 u52 52) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u99 Z2010 99)⟩,⟨⟨Z380,Z2781,Z380,Z380⟩,⟨Z1188,Z3521,Z1188,Z1188⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7131 u52 52) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2136⟩,⟨⟨(R u77 Z766 77),Z2978,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u25 Z1311 25),Z3641,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R Z1870 u116 116),(R (R Z7807 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2295⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R u112 Z2436 112),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨Z1042,Z3155,Z1042,Z1042⟩,⟨(R u77 Z1506 77),Z3870,(R u77 Z1506 77),(R u77 Z1506 77)⟩,Z1957⟩,⟨⟨Z293,(R Z2574 u116 116),Z293,Z293⟩,⟨Z1129,Z3328,Z1129,Z1129⟩,⟨(R u96 Z1605 96),Z6891,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2027 u119 119)⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z2786,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u96 Z1232 96),Z3553,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7205 u10 10) u74 74),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R (R Z2184 u74 74) u105 105)⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z2995,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1351,Z3668,Z1351,Z1351⟩,(R (R Z1897 u33 33) u53 53),(R u77 Z2341 77)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u112 Z2481 112),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1089 u69 69) u81 81),Z3191,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u96 Z1546 96),(R (R Z6714 u10 10) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z1963⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u113 Z2724 113),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1139,Z3456,Z1139,Z1139⟩,⟨(R u96 Z1643 96),(R (R Z6976 u52 52) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2065 112)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R u55 Z2807 55),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1241 96),Z3613,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R (R (R Z7266 u10 10) u52 52) u74 74) u116 116),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,(R u123 (R u99 Z2232 99) 123)⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R u123 Z3032 123),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u123 (R u83 Z1404 83) 123),Z3703,(R u123 (R u83 Z1404 83) 123),(R u123 (R u83 Z1404 83) 123)⟩,(R (R Z1920 u69 69) u97 97),(R u112 Z2385 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u48 Z2405 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u123 (R Z3050 u115 115) 123),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1452 96),Z3813,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z1934⟩,⟨⟨(R u1 Z206 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,Z3317,Z1101,Z1101⟩,⟨(R u96 Z1559 96),(R (R Z6823 u52 52) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z1970⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2754,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1177,Z3495,Z1177,Z1177⟩,⟨Z1712,Z7090,Z1712,Z1712⟩,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z717,(R u123 (R u113 Z2930 113) 123),Z717,Z717⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z3635,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u99 Z1848 99),(R (R Z7291 u10 10) u74 74),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u112 Z2280 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u112 Z2433 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1017 83),Z3115,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u25 Z1484 25),Z3866,(R u25 Z1484 25),(R u25 Z1484 25)⟩,Z1954⟩,⟨⟨Z270,(R u113 Z2556 113),Z270,Z270⟩,⟨Z1122,Z3325,Z1122,Z1122⟩,⟨(R u96 Z1600 96),(R (R Z6884 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u99 Z2014 99)⟩,⟨⟨(R Z403 u80 80),Z2782,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u83 Z1191 83),Z3522,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7146 u52 52) u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u41 Z2144 41)⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z2989,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨(R u25 Z1312 25),Z3661,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7841 u52 52) u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u41 Z2312 41)⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),(R u112 Z2472 112),(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R (R Z1065 u17 17) u53 53),Z3163,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u77 Z1508 77),Z3874,(R u77 Z1508 77),(R u77 Z1508 77)⟩,Z1958⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u113 Z2712 113),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1133,Z3375,Z1133,Z1133⟩,⟨(R u96 Z1606 96),(R (R Z6895 u52 52) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2058 112)⟩,⟨⟨(R (R (R Z614 u74 74) u75 75) u80 80),(R u55 (R u51 Z2804 51) 55),(R (R (R Z614 u74 74) u75 75) u80 80),(R (R (R Z614 u74 74) u75 75) u80 80)⟩,⟨(R u96 Z1235 96),Z3559,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R (R Z7209 u10 10) u52 52) u74 74) u116 116),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R (R Z2185 u74 74) u105 105)⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z2996,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1356 u74 74) u89 89),Z3670,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z1900,(R u48 Z2351 48)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1091 u69 69) u81 81),(R Z3207 u128 128),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u96 Z1547 96),(R (R Z6725 u52 52) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z1966⟩,⟨⟨Z300,(R u113 Z2725 113),Z300,Z300⟩,⟨Z1140,Z3460,Z1140,Z1140⟩,⟨(R u96 Z1644 96),(R (R Z7022 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2067 112)⟩,⟨⟨Z671,(R u55 Z2844 55),Z671,Z671⟩,⟨(R u96 Z1244 96),Z3614,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z7269 u10 10) u74 74),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,(R u112 Z2269 112)⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R u123 Z3035 123),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1440 96),Z3704,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z1922 u69 69) u97 97),(R u112 Z2386 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9961 ok9961)
